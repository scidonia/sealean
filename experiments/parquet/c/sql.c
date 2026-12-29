#include "sql.h"
#include "parquet.h"

#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <math.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ------------------------------------------------------------------ */
/* Arena and small helpers                                             */
/* ------------------------------------------------------------------ */

typedef struct ArenaBlock {
    struct ArenaBlock *next;
    size_t used;
    size_t cap;
    unsigned char data[];
} ArenaBlock;

typedef struct {
    ArenaBlock *head;
} Arena;

static void *arena_alloc(Arena *a, size_t n) {
    if (n == 0) {
        n = 1;
    }
    n = (n + 7u) & ~(size_t)7u;
    if (a->head == 0 || a->head->used + n > a->head->cap) {
        size_t cap = 65536;
        if (cap < n) {
            cap = n;
        }
        ArenaBlock *b = (ArenaBlock *)calloc(1, sizeof(ArenaBlock) + cap);
        if (b == 0) {
            return 0;
        }
        b->next = a->head;
        b->cap = cap;
        a->head = b;
    }
    void *p = a->head->data + a->head->used;
    a->head->used += n;
    memset(p, 0, n);
    return p;
}

static char *arena_strndup(Arena *a, const char *s, size_t n) {
    char *p = (char *)arena_alloc(a, n + 1);
    if (p == 0) {
        return 0;
    }
    memcpy(p, s, n);
    p[n] = 0;
    return p;
}

static char *arena_strdup(Arena *a, const char *s) {
    return arena_strndup(a, s, strlen(s));
}

static void arena_destroy(Arena *a) {
    ArenaBlock *b = a->head;
    while (b != 0) {
        ArenaBlock *next = b->next;
        free(b);
        b = next;
    }
    a->head = 0;
}

static char *heap_strdup(const char *s) {
    size_t n = strlen(s);
    char *p = (char *)malloc(n + 1);
    if (p == 0) {
        return 0;
    }
    memcpy(p, s, n + 1);
    return p;
}

static void set_error(char *err, size_t cap, const char *fmt, ...) {
    if (err != 0 && cap > 0) {
        va_list ap;
        va_start(ap, fmt);
        vsnprintf(err, cap, fmt, ap);
        va_end(ap);
    }
}

static int ieq(const char *a, const char *b) {
    while (*a != 0 && *b != 0) {
        int ca = tolower((unsigned char)*a);
        int cb = tolower((unsigned char)*b);
        if (ca != cb) {
            return 0;
        }
        a += 1;
        b += 1;
    }
    return *a == 0 && *b == 0;
}

/* ------------------------------------------------------------------ */
/* SQL values                                                          */
/* ------------------------------------------------------------------ */

typedef enum {
    VAL_NULL,
    VAL_BOOL,
    VAL_INT,
    VAL_FLOAT,
    VAL_TEXT,
    VAL_BINARY
} ValTag;

typedef struct {
    ValTag tag;
    int b;
    int64_t i;
    double f;
    char *s;
    size_t len;
} SqlVal;

static SqlVal val_null(void) {
    SqlVal v;
    memset(&v, 0, sizeof(v));
    v.tag = VAL_NULL;
    return v;
}

static SqlVal val_bool(int b) {
    SqlVal v;
    memset(&v, 0, sizeof(v));
    v.tag = VAL_BOOL;
    v.b = b ? 1 : 0;
    return v;
}

static SqlVal val_int(int64_t i) {
    SqlVal v;
    memset(&v, 0, sizeof(v));
    v.tag = VAL_INT;
    v.i = i;
    return v;
}

static SqlVal val_float(double f) {
    SqlVal v;
    memset(&v, 0, sizeof(v));
    v.tag = VAL_FLOAT;
    v.f = f;
    return v;
}

static SqlVal val_text(char *s, size_t len) {
    SqlVal v;
    memset(&v, 0, sizeof(v));
    v.tag = VAL_TEXT;
    v.s = s;
    v.len = len;
    return v;
}

static SqlVal val_binary(char *s, size_t len) {
    SqlVal v;
    memset(&v, 0, sizeof(v));
    v.tag = VAL_BINARY;
    v.s = s;
    v.len = len;
    return v;
}

static int val_make_text(Arena *a, const char *s, size_t len, SqlVal *out) {
    char *p = (char *)arena_alloc(a, len + 1);
    if (p == 0) {
        return 0;
    }
    memcpy(p, s, len);
    p[len] = 0;
    *out = val_text(p, len);
    return 1;
}

static int val_make_binary(Arena *a, const char *s, size_t len, SqlVal *out) {
    char *p = (char *)arena_alloc(a, len + 1);
    if (p == 0) {
        return 0;
    }
    memcpy(p, s, len);
    p[len] = 0;
    *out = val_binary(p, len);
    return 1;
}

static int val_compare(SqlVal a, SqlVal b, int *cmp) {
    if (a.tag == VAL_NULL || b.tag == VAL_NULL) {
        return 0;
    }
    if ((a.tag == VAL_INT || a.tag == VAL_FLOAT) &&
        (b.tag == VAL_INT || b.tag == VAL_FLOAT)) {
        double x = a.tag == VAL_INT ? (double)a.i : a.f;
        double y = b.tag == VAL_INT ? (double)b.i : b.f;
        if (a.tag == VAL_INT && b.tag == VAL_INT) {
            *cmp = a.i < b.i ? -1 : (a.i > b.i ? 1 : 0);
        } else {
            *cmp = x < y ? -1 : (x > y ? 1 : 0);
        }
        return 1;
    }
    if (a.tag != b.tag) {
        return 0;
    }
    if (a.tag == VAL_BOOL) {
        *cmp = a.b < b.b ? -1 : (a.b > b.b ? 1 : 0);
        return 1;
    }
    if (a.tag == VAL_TEXT || a.tag == VAL_BINARY) {
        size_t n = a.len < b.len ? a.len : b.len;
        int r = n == 0 ? 0 : memcmp(a.s, b.s, n);
        if (r == 0) {
            r = a.len < b.len ? -1 : (a.len > b.len ? 1 : 0);
        }
        *cmp = r < 0 ? -1 : (r > 0 ? 1 : 0);
        return 1;
    }
    return 0;
}

static int val_equal(SqlVal a, SqlVal b, int *equal) {
    if (a.tag == VAL_NULL && b.tag == VAL_NULL) {
        *equal = 1;
        return 1;
    }
    if (a.tag == VAL_NULL || b.tag == VAL_NULL) {
        *equal = 0;
        return 1;
    }
    int cmp = 0;
    if (!val_compare(a, b, &cmp)) {
        return 0;
    }
    *equal = cmp == 0;
    return 1;
}

/* ------------------------------------------------------------------ */
/* Tables and database                                                 */
/* ------------------------------------------------------------------ */

typedef struct {
    char *name;
    int physical_type;
    int repetition_type;
    int converted_type;
} SqlColumn;

typedef struct {
    SqlVal *cells;
    int n;
} SqlRow;

typedef struct {
    int ncols;
    SqlColumn *cols;
    SqlRow *rows;
    int nrows;
    Arena arena;
} SqlTable;

typedef struct {
    char *key;
    SqlTable table;
} DbTable;

struct SqlDatabase {
    DbTable *tables;
    int ntables;
    int cap;
};

static void table_free(SqlTable *t) {
    if (t == 0) {
        return;
    }
    arena_destroy(&t->arena);
    memset(t, 0, sizeof(*t));
}

static int parquet_to_sql_table(const ParquetTable *pt, SqlTable *out) {
    memset(out, 0, sizeof(*out));
    out->ncols = pt->column_count;
    out->cols = (SqlColumn *)arena_alloc(&out->arena,
        (size_t)(out->ncols > 0 ? out->ncols : 1) * sizeof(SqlColumn));
    out->nrows = pt->row_count;
    out->rows = (SqlRow *)arena_alloc(&out->arena,
        (size_t)(out->nrows > 0 ? out->nrows : 1) * sizeof(SqlRow));
    if (out->cols == 0 || out->rows == 0) {
        return 0;
    }
    int c = 0;
    while (c < out->ncols) {
        out->cols[c].name = arena_strndup(&out->arena, pt->columns[c].name,
                                          strlen(pt->columns[c].name));
        out->cols[c].physical_type = pt->columns[c].physical_type;
        out->cols[c].repetition_type = pt->columns[c].repetition_type;
        out->cols[c].converted_type = pt->columns[c].converted_type;
        c += 1;
    }
    int r = 0;
    while (r < out->nrows) {
        SqlRow row;
        row.n = out->ncols;
        row.cells = (SqlVal *)arena_alloc(&out->arena,
            (size_t)(out->ncols > 0 ? out->ncols : 1) * sizeof(SqlVal));
        if (row.cells == 0) {
            return 0;
        }
        c = 0;
        while (c < out->ncols) {
            const ParquetValue *pv = &pt->cells[(size_t)r * (size_t)pt->column_count + (size_t)c];
            SqlVal v = val_null();
            if (pv->tag == PARQUET_TAG_BOOL) {
                v = val_bool(pv->bool_value);
            } else if (pv->tag == PARQUET_TAG_INT32 || pv->tag == PARQUET_TAG_INT64) {
                v = val_int(pv->int_value);
            } else if (pv->tag == PARQUET_TAG_FLOAT) {
                uint32_t bits = (uint32_t)(pv->bits & 0xffffffffULL);
                float f = 0;
                memcpy(&f, &bits, sizeof(f));
                v = val_float((double)f);
            } else if (pv->tag == PARQUET_TAG_DOUBLE) {
                uint64_t bits = pv->bits;
                double d = 0;
                memcpy(&d, &bits, sizeof(d));
                v = val_float(d);
            } else if (pv->tag == PARQUET_TAG_BYTES) {
                int utf8 = out->cols[c].converted_type == 0;
                const char *src = (const char *)pv->bytes;
                size_t len = pv->bytes_len;
                if (utf8) {
                    if (!val_make_text(&out->arena, src, len, &v)) {
                        return 0;
                    }
                } else {
                    if (!val_make_binary(&out->arena, src, len, &v)) {
                        return 0;
                    }
                }
            }
            row.cells[c] = v;
            c += 1;
        }
        out->rows[r] = row;
        r += 1;
    }
    return 1;
}

static int load_parquet_table(const char *path, SqlTable *out,
                              char *error, size_t error_cap) {
    FILE *f = fopen(path, "rb");
    if (f == 0) {
        set_error(error, error_cap, "cannot open %s", path);
        return 0;
    }
    if (fseek(f, 0, SEEK_END) != 0) {
        fclose(f);
        set_error(error, error_cap, "cannot seek %s", path);
        return 0;
    }
    long size = ftell(f);
    if (size < 0) {
        fclose(f);
        set_error(error, error_cap, "cannot size %s", path);
        return 0;
    }
    if (fseek(f, 0, SEEK_SET) != 0) {
        fclose(f);
        set_error(error, error_cap, "cannot rewind %s", path);
        return 0;
    }
    unsigned char *bytes = (unsigned char *)malloc((size_t)size);
    if (bytes == 0 && size != 0) {
        fclose(f);
        set_error(error, error_cap, "out of memory");
        return 0;
    }
    if (size != 0 && fread(bytes, 1, (size_t)size, f) != (size_t)size) {
        free(bytes);
        fclose(f);
        set_error(error, error_cap, "cannot read %s", path);
        return 0;
    }
    fclose(f);
    ParquetTable pt;
    char perr[256];
    perr[0] = 0;
    if (parquet_read(bytes, (uint64_t)size, &pt, perr, sizeof(perr)) != 0) {
        free(bytes);
        set_error(error, error_cap, "%s", perr[0] != 0 ? perr : "cannot decode Parquet file");
        return 0;
    }
    int ok = parquet_to_sql_table(&pt, out);
    parquet_free(&pt);
    free(bytes);
    if (!ok) {
        table_free(out);
        set_error(error, error_cap, "out of memory converting table");
        return 0;
    }
    return 1;
}

static int db_add_loaded(SqlDatabase *db, const char *key, SqlTable *table,
                         char *error, size_t error_cap) {
    int i = 0;
    while (i < db->ntables) {
        if (strcmp(db->tables[i].key, key) == 0) {
            table_free(&db->tables[i].table);
            db->tables[i].table = *table;
            return 1;
        }
        i += 1;
    }
    if (db->ntables == db->cap) {
        int next = db->cap == 0 ? 8 : db->cap * 2;
        DbTable *grown = (DbTable *)realloc(db->tables, (size_t)next * sizeof(DbTable));
        if (grown == 0) {
            table_free(table);
            set_error(error, error_cap, "out of memory");
            return 0;
        }
        db->tables = grown;
        db->cap = next;
    }
    char *copy = heap_strdup(key);
    if (copy == 0) {
        table_free(table);
        set_error(error, error_cap, "out of memory");
        return 0;
    }
    db->tables[db->ntables].key = copy;
    db->tables[db->ntables].table = *table;
    db->ntables += 1;
    return 1;
}

SqlDatabase *sql_database_new(void) {
    return (SqlDatabase *)calloc(1, sizeof(SqlDatabase));
}

void sql_database_free(SqlDatabase *db) {
    if (db == 0) {
        return;
    }
    int i = 0;
    while (i < db->ntables) {
        free(db->tables[i].key);
        table_free(&db->tables[i].table);
        i += 1;
    }
    free(db->tables);
    free(db);
}

int sql_database_add_parquet(SqlDatabase *db, const char *name,
                             const char *path, char *error, size_t error_cap) {
    if (db == 0 || name == 0 || path == 0) {
        set_error(error, error_cap, "invalid database arguments");
        return 1;
    }
    SqlTable table;
    if (!load_parquet_table(path, &table, error, error_cap)) {
        return 1;
    }
    if (!db_add_loaded(db, name, &table, error, error_cap)) {
        return 1;
    }
    return 0;
}

static SqlTable *db_lookup(SqlDatabase *db, int is_path, const char *source,
                           char *error, size_t error_cap) {
    char *key = 0;
    if (is_path) {
        size_t n = strlen(source) + 6;
        key = (char *)malloc(n + 1);
        if (key == 0) {
            set_error(error, error_cap, "out of memory");
            return 0;
        }
        snprintf(key, n + 1, "@path:%s", source);
    } else {
        key = heap_strdup(source);
        if (key == 0) {
            set_error(error, error_cap, "out of memory");
            return 0;
        }
    }
    int i = 0;
    while (i < db->ntables) {
        if (strcmp(db->tables[i].key, key) == 0) {
            free(key);
            return &db->tables[i].table;
        }
        i += 1;
    }
    i = 0;
    while (i < db->ntables) {
        if (ieq(db->tables[i].key, key)) {
            free(key);
            return &db->tables[i].table;
        }
        i += 1;
    }
    if (is_path) {
        SqlTable table;
        if (!load_parquet_table(source, &table, error, error_cap)) {
            free(key);
            return 0;
        }
        if (!db_add_loaded(db, key, &table, error, error_cap)) {
            free(key);
            return 0;
        }
        free(key);
        return &db->tables[db->ntables - 1].table;
    }
    set_error(error, error_cap, "unknown table %s", source);
    free(key);
    return 0;
}

/* ------------------------------------------------------------------ */
/* SQL AST                                                             */
/* ------------------------------------------------------------------ */

typedef enum { UN_NOT, UN_NEG } UnaryOp;
typedef enum {
    BIN_OR, BIN_AND, BIN_EQ, BIN_NE, BIN_LT, BIN_LE, BIN_GT, BIN_GE,
    BIN_ADD, BIN_SUB, BIN_MUL, BIN_DIV, BIN_MOD, BIN_CONCAT
} BinaryOp;
typedef enum { CAST_BOOL, CAST_INT, CAST_FLOAT, CAST_TEXT, CAST_BINARY } CastTarget;
typedef enum {
    EX_LITERAL, EX_COLUMN, EX_UNARY, EX_BINARY, EX_ISNULL, EX_LIKE,
    EX_IN, EX_BETWEEN, EX_FUNC, EX_CAST, EX_STAR
} ExprKind;

typedef struct Expr Expr;
struct Expr {
    ExprKind kind;
    SqlVal literal;
    int op;
    char *name;
    char *qualifier;
    int has_qualifier;
    Expr *a;
    Expr *b;
    Expr *c;
    Expr **args;
    int nargs;
    int distinct;
    int negated;
};

typedef enum { JOIN_INNER, JOIN_LEFT, JOIN_CROSS } JoinKind;
typedef enum { SRC_NAMED, SRC_PATH } SourceKind;

typedef struct {
    SourceKind kind;
    char *value;
    char *alias;
} TableRef;

typedef struct {
    JoinKind kind;
    TableRef table;
    Expr *on;
} Join;

typedef struct {
    int is_wildcard;
    char *qualifier;
    Expr *expr;
    char *alias;
} SelectItem;

typedef struct {
    Expr *expr;
    int descending;
    int has_nulls_first;
    int nulls_first;
} OrderItem;

typedef struct {
    int distinct;
    SelectItem *items;
    int nitems;
    int has_from;
    TableRef from;
    Join *joins;
    int njoins;
    Expr *filter;
    int has_filter;
    Expr **group_by;
    int ngroup;
    Expr *having;
    int has_having;
    OrderItem *orders;
    int norders;
    int has_limit;
    int64_t limit;
    int64_t offset;
} SelectQuery;

static Expr *new_expr(Arena *a, ExprKind kind) {
    Expr *e = (Expr *)arena_alloc(a, sizeof(Expr));
    if (e != 0) {
        e->kind = kind;
    }
    return e;
}

static Expr *new_literal(Arena *a, SqlVal v) {
    Expr *e = new_expr(a, EX_LITERAL);
    if (e != 0) {
        e->literal = v;
    }
    return e;
}

static Expr *new_binary(Arena *a, Expr *left, BinaryOp op, Expr *right) {
    Expr *e = new_expr(a, EX_BINARY);
    if (e != 0) {
        e->a = left;
        e->op = (int)op;
        e->b = right;
    }
    return e;
}

static Expr *new_unary(Arena *a, UnaryOp op, Expr *arg) {
    Expr *e = new_expr(a, EX_UNARY);
    if (e != 0) {
        e->op = (int)op;
        e->a = arg;
    }
    return e;
}

/* ------------------------------------------------------------------ */
/* Lexer                                                               */
/* ------------------------------------------------------------------ */

typedef enum { TOK_IDENT, TOK_STRING, TOK_NUMBER, TOK_SYMBOL } TokKind;

typedef struct {
    TokKind kind;
    char *text;
    size_t len;
    int pos;
} Token;

typedef struct {
    Token *items;
    int n;
    int cap;
} TokenList;

typedef struct {
    char *data;
    size_t n;
    size_t cap;
} Buf;

static int buf_push(Buf *b, char c) {
    if (b->n + 1 >= b->cap) {
        size_t next = b->cap == 0 ? 32 : b->cap * 2;
        char *grown = (char *)realloc(b->data, next);
        if (grown == 0) {
            return 0;
        }
        b->data = grown;
        b->cap = next;
    }
    b->data[b->n] = c;
    b->n += 1;
    b->data[b->n] = 0;
    return 1;
}

static int tok_push(TokenList *list, Token t) {
    if (list->n == list->cap) {
        int next = list->cap == 0 ? 16 : list->cap * 2;
        Token *grown = (Token *)realloc(list->items, (size_t)next * sizeof(Token));
        if (grown == 0) {
            return 0;
        }
        list->items = grown;
        list->cap = next;
    }
    list->items[list->n] = t;
    list->n += 1;
    return 1;
}

static int is_ident_start(char c) {
    return isalpha((unsigned char)c) || c == '_';
}

static int is_ident_continue(char c) {
    return isalnum((unsigned char)c) || c == '_';
}

static int lex_sql(Arena *a, const char *s, TokenList *out,
                   char *error, size_t error_cap) {
    out->items = 0;
    out->n = 0;
    out->cap = 0;
    size_t i = 0;
    size_t n = strlen(s);
    while (i < n) {
        unsigned char c = (unsigned char)s[i];
        if (isspace(c)) {
            i += 1;
            continue;
        }
        if (c == '-' && i + 1 < n && s[i + 1] == '-') {
            i += 2;
            while (i < n && s[i] != '\n') {
                i += 1;
            }
            continue;
        }
        if (c == '/' && i + 1 < n && s[i + 1] == '*') {
            i += 2;
            int closed = 0;
            while (i + 1 < n) {
                if (s[i] == '*' && s[i + 1] == '/') {
                    i += 2;
                    closed = 1;
                    break;
                }
                i += 1;
            }
            if (!closed) {
                set_error(error, error_cap, "unterminated block comment");
                return 0;
            }
            continue;
        }
        if (c == '\'') {
            size_t start = i;
            i += 1;
            Buf b;
            memset(&b, 0, sizeof(b));
            int closed = 0;
            while (i < n) {
                if (s[i] == '\'') {
                    if (i + 1 < n && s[i + 1] == '\'') {
                        if (!buf_push(&b, '\'')) {
                            free(b.data);
                            set_error(error, error_cap, "out of memory");
                            return 0;
                        }
                        i += 2;
                    } else {
                        i += 1;
                        closed = 1;
                        break;
                    }
                } else {
                    if (!buf_push(&b, s[i])) {
                        free(b.data);
                        set_error(error, error_cap, "out of memory");
                        return 0;
                    }
                    i += 1;
                }
            }
            if (!closed) {
                free(b.data);
                set_error(error, error_cap, "unterminated string at %zu", start);
                return 0;
            }
            char *text = arena_strndup(a, b.data ? b.data : "", b.n);
            free(b.data);
            Token t = { TOK_STRING, text, b.n, (int)start };
            if (!tok_push(out, t)) {
                set_error(error, error_cap, "out of memory");
                return 0;
            }
            continue;
        }
        if (c == '"') {
            size_t start = i;
            i += 1;
            Buf b;
            memset(&b, 0, sizeof(b));
            int closed = 0;
            while (i < n) {
                if (s[i] == '"') {
                    if (i + 1 < n && s[i + 1] == '"') {
                        if (!buf_push(&b, '"')) {
                            free(b.data);
                            set_error(error, error_cap, "out of memory");
                            return 0;
                        }
                        i += 2;
                    } else {
                        i += 1;
                        closed = 1;
                        break;
                    }
                } else {
                    if (!buf_push(&b, s[i])) {
                        free(b.data);
                        set_error(error, error_cap, "out of memory");
                        return 0;
                    }
                    i += 1;
                }
            }
            if (!closed) {
                free(b.data);
                set_error(error, error_cap, "unterminated quoted identifier at %zu", start);
                return 0;
            }
            char *text = arena_strndup(a, b.data ? b.data : "", b.n);
            free(b.data);
            Token t = { TOK_IDENT, text, b.n, (int)start };
            if (!tok_push(out, t)) {
                set_error(error, error_cap, "out of memory");
                return 0;
            }
            continue;
        }
        if (is_ident_start((char)c)) {
            size_t start = i;
            i += 1;
            while (i < n && is_ident_continue(s[i])) {
                i += 1;
            }
            char *text = arena_strndup(a, s + start, i - start);
            Token t = { TOK_IDENT, text, i - start, (int)start };
            if (!tok_push(out, t)) {
                set_error(error, error_cap, "out of memory");
                return 0;
            }
            continue;
        }
        if (isdigit(c)) {
            size_t start = i;
            i += 1;
            while (i < n && isdigit((unsigned char)s[i])) {
                i += 1;
            }
            if (i < n && s[i] == '.') {
                i += 1;
                while (i < n && isdigit((unsigned char)s[i])) {
                    i += 1;
                }
            }
            if (i < n && (s[i] == 'e' || s[i] == 'E')) {
                size_t save = i;
                i += 1;
                if (i < n && (s[i] == '+' || s[i] == '-')) {
                    i += 1;
                }
                size_t digits_start = i;
                while (i < n && isdigit((unsigned char)s[i])) {
                    i += 1;
                }
                if (i == digits_start) {
                    i = save;
                }
            }
            char *text = arena_strndup(a, s + start, i - start);
            Token t = { TOK_NUMBER, text, i - start, (int)start };
            if (!tok_push(out, t)) {
                set_error(error, error_cap, "out of memory");
                return 0;
            }
            continue;
        }
        {
            const char *multi = 0;
            if (c == '<' && i + 1 < n && s[i + 1] == '=') multi = "<=";
            else if (c == '>' && i + 1 < n && s[i + 1] == '=') multi = ">=";
            else if (c == '<' && i + 1 < n && s[i + 1] == '>') multi = "<>";
            else if (c == '!' && i + 1 < n && s[i + 1] == '=') multi = "!=";
            else if (c == '|' && i + 1 < n && s[i + 1] == '|') multi = "||";
            if (multi != 0) {
                char *text = arena_strdup(a, multi);
                Token t = { TOK_SYMBOL, text, 2, (int)i };
                i += 2;
                if (!tok_push(out, t)) {
                    set_error(error, error_cap, "out of memory");
                    return 0;
                }
                continue;
            }
            if (strchr("=<>+-*/%(),.;", (int)c) != 0) {
                char textbuf[2] = { (char)c, 0 };
                char *text = arena_strdup(a, textbuf);
                Token t = { TOK_SYMBOL, text, 1, (int)i };
                i += 1;
                if (!tok_push(out, t)) {
                    set_error(error, error_cap, "out of memory");
                    return 0;
                }
                continue;
            }
            set_error(error, error_cap, "unexpected character '%c' at %zu", (char)c, i);
            return 0;
        }
    }
    return 1;
}

/* ------------------------------------------------------------------ */
/* Parser                                                              */
/* ------------------------------------------------------------------ */

typedef struct {
    Arena *arena;
    Token *toks;
    int ntoks;
    int pos;
    char *error;
    size_t error_cap;
    int failed;
} ParseState;

static void pfail(ParseState *p, const char *fmt, ...) {
    if (!p->failed) {
        p->failed = 1;
        if (p->error != 0 && p->error_cap > 0) {
            va_list ap;
            va_start(ap, fmt);
            vsnprintf(p->error, p->error_cap, fmt, ap);
            va_end(ap);
        }
    }
}

static Token *peek_at(ParseState *p, int offset) {
    int idx = p->pos + offset;
    if (idx < 0 || idx >= p->ntoks) {
        return 0;
    }
    return &p->toks[idx];
}

static Token *peek(ParseState *p) {
    return peek_at(p, 0);
}

static int is_kw(Token *t, const char *kw) {
    return t != 0 && t->kind == TOK_IDENT && ieq(t->text, kw);
}

static int is_sym(Token *t, const char *sym) {
    return t != 0 && t->kind == TOK_SYMBOL && strcmp(t->text, sym) == 0;
}

static int accept_kw(ParseState *p, const char *kw) {
    if (is_kw(peek(p), kw)) {
        p->pos += 1;
        return 1;
    }
    return 0;
}

static int accept_sym(ParseState *p, const char *sym) {
    if (is_sym(peek(p), sym)) {
        p->pos += 1;
        return 1;
    }
    return 0;
}

static int expect_kw(ParseState *p, const char *kw) {
    if (accept_kw(p, kw)) {
        return 1;
    }
    Token *t = peek(p);
    if (t == 0) {
        pfail(p, "expected %s, found end of input", kw);
    } else {
        pfail(p, "expected %s, found '%s' at %d", kw, t->text, t->pos);
    }
    return 0;
}

static int expect_sym(ParseState *p, const char *sym) {
    if (accept_sym(p, sym)) {
        return 1;
    }
    Token *t = peek(p);
    if (t == 0) {
        pfail(p, "expected '%s', found end of input", sym);
    } else {
        pfail(p, "expected '%s', found '%s' at %d", sym, t->text, t->pos);
    }
    return 0;
}

static char *parse_ident(ParseState *p) {
    Token *t = peek(p);
    if (t == 0) {
        pfail(p, "expected identifier, found end of input");
        return 0;
    }
    if (t->kind != TOK_IDENT) {
        pfail(p, "expected identifier, found '%s' at %d", t->text, t->pos);
        return 0;
    }
    p->pos += 1;
    return t->text;
}

static int reserved_alias_word(const char *s) {
    static const char *words[] = {
        "from", "where", "group", "having", "order", "limit", "offset",
        "join", "inner", "left", "right", "full", "cross", "on", "union",
        "intersect", "except", "as", 0
    };
    int i = 0;
    while (words[i] != 0) {
        if (ieq(s, words[i])) {
            return 1;
        }
        i += 1;
    }
    return 0;
}

static char *parse_optional_alias(ParseState *p) {
    if (accept_kw(p, "as")) {
        return parse_ident(p);
    }
    Token *t = peek(p);
    if (t != 0 && t->kind == TOK_IDENT && !reserved_alias_word(t->text)) {
        p->pos += 1;
        return t->text;
    }
    return 0;
}

static int parse_type_name(ParseState *p, CastTarget *target) {
    Token *t = peek(p);
    if (t == 0 || t->kind != TOK_IDENT) {
        pfail(p, "expected type name");
        return 0;
    }
    const char *w = t->text;
    if (ieq(w, "boolean") || ieq(w, "bool")) *target = CAST_BOOL;
    else if (ieq(w, "integer") || ieq(w, "int") || ieq(w, "bigint") || ieq(w, "smallint")) *target = CAST_INT;
    else if (ieq(w, "float") || ieq(w, "double") || ieq(w, "real")) *target = CAST_FLOAT;
    else if (ieq(w, "text") || ieq(w, "varchar") || ieq(w, "string") || ieq(w, "char")) *target = CAST_TEXT;
    else if (ieq(w, "binary") || ieq(w, "bytea") || ieq(w, "varbinary")) *target = CAST_BINARY;
    else {
        pfail(p, "unknown CAST target %s", w);
        return 0;
    }
    p->pos += 1;
    if (accept_sym(p, "(")) {
        int depth = 1;
        while (depth > 0) {
            Token *x = peek(p);
            if (x == 0) {
                pfail(p, "unterminated type argument");
                return 0;
            }
            if (is_sym(x, "(")) {
                depth += 1;
            } else if (is_sym(x, ")")) {
                depth -= 1;
            }
            p->pos += 1;
        }
    }
    return 1;
}

static Expr *parse_expr(ParseState *p);
static Expr *parse_or(ParseState *p);
static Expr *parse_and(ParseState *p);
static Expr *parse_not(ParseState *p);
static Expr *parse_comparison(ParseState *p);
static Expr *parse_concat_expr(ParseState *p);
static Expr *parse_add(ParseState *p);
static Expr *parse_mul(ParseState *p);
static Expr *parse_unary(ParseState *p);
static Expr *parse_primary(ParseState *p);

static int parse_paren_expr_list(ParseState *p, Expr ***out, int *nout) {
    if (!expect_sym(p, "(")) {
        return 0;
    }
    Expr **list = 0;
    int n = 0;
    int cap = 0;
    if (accept_sym(p, ")")) {
        *out = list;
        *nout = 0;
        return 1;
    }
    for (;;) {
        Expr *e = parse_expr(p);
        if (p->failed) {
            free(list);
            return 0;
        }
        if (n == cap) {
            int next = cap == 0 ? 4 : cap * 2;
            Expr **grown = (Expr **)realloc(list, (size_t)next * sizeof(Expr *));
            if (grown == 0) {
                free(list);
                pfail(p, "out of memory");
                return 0;
            }
            list = grown;
            cap = next;
        }
        list[n] = e;
        n += 1;
        if (accept_sym(p, ",")) {
            continue;
        }
        if (accept_sym(p, ")")) {
            *out = list;
            *nout = n;
            return 1;
        }
        pfail(p, "expected ',' or ')' in expression list");
        free(list);
        return 0;
    }
}

static Expr *parse_primary(ParseState *p) {
    Token *t = peek(p);
    if (t == 0) {
        pfail(p, "expected expression, found end of input");
        return 0;
    }
    if (is_sym(t, "(")) {
        p->pos += 1;
        Expr *e = parse_expr(p);
        if (p->failed) {
            return 0;
        }
        if (!expect_sym(p, ")")) {
            return 0;
        }
        return e;
    }
    if (is_sym(t, "*")) {
        p->pos += 1;
        return new_expr(p->arena, EX_STAR);
    }
    if (t->kind == TOK_STRING) {
        p->pos += 1;
        SqlVal v = val_text(t->text, t->len);
        return new_literal(p->arena, v);
    }
    if (t->kind == TOK_NUMBER) {
        p->pos += 1;
        int is_float = strchr(t->text, '.') != 0 || strchr(t->text, 'e') != 0 || strchr(t->text, 'E') != 0;
        if (is_float) {
            char *end = 0;
            double d = strtod(t->text, &end);
            if (end == t->text || *end != 0) {
                pfail(p, "invalid numeric literal %s", t->text);
                return 0;
            }
            return new_literal(p->arena, val_float(d));
        }
        errno = 0;
        char *end = 0;
        long long v = strtoll(t->text, &end, 10);
        if (errno != 0 || end == t->text || *end != 0) {
            pfail(p, "invalid integer literal %s", t->text);
            return 0;
        }
        return new_literal(p->arena, val_int((int64_t)v));
    }
    if (t->kind != TOK_IDENT) {
        pfail(p, "unexpected token '%s' at %d", t->text, t->pos);
        return 0;
    }
    if (is_kw(t, "null")) {
        p->pos += 1;
        return new_literal(p->arena, val_null());
    }
    if (is_kw(t, "true")) {
        p->pos += 1;
        return new_literal(p->arena, val_bool(1));
    }
    if (is_kw(t, "false")) {
        p->pos += 1;
        return new_literal(p->arena, val_bool(0));
    }
    if (ieq(t->text, "from") || ieq(t->text, "where") || ieq(t->text, "group") ||
        ieq(t->text, "having") || ieq(t->text, "order") || ieq(t->text, "limit") ||
        ieq(t->text, "offset") || ieq(t->text, "join") || ieq(t->text, "inner") ||
        ieq(t->text, "left") || ieq(t->text, "cross") || ieq(t->text, "on") ||
        ieq(t->text, "as") || ieq(t->text, "by") || ieq(t->text, "and") ||
        ieq(t->text, "or") || ieq(t->text, "not") || ieq(t->text, "in") ||
        ieq(t->text, "like") || ieq(t->text, "between") || ieq(t->text, "is") ||
        ieq(t->text, "asc") || ieq(t->text, "desc") || ieq(t->text, "nulls") ||
        ieq(t->text, "select")) {
        pfail(p, "unexpected keyword %s", t->text);
        return 0;
    }
    if (is_kw(t, "cast")) {
        p->pos += 1;
        if (!expect_sym(p, "(")) {
            return 0;
        }
        Expr *e = parse_expr(p);
        if (p->failed) {
            return 0;
        }
        if (!expect_kw(p, "as")) {
            return 0;
        }
        CastTarget target;
        if (!parse_type_name(p, &target)) {
            return 0;
        }
        if (!expect_sym(p, ")")) {
            return 0;
        }
        Expr *c = new_expr(p->arena, EX_CAST);
        if (c != 0) {
            c->a = e;
            c->op = (int)target;
        }
        return c;
    }
    Token *next = peek_at(p, 1);
    if (is_sym(next, "(")) {
        char *name = t->text;
        p->pos += 2;
        int distinct = 0;
        if (accept_kw(p, "distinct")) {
            distinct = 1;
        }
        Expr **args = 0;
        int nargs = 0;
        int cap = 0;
        if (accept_sym(p, ")")) {
            /* zero arguments */
        } else {
            for (;;) {
                Expr *arg = 0;
                if (is_sym(peek(p), "*")) {
                    p->pos += 1;
                    arg = new_expr(p->arena, EX_STAR);
                } else {
                    arg = parse_expr(p);
                }
                if (p->failed) {
                    free(args);
                    return 0;
                }
                if (nargs == cap) {
                    int nextcap = cap == 0 ? 4 : cap * 2;
                    Expr **grown = (Expr **)realloc(args, (size_t)nextcap * sizeof(Expr *));
                    if (grown == 0) {
                        free(args);
                        pfail(p, "out of memory");
                        return 0;
                    }
                    args = grown;
                    cap = nextcap;
                }
                args[nargs] = arg;
                nargs += 1;
                if (accept_sym(p, ",")) {
                    continue;
                }
                if (accept_sym(p, ")")) {
                    break;
                }
                free(args);
                pfail(p, "expected ',' or ')' in function call");
                return 0;
            }
        }
        Expr *f = new_expr(p->arena, EX_FUNC);
        if (f != 0) {
            f->name = name;
            f->args = (Expr **)arena_alloc(p->arena, (size_t)(nargs > 0 ? nargs : 1) * sizeof(Expr *));
            if (f->args == 0) {
                free(args);
                pfail(p, "out of memory");
                return 0;
            }
            int i = 0;
            while (i < nargs) {
                f->args[i] = args[i];
                i += 1;
            }
            f->nargs = nargs;
            f->distinct = distinct;
        }
        free(args);
        return f;
    }
    if (is_sym(next, ".")) {
        Token *nameTok = peek_at(p, 2);
        if (nameTok != 0 && nameTok->kind == TOK_IDENT) {
            char *qual = t->text;
            char *name = nameTok->text;
            p->pos += 3;
            Expr *c = new_expr(p->arena, EX_COLUMN);
            if (c != 0) {
                c->qualifier = qual;
                c->has_qualifier = 1;
                c->name = name;
            }
            return c;
        }
    }
    p->pos += 1;
    Expr *c = new_expr(p->arena, EX_COLUMN);
    if (c != 0) {
        c->name = t->text;
    }
    return c;
}

static Expr *parse_unary(ParseState *p) {
    if (accept_sym(p, "-")) {
        Expr *e = parse_unary(p);
        if (p->failed) {
            return 0;
        }
        return new_unary(p->arena, UN_NEG, e);
    }
    if (accept_sym(p, "+")) {
        return parse_unary(p);
    }
    return parse_primary(p);
}

static Expr *parse_mul(ParseState *p) {
    Expr *left = parse_unary(p);
    while (!p->failed && (is_sym(peek(p), "*") || is_sym(peek(p), "/") || is_sym(peek(p), "%"))) {
        Token *op = peek(p);
        p->pos += 1;
        BinaryOp b = is_sym(op, "*") ? BIN_MUL : (is_sym(op, "/") ? BIN_DIV : BIN_MOD);
        Expr *right = parse_unary(p);
        if (p->failed) {
            return 0;
        }
        left = new_binary(p->arena, left, b, right);
    }
    return left;
}

static Expr *parse_add(ParseState *p) {
    Expr *left = parse_mul(p);
    while (!p->failed && (is_sym(peek(p), "+") || is_sym(peek(p), "-"))) {
        Token *op = peek(p);
        p->pos += 1;
        BinaryOp b = is_sym(op, "+") ? BIN_ADD : BIN_SUB;
        Expr *right = parse_mul(p);
        if (p->failed) {
            return 0;
        }
        left = new_binary(p->arena, left, b, right);
    }
    return left;
}

static Expr *parse_concat_expr(ParseState *p) {
    Expr *left = parse_add(p);
    while (!p->failed && accept_sym(p, "||")) {
        Expr *right = parse_add(p);
        if (p->failed) {
            return 0;
        }
        left = new_binary(p->arena, left, BIN_CONCAT, right);
    }
    return left;
}

static Expr *parse_comparison(ParseState *p) {
    Expr *left = parse_concat_expr(p);
    while (!p->failed) {
        Token *t = peek(p);
        if (t == 0) {
            break;
        }
        if (is_sym(t, "=") || is_sym(t, "<>") || is_sym(t, "!=") ||
            is_sym(t, "<") || is_sym(t, "<=") || is_sym(t, ">") || is_sym(t, ">=")) {
            p->pos += 1;
            BinaryOp op = BIN_EQ;
            if (is_sym(t, "=")) op = BIN_EQ;
            else if (is_sym(t, "<>") || is_sym(t, "!=")) op = BIN_NE;
            else if (is_sym(t, "<")) op = BIN_LT;
            else if (is_sym(t, "<=")) op = BIN_LE;
            else if (is_sym(t, ">")) op = BIN_GT;
            else op = BIN_GE;
            Expr *right = parse_concat_expr(p);
            if (p->failed) {
                return 0;
            }
            left = new_binary(p->arena, left, op, right);
            continue;
        }
        if (is_kw(t, "is")) {
            p->pos += 1;
            int negated = 0;
            if (accept_kw(p, "not")) {
                negated = 1;
            }
            if (!accept_kw(p, "null")) {
                pfail(p, "expected NULL after IS");
                return 0;
            }
            Expr *e = new_expr(p->arena, EX_ISNULL);
            if (e != 0) {
                e->a = left;
                e->negated = negated;
            }
            left = e;
            continue;
        }
        if (is_kw(t, "in")) {
            p->pos += 1;
            Expr **list = 0;
            int n = 0;
            if (!parse_paren_expr_list(p, &list, &n)) {
                return 0;
            }
            Expr *e = new_expr(p->arena, EX_IN);
            if (e != 0) {
                e->a = left;
                e->args = (Expr **)arena_alloc(p->arena, (size_t)(n > 0 ? n : 1) * sizeof(Expr *));
                if (e->args == 0) {
                    free(list);
                    pfail(p, "out of memory");
                    return 0;
                }
                int i = 0;
                while (i < n) {
                    e->args[i] = list[i];
                    i += 1;
                }
                e->nargs = n;
            }
            free(list);
            left = e;
            continue;
        }
        if (is_kw(t, "like")) {
            p->pos += 1;
            Expr *pat = parse_concat_expr(p);
            if (p->failed) {
                return 0;
            }
            Expr *e = new_expr(p->arena, EX_LIKE);
            if (e != 0) {
                e->a = left;
                e->b = pat;
            }
            left = e;
            continue;
        }
        if (is_kw(t, "between")) {
            p->pos += 1;
            Expr *low = parse_concat_expr(p);
            if (p->failed) {
                return 0;
            }
            if (!expect_kw(p, "and")) {
                return 0;
            }
            Expr *high = parse_concat_expr(p);
            if (p->failed) {
                return 0;
            }
            Expr *e = new_expr(p->arena, EX_BETWEEN);
            if (e != 0) {
                e->a = left;
                e->b = low;
                e->c = high;
            }
            left = e;
            continue;
        }
        if (is_kw(t, "not")) {
            Token *after = peek_at(p, 1);
            if (is_kw(after, "in")) {
                p->pos += 2;
                Expr **list = 0;
                int n = 0;
                if (!parse_paren_expr_list(p, &list, &n)) {
                    return 0;
                }
                Expr *e = new_expr(p->arena, EX_IN);
                if (e != 0) {
                    e->a = left;
                    e->negated = 1;
                    e->args = (Expr **)arena_alloc(p->arena, (size_t)(n > 0 ? n : 1) * sizeof(Expr *));
                    if (e->args == 0) {
                        free(list);
                        pfail(p, "out of memory");
                        return 0;
                    }
                    int i = 0;
                    while (i < n) {
                        e->args[i] = list[i];
                        i += 1;
                    }
                    e->nargs = n;
                }
                free(list);
                left = e;
                continue;
            }
            if (is_kw(after, "like")) {
                p->pos += 2;
                Expr *pat = parse_concat_expr(p);
                if (p->failed) {
                    return 0;
                }
                Expr *e = new_expr(p->arena, EX_LIKE);
                if (e != 0) {
                    e->a = left;
                    e->b = pat;
                    e->negated = 1;
                }
                left = e;
                continue;
            }
            if (is_kw(after, "between")) {
                p->pos += 2;
                Expr *low = parse_concat_expr(p);
                if (p->failed) {
                    return 0;
                }
                if (!expect_kw(p, "and")) {
                    return 0;
                }
                Expr *high = parse_concat_expr(p);
                if (p->failed) {
                    return 0;
                }
                Expr *e = new_expr(p->arena, EX_BETWEEN);
                if (e != 0) {
                    e->a = left;
                    e->b = low;
                    e->c = high;
                    e->negated = 1;
                }
                left = e;
                continue;
            }
        }
        break;
    }
    return left;
}

static Expr *parse_not(ParseState *p) {
    if (accept_kw(p, "not")) {
        Expr *e = parse_not(p);
        if (p->failed) {
            return 0;
        }
        return new_unary(p->arena, UN_NOT, e);
    }
    return parse_comparison(p);
}

static Expr *parse_and(ParseState *p) {
    Expr *left = parse_not(p);
    while (!p->failed && accept_kw(p, "and")) {
        Expr *right = parse_not(p);
        if (p->failed) {
            return 0;
        }
        left = new_binary(p->arena, left, BIN_AND, right);
    }
    return left;
}

static Expr *parse_or(ParseState *p) {
    Expr *left = parse_and(p);
    while (!p->failed && accept_kw(p, "or")) {
        Expr *right = parse_and(p);
        if (p->failed) {
            return 0;
        }
        left = new_binary(p->arena, left, BIN_OR, right);
    }
    return left;
}

static Expr *parse_expr(ParseState *p) {
    return parse_or(p);
}

static int parse_select_item(ParseState *p, SelectItem *item) {
    memset(item, 0, sizeof(*item));
    if (accept_sym(p, "*")) {
        item->is_wildcard = 1;
        return 1;
    }
    Token *t = peek(p);
    if (t != 0 && t->kind == TOK_IDENT && is_sym(peek_at(p, 1), ".") && is_sym(peek_at(p, 2), "*")) {
        item->is_wildcard = 1;
        item->qualifier = t->text;
        p->pos += 3;
        return 1;
    }
    Expr *e = parse_expr(p);
    if (p->failed) {
        return 0;
    }
    item->expr = e;
    item->alias = parse_optional_alias(p);
    return !p->failed;
}

static int parse_projection(ParseState *p, SelectItem **out, int *nout) {
    SelectItem *items = 0;
    int n = 0;
    int cap = 0;
    for (;;) {
        SelectItem item;
        if (!parse_select_item(p, &item)) {
            free(items);
            return 0;
        }
        if (n == cap) {
            int next = cap == 0 ? 4 : cap * 2;
            SelectItem *grown = (SelectItem *)realloc(items, (size_t)next * sizeof(SelectItem));
            if (grown == 0) {
                free(items);
                pfail(p, "out of memory");
                return 0;
            }
            items = grown;
            cap = next;
        }
        items[n] = item;
        n += 1;
        if (!accept_sym(p, ",")) {
            break;
        }
    }
    SelectItem *copy = (SelectItem *)arena_alloc(p->arena, (size_t)n * sizeof(SelectItem));
    if (copy == 0) {
        free(items);
        pfail(p, "out of memory");
        return 0;
    }
    memcpy(copy, items, (size_t)n * sizeof(SelectItem));
    free(items);
    *out = copy;
    *nout = n;
    return 1;
}

static int parse_table_ref(ParseState *p, TableRef *ref) {
    memset(ref, 0, sizeof(*ref));
    Token *t = peek(p);
    if (t == 0) {
        pfail(p, "expected table reference, found end of input");
        return 0;
    }
    if (t->kind == TOK_STRING) {
        ref->kind = SRC_PATH;
        ref->value = t->text;
        p->pos += 1;
        ref->alias = parse_optional_alias(p);
        return !p->failed;
    }
    if (t->kind == TOK_IDENT && ieq(t->text, "read_parquet") &&
        is_sym(peek_at(p, 1), "(") && peek_at(p, 2) != 0 &&
        peek_at(p, 2)->kind == TOK_STRING && is_sym(peek_at(p, 3), ")")) {
        ref->kind = SRC_PATH;
        ref->value = peek_at(p, 2)->text;
        p->pos += 4;
        ref->alias = parse_optional_alias(p);
        return !p->failed;
    }
    if (t->kind == TOK_IDENT) {
        ref->kind = SRC_NAMED;
        ref->value = t->text;
        p->pos += 1;
        ref->alias = parse_optional_alias(p);
        return !p->failed;
    }
    pfail(p, "expected table reference, found '%s' at %d", t->text, t->pos);
    return 0;
}

static int parse_joins(ParseState *p, Join **out, int *nout) {
    Join *joins = 0;
    int n = 0;
    int cap = 0;
    for (;;) {
        Token *t = peek(p);
        if (t == 0) {
            break;
        }
        Join j;
        memset(&j, 0, sizeof(j));
        int have = 0;
        if (is_sym(t, ",")) {
            p->pos += 1;
            j.kind = JOIN_CROSS;
            if (!parse_table_ref(p, &j.table)) {
                free(joins);
                return 0;
            }
            have = 1;
        } else if (accept_kw(p, "join")) {
            j.kind = JOIN_INNER;
            if (!parse_table_ref(p, &j.table)) {
                free(joins);
                return 0;
            }
            if (!expect_kw(p, "on")) {
                free(joins);
                return 0;
            }
            j.on = parse_expr(p);
            if (p->failed) {
                free(joins);
                return 0;
            }
            have = 1;
        } else if (accept_kw(p, "inner")) {
            if (!expect_kw(p, "join")) {
                free(joins);
                return 0;
            }
            j.kind = JOIN_INNER;
            if (!parse_table_ref(p, &j.table)) {
                free(joins);
                return 0;
            }
            if (!expect_kw(p, "on")) {
                free(joins);
                return 0;
            }
            j.on = parse_expr(p);
            if (p->failed) {
                free(joins);
                return 0;
            }
            have = 1;
        } else if (accept_kw(p, "cross")) {
            if (!expect_kw(p, "join")) {
                free(joins);
                return 0;
            }
            j.kind = JOIN_CROSS;
            if (!parse_table_ref(p, &j.table)) {
                free(joins);
                return 0;
            }
            have = 1;
        } else if (accept_kw(p, "left")) {
            accept_kw(p, "outer");
            if (!expect_kw(p, "join")) {
                free(joins);
                return 0;
            }
            j.kind = JOIN_LEFT;
            if (!parse_table_ref(p, &j.table)) {
                free(joins);
                return 0;
            }
            if (!expect_kw(p, "on")) {
                free(joins);
                return 0;
            }
            j.on = parse_expr(p);
            if (p->failed) {
                free(joins);
                return 0;
            }
            have = 1;
        }
        if (!have) {
            break;
        }
        if (n == cap) {
            int next = cap == 0 ? 4 : cap * 2;
            Join *grown = (Join *)realloc(joins, (size_t)next * sizeof(Join));
            if (grown == 0) {
                free(joins);
                pfail(p, "out of memory");
                return 0;
            }
            joins = grown;
            cap = next;
        }
        joins[n] = j;
        n += 1;
    }
    Join *copy = (Join *)arena_alloc(p->arena, (size_t)(n > 0 ? n : 1) * sizeof(Join));
    if (copy == 0) {
        free(joins);
        pfail(p, "out of memory");
        return 0;
    }
    if (n > 0) {
        memcpy(copy, joins, (size_t)n * sizeof(Join));
    }
    free(joins);
    *out = copy;
    *nout = n;
    return 1;
}

static int parse_order_by(ParseState *p, OrderItem **out, int *nout) {
    OrderItem *items = 0;
    int n = 0;
    int cap = 0;
    for (;;) {
        OrderItem o;
        memset(&o, 0, sizeof(o));
        o.expr = parse_expr(p);
        if (p->failed) {
            free(items);
            return 0;
        }
        for (;;) {
            if (accept_kw(p, "asc")) {
                o.descending = 0;
                continue;
            }
            if (accept_kw(p, "desc")) {
                o.descending = 1;
                continue;
            }
            if (accept_kw(p, "nulls")) {
                if (accept_kw(p, "first")) {
                    o.has_nulls_first = 1;
                    o.nulls_first = 1;
                } else if (accept_kw(p, "last")) {
                    o.has_nulls_first = 1;
                    o.nulls_first = 0;
                } else {
                    free(items);
                    pfail(p, "expected FIRST or LAST after NULLS");
                    return 0;
                }
                continue;
            }
            break;
        }
        if (n == cap) {
            int next = cap == 0 ? 4 : cap * 2;
            OrderItem *grown = (OrderItem *)realloc(items, (size_t)next * sizeof(OrderItem));
            if (grown == 0) {
                free(items);
                pfail(p, "out of memory");
                return 0;
            }
            items = grown;
            cap = next;
        }
        items[n] = o;
        n += 1;
        if (!accept_sym(p, ",")) {
            break;
        }
    }
    OrderItem *copy = (OrderItem *)arena_alloc(p->arena, (size_t)n * sizeof(OrderItem));
    if (copy == 0) {
        free(items);
        pfail(p, "out of memory");
        return 0;
    }
    memcpy(copy, items, (size_t)n * sizeof(OrderItem));
    free(items);
    *out = copy;
    *nout = n;
    return 1;
}

static int parse_expr_list(ParseState *p, Expr ***out, int *nout) {
    Expr **list = 0;
    int n = 0;
    int cap = 0;
    for (;;) {
        Expr *e = parse_expr(p);
        if (p->failed) {
            free(list);
            return 0;
        }
        if (n == cap) {
            int next = cap == 0 ? 4 : cap * 2;
            Expr **grown = (Expr **)realloc(list, (size_t)next * sizeof(Expr *));
            if (grown == 0) {
                free(list);
                pfail(p, "out of memory");
                return 0;
            }
            list = grown;
            cap = next;
        }
        list[n] = e;
        n += 1;
        if (!accept_sym(p, ",")) {
            break;
        }
    }
    Expr **copy = (Expr **)arena_alloc(p->arena, (size_t)n * sizeof(Expr *));
    if (copy == 0) {
        free(list);
        pfail(p, "out of memory");
        return 0;
    }
    memcpy(copy, list, (size_t)n * sizeof(Expr *));
    free(list);
    *out = copy;
    *nout = n;
    return 1;
}

static int parse_query_tail(ParseState *p, SelectQuery *q) {
    for (;;) {
        Token *t = peek(p);
        if (t == 0) {
            break;
        }
        if (accept_kw(p, "from")) {
            if (!parse_table_ref(p, &q->from)) {
                return 0;
            }
            q->has_from = 1;
            if (!parse_joins(p, &q->joins, &q->njoins)) {
                return 0;
            }
            continue;
        }
        if (accept_kw(p, "where")) {
            q->filter = parse_expr(p);
            if (p->failed) {
                return 0;
            }
            q->has_filter = 1;
            continue;
        }
        if (accept_kw(p, "group")) {
            if (!expect_kw(p, "by")) {
                return 0;
            }
            if (!parse_expr_list(p, &q->group_by, &q->ngroup)) {
                return 0;
            }
            continue;
        }
        if (accept_kw(p, "having")) {
            q->having = parse_expr(p);
            if (p->failed) {
                return 0;
            }
            q->has_having = 1;
            continue;
        }
        if (accept_kw(p, "order")) {
            if (!expect_kw(p, "by")) {
                return 0;
            }
            if (!parse_order_by(p, &q->orders, &q->norders)) {
                return 0;
            }
            continue;
        }
        if (accept_kw(p, "limit")) {
            Token *n = peek(p);
            if (n == 0 || n->kind != TOK_NUMBER) {
                pfail(p, "expected number after LIMIT");
                return 0;
            }
            p->pos += 1;
            char *end = 0;
            long long v = strtoll(n->text, &end, 10);
            if (end == n->text || *end != 0 || v < 0) {
                pfail(p, "invalid LIMIT value %s", n->text);
                return 0;
            }
            q->limit = (int64_t)v;
            q->has_limit = 1;
            continue;
        }
        if (accept_kw(p, "offset")) {
            Token *n = peek(p);
            if (n == 0 || n->kind != TOK_NUMBER) {
                pfail(p, "expected number after OFFSET");
                return 0;
            }
            p->pos += 1;
            char *end = 0;
            long long v = strtoll(n->text, &end, 10);
            if (end == n->text || *end != 0 || v < 0) {
                pfail(p, "invalid OFFSET value %s", n->text);
                return 0;
            }
            q->offset = (int64_t)v;
            continue;
        }
        break;
    }
    return 1;
}

static SelectQuery *parse_sql(Arena *a, const char *sql, char *error, size_t error_cap) {
    TokenList toks;
    memset(&toks, 0, sizeof(toks));
    if (!lex_sql(a, sql, &toks, error, error_cap)) {
        free(toks.items);
        return 0;
    }
    ParseState p;
    memset(&p, 0, sizeof(p));
    p.arena = a;
    p.toks = toks.items;
    p.ntoks = toks.n;
    p.error = error;
    p.error_cap = error_cap;
    if (!expect_kw(&p, "select")) {
        free(toks.items);
        return 0;
    }
    SelectQuery *q = (SelectQuery *)arena_alloc(a, sizeof(SelectQuery));
    if (q == 0) {
        free(toks.items);
        set_error(error, error_cap, "out of memory");
        return 0;
    }
    if (accept_kw(&p, "distinct")) {
        q->distinct = 1;
    }
    if (!parse_projection(&p, &q->items, &q->nitems)) {
        free(toks.items);
        return 0;
    }
    if (q->nitems == 0) {
        free(toks.items);
        set_error(error, error_cap, "SELECT requires at least one projection");
        return 0;
    }
    if (!parse_query_tail(&p, q)) {
        free(toks.items);
        return 0;
    }
    if (accept_sym(&p, ";")) {
        /* optional trailing semicolon */
    }
    if (p.pos != p.ntoks) {
        Token *extra = peek(&p);
        if (extra != 0) {
            set_error(error, error_cap, "unexpected token '%s' at %d", extra->text, extra->pos);
        }
        free(toks.items);
        return 0;
    }
    free(toks.items);
    return q;
}

/* ------------------------------------------------------------------ */
/* Evaluator                                                           */
/* ------------------------------------------------------------------ */

typedef struct {
    char *qualifier;
    char *name;
} ScopedCol;

typedef struct {
    ScopedCol *cols;
    int ncols;
    SqlRow *rows;
    int nrows;
} ScopedRel;

typedef struct {
    char *name;
    SqlVal value;
} Alias;

typedef struct {
    ScopedCol *cols;
    int ncols;
    SqlVal *row;
    int nrow;
    SqlRow *group_rows;
    int ngroup;
    int has_group;
    Alias *aliases;
    int naliases;
} EvalCtx;

typedef struct {
    Arena *arena;
    char *error;
    size_t error_cap;
    int failed;
} Eval;

static void ev_fail(Eval *e, const char *fmt, ...) {
    if (!e->failed) {
        e->failed = 1;
        if (e->error != 0 && e->error_cap > 0) {
            va_list ap;
            va_start(ap, fmt);
            vsnprintf(e->error, e->error_cap, fmt, ap);
            va_end(ap);
        }
    }
}

static int val_to_canonical(Arena *a, SqlVal v, char **out, size_t *outlen) {
    char buf[128];
    if (v.tag == VAL_NULL) {
        *out = "NULL";
        *outlen = 4;
        return 1;
    }
    if (v.tag == VAL_BOOL) {
        *out = v.b ? "true" : "false";
        *outlen = v.b ? 4 : 5;
        return 1;
    }
    if (v.tag == VAL_INT) {
        int n = snprintf(buf, sizeof(buf), "%" PRId64, v.i);
        if (n < 0 || (size_t)n >= sizeof(buf)) {
            return 0;
        }
        *out = arena_strndup(a, buf, (size_t)n);
        *outlen = (size_t)n;
        return *out != 0;
    }
    if (v.tag == VAL_FLOAT) {
        double f = v.f;
        if (isnan(f)) {
            *out = "nan";
            *outlen = 3;
            return 1;
        }
        if (isinf(f)) {
            if (f < 0) {
                *out = "-inf";
                *outlen = 4;
            } else {
                *out = "inf";
                *outlen = 3;
            }
            return 1;
        }
        int n = snprintf(buf, sizeof(buf), "%.6f", f);
        if (n < 0 || (size_t)n >= sizeof(buf)) {
            return 0;
        }
        if (strchr(buf, '.') != 0) {
            size_t m = (size_t)n;
            while (m > 0 && buf[m - 1] == '0') {
                m -= 1;
            }
            if (m > 0 && buf[m - 1] == '.') {
                m -= 1;
            }
            if (m == 0) {
                buf[0] = '0';
                m = 1;
            }
            n = (int)m;
        }
        *out = arena_strndup(a, buf, (size_t)n);
        *outlen = (size_t)n;
        return *out != 0;
    }
    if (v.tag == VAL_TEXT) {
        *out = v.s;
        *outlen = v.len;
        return 1;
    }
    /* binary: X'hex' */
    {
        size_t n = 3 + 2 * v.len;
        char *p = (char *)arena_alloc(a, n + 1);
        if (p == 0) {
            return 0;
        }
        p[0] = 'X';
        p[1] = '\'';
        size_t i = 0;
        while (i < v.len) {
            static const char hex[] = "0123456789abcdef";
            unsigned char b = (unsigned char)v.s[i];
            p[2 + 2 * i] = hex[b >> 4];
            p[2 + 2 * i + 1] = hex[b & 15];
            i += 1;
        }
        p[n - 1] = '\'';
        p[n] = 0;
        *out = p;
        *outlen = n;
        return 1;
    }
}

static int utf8_next(const char *s, size_t len, size_t i) {
    size_t j = i + 1;
    while (j < len && (((unsigned char)s[j] & 0xC0) == 0x80)) {
        j += 1;
    }
    return (int)j;
}

static size_t utf8_count(const char *s, size_t len) {
    size_t count = 0;
    size_t i = 0;
    while (i < len) {
        if (((unsigned char)s[i] & 0xC0) != 0x80) {
            count += 1;
        }
        i += 1;
    }
    return count;
}

static int like_rec(const char *t, size_t tn, size_t ti,
                    const char *p, size_t pn, size_t pi) {
    if (pi == pn) {
        return ti == tn;
    }
    char pc = p[pi];
    if (pc == '\\' && pi + 1 < pn) {
        if (ti < tn && t[ti] == p[pi + 1]) {
            return like_rec(t, tn, ti + 1, p, pn, pi + 2);
        }
        return 0;
    }
    if (pc == '%') {
        if (like_rec(t, tn, ti, p, pn, pi + 1)) {
            return 1;
        }
        if (ti < tn) {
            int next = utf8_next(t, tn, ti);
            return like_rec(t, tn, (size_t)next, p, pn, pi);
        }
        return 0;
    }
    if (pc == '_') {
        if (ti < tn) {
            int next = utf8_next(t, tn, ti);
            return like_rec(t, tn, (size_t)next, p, pn, pi + 1);
        }
        return 0;
    }
    if (ti < tn && t[ti] == pc) {
        return like_rec(t, tn, ti + 1, p, pn, pi + 1);
    }
    return 0;
}

static int parse_int_text(const char *s, size_t len, int64_t *out) {
    char buf[128];
    if (len >= sizeof(buf)) {
        return 0;
    }
    memcpy(buf, s, len);
    buf[len] = 0;
    char *start = buf;
    while (*start != 0 && isspace((unsigned char)*start)) {
        start += 1;
    }
    char *end = start + strlen(start);
    while (end > start && isspace((unsigned char)end[-1])) {
        end -= 1;
    }
    *end = 0;
    if (*start == 0) {
        return 0;
    }
    errno = 0;
    char *parsed_end = 0;
    long long v = strtoll(start, &parsed_end, 10);
    if (errno != 0 || parsed_end == start || *parsed_end != 0) {
        return 0;
    }
    *out = (int64_t)v;
    return 1;
}

static int parse_float_text(const char *s, size_t len, double *out) {
    char buf[128];
    if (len >= sizeof(buf)) {
        return 0;
    }
    memcpy(buf, s, len);
    buf[len] = 0;
    char *start = buf;
    while (*start != 0 && isspace((unsigned char)*start)) {
        start += 1;
    }
    char *end = start + strlen(start);
    while (end > start && isspace((unsigned char)end[-1])) {
        end -= 1;
    }
    *end = 0;
    if (*start == 0) {
        return 0;
    }
    errno = 0;
    char *parsed_end = 0;
    double v = strtod(start, &parsed_end);
    if (errno != 0 || parsed_end == start || *parsed_end != 0) {
        return 0;
    }
    *out = v;
    return 1;
}

static int eval_expr(Eval *e, const EvalCtx *ctx, const Expr *x, SqlVal *out);

static int sql_bool_value(Eval *e, SqlVal v, int *sb) {
    if (v.tag == VAL_NULL) {
        *sb = 2;
        return 1;
    }
    if (v.tag == VAL_BOOL) {
        *sb = v.b ? 1 : 0;
        return 1;
    }
    ev_fail(e, "predicate is not boolean");
    return 0;
}

static SqlVal sb_value(int sb) {
    if (sb == 1) return val_bool(1);
    if (sb == 0) return val_bool(0);
    return val_null();
}

static int sb_not(int sb) {
    if (sb == 1) return 0;
    if (sb == 0) return 1;
    return 2;
}

static int sb_and(int a, int b) {
    if (a == 0 || b == 0) return 0;
    if (a == 1 && b == 1) return 1;
    return 2;
}

static int sb_or(int a, int b) {
    if (a == 1 || b == 1) return 1;
    if (a == 0 && b == 0) return 0;
    return 2;
}

static int lookup_column(Eval *e, const EvalCtx *ctx,
                         const char *qualifier, int has_qualifier,
                         const char *name, SqlVal *out) {
    if (!has_qualifier && ctx->aliases != 0) {
        int i = 0;
        while (i < ctx->naliases) {
            if (ieq(ctx->aliases[i].name, name)) {
                *out = ctx->aliases[i].value;
                return 1;
            }
            i += 1;
        }
    }
    int found = -1;
    int count = 0;
    int i = 0;
    while (i < ctx->ncols) {
        int name_match = ieq(ctx->cols[i].name, name);
        int qual_match = 1;
        if (has_qualifier) {
            if (ctx->cols[i].qualifier == 0) {
                qual_match = 0;
            } else {
                qual_match = ieq(ctx->cols[i].qualifier, qualifier);
            }
        }
        if (name_match && qual_match) {
            found = i;
            count += 1;
        }
        i += 1;
    }
    if (count == 0) {
        ev_fail(e, "unknown column %s", name);
        return 0;
    }
    if (count > 1) {
        ev_fail(e, "ambiguous column %s", name);
        return 0;
    }
    *out = (ctx->row != 0 && found < ctx->nrow) ? ctx->row[found] : val_null();
    return 1;
}

static int eval_predicate(Eval *e, const EvalCtx *ctx, const Expr *x, int *out_bool);

static int eval_arith(Eval *e, int op, SqlVal a, SqlVal b, SqlVal *out) {
    if (a.tag == VAL_NULL || b.tag == VAL_NULL) {
        *out = val_null();
        return 1;
    }
    if (a.tag == VAL_INT && b.tag == VAL_INT) {
        int64_t x = a.i;
        int64_t y = b.i;
        __int128 r = 0;
        if (op == BIN_ADD) r = (__int128)x + (__int128)y;
        else if (op == BIN_SUB) r = (__int128)x - (__int128)y;
        else if (op == BIN_MUL) r = (__int128)x * (__int128)y;
        else if (op == BIN_DIV) {
            if (y == 0) {
                ev_fail(e, "division by zero");
                return 0;
            }
            if (x == INT64_MIN && y == -1) {
                ev_fail(e, "integer overflow");
                return 0;
            }
            *out = val_int(x / y);
            return 1;
        } else if (op == BIN_MOD) {
            if (y == 0) {
                ev_fail(e, "modulo by zero");
                return 0;
            }
            if (x == INT64_MIN && y == -1) {
                ev_fail(e, "integer overflow");
                return 0;
            }
            *out = val_int(x % y);
            return 1;
        } else {
            ev_fail(e, "unsupported arithmetic operator");
            return 0;
        }
        if (r < (__int128)INT64_MIN || r > (__int128)INT64_MAX) {
            ev_fail(e, "integer overflow");
            return 0;
        }
        *out = val_int((int64_t)r);
        return 1;
    }
    if ((a.tag == VAL_INT || a.tag == VAL_FLOAT) &&
        (b.tag == VAL_INT || b.tag == VAL_FLOAT)) {
        double x = a.tag == VAL_INT ? (double)a.i : a.f;
        double y = b.tag == VAL_INT ? (double)b.i : b.f;
        if (op == BIN_ADD) *out = val_float(x + y);
        else if (op == BIN_SUB) *out = val_float(x - y);
        else if (op == BIN_MUL) *out = val_float(x * y);
        else if (op == BIN_DIV) {
            if (y == 0) {
                ev_fail(e, "division by zero");
                return 0;
            }
            *out = val_float(x / y);
        } else {
            ev_fail(e, "modulo requires integers");
            return 0;
        }
        return 1;
    }
    ev_fail(e, "arithmetic requires numbers");
    return 0;
}

static int cast_value(Eval *e, int target, SqlVal v, SqlVal *out) {
    if (v.tag == VAL_NULL) {
        *out = val_null();
        return 1;
    }
    if (target == CAST_BOOL) {
        if (v.tag == VAL_BOOL) { *out = v; return 1; }
        if (v.tag == VAL_INT) { *out = val_bool(v.i != 0); return 1; }
        if (v.tag == VAL_FLOAT) { *out = val_bool(v.f != 0); return 1; }
        if (v.tag == VAL_TEXT) {
            char buf[64];
            if (v.len >= sizeof(buf)) {
                ev_fail(e, "cannot cast to BOOLEAN");
                return 0;
            }
            memcpy(buf, v.s, v.len);
            buf[v.len] = 0;
            char *p = buf;
            while (*p != 0 && isspace((unsigned char)*p)) p += 1;
            char *end = p + strlen(p);
            while (end > p && isspace((unsigned char)end[-1])) end -= 1;
            *end = 0;
            if (ieq(p, "true") || strcmp(p, "1") == 0) { *out = val_bool(1); return 1; }
            if (ieq(p, "false") || strcmp(p, "0") == 0) { *out = val_bool(0); return 1; }
            ev_fail(e, "cannot cast '%s' to BOOLEAN", p);
            return 0;
        }
        ev_fail(e, "cannot cast to BOOLEAN");
        return 0;
    }
    if (target == CAST_INT) {
        if (v.tag == VAL_INT) { *out = v; return 1; }
        if (v.tag == VAL_BOOL) { *out = val_int(v.b ? 1 : 0); return 1; }
        if (v.tag == VAL_FLOAT) {
            if (!isfinite(v.f) || v.f > (double)INT64_MAX || v.f < (double)INT64_MIN) {
                ev_fail(e, "cannot cast to INTEGER");
                return 0;
            }
            *out = val_int((int64_t)trunc(v.f));
            return 1;
        }
        if (v.tag == VAL_TEXT) {
            int64_t n = 0;
            if (!parse_int_text(v.s, v.len, &n)) {
                ev_fail(e, "cannot cast to INTEGER");
                return 0;
            }
            *out = val_int(n);
            return 1;
        }
        ev_fail(e, "cannot cast to INTEGER");
        return 0;
    }
    if (target == CAST_FLOAT) {
        if (v.tag == VAL_INT) { *out = val_float((double)v.i); return 1; }
        if (v.tag == VAL_FLOAT) { *out = v; return 1; }
        if (v.tag == VAL_BOOL) { *out = val_float(v.b ? 1.0 : 0.0); return 1; }
        if (v.tag == VAL_TEXT) {
            double f = 0;
            if (!parse_float_text(v.s, v.len, &f)) {
                ev_fail(e, "cannot cast to FLOATING");
                return 0;
            }
            *out = val_float(f);
            return 1;
        }
        ev_fail(e, "cannot cast to FLOATING");
        return 0;
    }
    if (target == CAST_TEXT) {
        char *s = 0;
        size_t len = 0;
        if (!val_to_canonical(e->arena, v, &s, &len)) {
            ev_fail(e, "out of memory");
            return 0;
        }
        SqlVal tv;
        if (!val_make_text(e->arena, s, len, &tv)) {
            ev_fail(e, "out of memory");
            return 0;
        }
        *out = tv;
        return 1;
    }
    /* CAST_BINARY */
    if (v.tag == VAL_BINARY) { *out = v; return 1; }
    if (v.tag == VAL_TEXT) {
        SqlVal bv;
        if (!val_make_binary(e->arena, v.s, v.len, &bv)) {
            ev_fail(e, "out of memory");
            return 0;
        }
        *out = bv;
        return 1;
    }
    ev_fail(e, "cannot cast to BINARY");
    return 0;
}

static int aggregate_values(Eval *e, const char *name, int distinct,
                            SqlVal *vals, int nvals, SqlVal *out) {
    SqlVal *present = (SqlVal *)arena_alloc(e->arena, (size_t)(nvals > 0 ? nvals : 1) * sizeof(SqlVal));
    if (present == 0) {
        ev_fail(e, "out of memory");
        return 0;
    }
    int n = 0;
    int i = 0;
    while (i < nvals) {
        if (vals[i].tag != VAL_NULL) {
            if (distinct) {
                int seen = 0;
                int j = 0;
                while (j < n) {
                    int eq = 0;
                    if (!val_equal(present[j], vals[i], &eq)) {
                        ev_fail(e, "aggregate comparison type mismatch");
                        return 0;
                    }
                    if (eq) {
                        seen = 1;
                        break;
                    }
                    j += 1;
                }
                if (!seen) present[n++] = vals[i];
            } else {
                present[n++] = vals[i];
            }
        }
        i += 1;
    }
    if (ieq(name, "count")) {
        *out = val_int((int64_t)n);
        return 1;
    }
    if (n == 0) {
        *out = val_null();
        return 1;
    }
    if (ieq(name, "sum")) {
        int all_int = 1;
        i = 0;
        while (i < n) {
            if (present[i].tag != VAL_INT) {
                all_int = 0;
                break;
            }
            i += 1;
        }
        if (all_int) {
            __int128 sum = 0;
            i = 0;
            while (i < n) {
                sum += (__int128)present[i].i;
                i += 1;
            }
            if (sum < (__int128)INT64_MIN || sum > (__int128)INT64_MAX) {
                ev_fail(e, "integer overflow");
                return 0;
            }
            *out = val_int((int64_t)sum);
            return 1;
        }
        double sum = 0;
        i = 0;
        while (i < n) {
            if (present[i].tag == VAL_INT) sum += (double)present[i].i;
            else if (present[i].tag == VAL_FLOAT) sum += present[i].f;
            else {
                ev_fail(e, "SUM requires numbers");
                return 0;
            }
            i += 1;
        }
        *out = val_float(sum);
        return 1;
    }
    if (ieq(name, "avg")) {
        double sum = 0;
        i = 0;
        while (i < n) {
            if (present[i].tag == VAL_INT) sum += (double)present[i].i;
            else if (present[i].tag == VAL_FLOAT) sum += present[i].f;
            else {
                ev_fail(e, "AVG requires numbers");
                return 0;
            }
            i += 1;
        }
        *out = val_float(sum / (double)n);
        return 1;
    }
    if (ieq(name, "min") || ieq(name, "max")) {
        SqlVal best = present[0];
        i = 1;
        while (i < n) {
            int cmp = 0;
            if (!val_compare(best, present[i], &cmp)) {
                ev_fail(e, "MIN/MAX requires comparable values");
                return 0;
            }
            if (ieq(name, "min")) {
                if (cmp > 0) best = present[i];
            } else {
                if (cmp < 0) best = present[i];
            }
            i += 1;
        }
        *out = best;
        return 1;
    }
    ev_fail(e, "unknown aggregate %s", name);
    return 0;
}

static int is_aggregate_name(const char *name) {
    return ieq(name, "count") || ieq(name, "sum") || ieq(name, "avg") ||
           ieq(name, "min") || ieq(name, "max");
}

static int eval_function(Eval *e, const EvalCtx *ctx, const Expr *x, SqlVal *out) {
    const char *name = x->name;
    if (is_aggregate_name(name)) {
        if (!ctx->has_group) {
            ev_fail(e, "aggregate %s is not valid in this context", name);
            return 0;
        }
        if (ieq(name, "count") && x->nargs == 1 && x->args[0]->kind == EX_STAR) {
            *out = val_int((int64_t)ctx->ngroup);
            return 1;
        }
        if (x->nargs != 1) {
            ev_fail(e, "aggregate %s expects one argument", name);
            return 0;
        }
        SqlVal *vals = (SqlVal *)arena_alloc(e->arena,
            (size_t)(ctx->ngroup > 0 ? ctx->ngroup : 1) * sizeof(SqlVal));
        if (vals == 0) {
            ev_fail(e, "out of memory");
            return 0;
        }
        int i = 0;
        while (i < ctx->ngroup) {
            EvalCtx row_ctx;
            memset(&row_ctx, 0, sizeof(row_ctx));
            row_ctx.cols = ctx->cols;
            row_ctx.ncols = ctx->ncols;
            row_ctx.row = ctx->group_rows[i].cells;
            row_ctx.nrow = ctx->group_rows[i].n;
            SqlVal v;
            if (!eval_expr(e, &row_ctx, x->args[0], &v)) {
                return 0;
            }
            vals[i] = v;
            i += 1;
        }
        return aggregate_values(e, name, x->distinct, vals, ctx->ngroup, out);
    }
    SqlVal *vals = (SqlVal *)arena_alloc(e->arena,
        (size_t)(x->nargs > 0 ? x->nargs : 1) * sizeof(SqlVal));
    if (vals == 0) {
        ev_fail(e, "out of memory");
        return 0;
    }
    int i = 0;
    while (i < x->nargs) {
        if (!eval_expr(e, ctx, x->args[i], &vals[i])) {
            return 0;
        }
        i += 1;
    }
    if (ieq(name, "lower") || ieq(name, "upper")) {
        if (x->nargs != 1) {
            ev_fail(e, "%s expects one text argument", name);
            return 0;
        }
        if (vals[0].tag == VAL_NULL) { *out = val_null(); return 1; }
        if (vals[0].tag != VAL_TEXT) {
            ev_fail(e, "%s expects one text argument", name);
            return 0;
        }
        char *p = (char *)arena_alloc(e->arena, vals[0].len + 1);
        if (p == 0) { ev_fail(e, "out of memory"); return 0; }
        i = 0;
        while ((size_t)i < vals[0].len) {
            unsigned char c = (unsigned char)vals[0].s[i];
            p[i] = (char)(ieq(name, "lower") ? tolower(c) : toupper(c));
            i += 1;
        }
        p[vals[0].len] = 0;
        *out = val_text(p, vals[0].len);
        return 1;
    }
    if (ieq(name, "trim")) {
        if (x->nargs != 1) {
            ev_fail(e, "TRIM expects one text argument");
            return 0;
        }
        if (vals[0].tag == VAL_NULL) { *out = val_null(); return 1; }
        if (vals[0].tag != VAL_TEXT) {
            ev_fail(e, "TRIM expects one text argument");
            return 0;
        }
        size_t start = 0;
        size_t end = vals[0].len;
        while (start < end && isspace((unsigned char)vals[0].s[start])) start += 1;
        while (end > start && isspace((unsigned char)vals[0].s[end - 1])) end -= 1;
        SqlVal tv;
        if (!val_make_text(e->arena, vals[0].s + start, end - start, &tv)) {
            ev_fail(e, "out of memory");
            return 0;
        }
        *out = tv;
        return 1;
    }
    if (ieq(name, "length")) {
        if (x->nargs != 1) {
            ev_fail(e, "LENGTH expects one text argument");
            return 0;
        }
        if (vals[0].tag == VAL_NULL) { *out = val_null(); return 1; }
        if (vals[0].tag != VAL_TEXT) {
            ev_fail(e, "LENGTH expects one text argument");
            return 0;
        }
        *out = val_int((int64_t)utf8_count(vals[0].s, vals[0].len));
        return 1;
    }
    if (ieq(name, "abs")) {
        if (x->nargs != 1) {
            ev_fail(e, "ABS expects one number argument");
            return 0;
        }
        if (vals[0].tag == VAL_NULL) { *out = val_null(); return 1; }
        if (vals[0].tag == VAL_INT) {
            if (vals[0].i == INT64_MIN) {
                ev_fail(e, "integer overflow");
                return 0;
            }
            *out = val_int(vals[0].i < 0 ? -vals[0].i : vals[0].i);
            return 1;
        }
        if (vals[0].tag == VAL_FLOAT) {
            *out = val_float(fabs(vals[0].f));
            return 1;
        }
        ev_fail(e, "ABS expects one number argument");
        return 0;
    }
    if (ieq(name, "coalesce")) {
        i = 0;
        while (i < x->nargs) {
            if (vals[i].tag != VAL_NULL) {
                *out = vals[i];
                return 1;
            }
            i += 1;
        }
        *out = val_null();
        return 1;
    }
    if (ieq(name, "nullif")) {
        if (x->nargs != 2) {
            ev_fail(e, "NULLIF expects two arguments");
            return 0;
        }
        if (vals[0].tag == VAL_NULL) { *out = val_null(); return 1; }
        if (vals[1].tag == VAL_NULL) { *out = vals[0]; return 1; }
        int eq = 0;
        if (!val_equal(vals[0], vals[1], &eq)) {
            ev_fail(e, "NULLIF comparison type mismatch");
            return 0;
        }
        *out = eq ? val_null() : vals[0];
        return 1;
    }
    if (ieq(name, "concat")) {
        Buf b;
        memset(&b, 0, sizeof(b));
        i = 0;
        while (i < x->nargs) {
            if (vals[i].tag == VAL_NULL) {
                free(b.data);
                ev_fail(e, "CONCAT does not accept NULL");
                return 0;
            }
            char *s = 0;
            size_t len = 0;
            if (!val_to_canonical(e->arena, vals[i], &s, &len)) {
                free(b.data);
                ev_fail(e, "out of memory");
                return 0;
            }
            size_t j = 0;
            while (j < len) {
                if (!buf_push(&b, s[j])) {
                    free(b.data);
                    ev_fail(e, "out of memory");
                    return 0;
                }
                j += 1;
            }
            i += 1;
        }
        SqlVal tv;
        if (!val_make_text(e->arena, b.data ? b.data : "", b.n, &tv)) {
            free(b.data);
            ev_fail(e, "out of memory");
            return 0;
        }
        free(b.data);
        *out = tv;
        return 1;
    }
    ev_fail(e, "unknown function %s", name);
    return 0;
}

static int eval_expr(Eval *e, const EvalCtx *ctx, const Expr *x, SqlVal *out) {
    if (e->failed) {
        return 0;
    }
    if (x == 0) {
        *out = val_null();
        return 1;
    }
    switch (x->kind) {
    case EX_LITERAL:
        *out = x->literal;
        return 1;
    case EX_STAR:
        ev_fail(e, "bare * is only valid as a projection item");
        return 0;
    case EX_COLUMN:
        return lookup_column(e, ctx, x->qualifier, x->has_qualifier, x->name, out);
    case EX_UNARY: {
        SqlVal v;
        if (!eval_expr(e, ctx, x->a, &v)) return 0;
        if (x->op == (int)UN_NOT) {
            int sb = 0;
            if (!sql_bool_value(e, v, &sb)) return 0;
            *out = sb_value(sb_not(sb));
            return 1;
        }
        if (v.tag == VAL_NULL) { *out = val_null(); return 1; }
        if (v.tag == VAL_INT) {
            if (v.i == INT64_MIN) {
                ev_fail(e, "integer overflow");
                return 0;
            }
            *out = val_int(-v.i);
            return 1;
        }
        if (v.tag == VAL_FLOAT) { *out = val_float(-v.f); return 1; }
        ev_fail(e, "negation requires a number");
        return 0;
    }
    case EX_BINARY: {
        int op = x->op;
        if (op == BIN_AND || op == BIN_OR) {
            SqlVal lv, rv;
            if (!eval_expr(e, ctx, x->a, &lv)) return 0;
            if (!eval_expr(e, ctx, x->b, &rv)) return 0;
            int lb = 0, rb = 0;
            if (!sql_bool_value(e, lv, &lb)) return 0;
            if (!sql_bool_value(e, rv, &rb)) return 0;
            *out = sb_value(op == BIN_AND ? sb_and(lb, rb) : sb_or(lb, rb));
            return 1;
        }
        SqlVal lv, rv;
        if (!eval_expr(e, ctx, x->a, &lv)) return 0;
        if (!eval_expr(e, ctx, x->b, &rv)) return 0;
        if (op == BIN_CONCAT) {
            if (lv.tag == VAL_NULL || rv.tag == VAL_NULL) {
                *out = val_null();
                return 1;
            }
            char *ls = 0, *rs = 0;
            size_t ll = 0, rl = 0;
            if (lv.tag == VAL_TEXT && rv.tag == VAL_TEXT) {
                ls = lv.s; ll = lv.len;
                rs = rv.s; rl = rv.len;
            } else {
                if (!val_to_canonical(e->arena, lv, &ls, &ll) ||
                    !val_to_canonical(e->arena, rv, &rs, &rl)) {
                    ev_fail(e, "out of memory");
                    return 0;
                }
            }
            char *p = (char *)arena_alloc(e->arena, ll + rl + 1);
            if (p == 0) { ev_fail(e, "out of memory"); return 0; }
            memcpy(p, ls, ll);
            memcpy(p + ll, rs, rl);
            p[ll + rl] = 0;
            *out = val_text(p, ll + rl);
            return 1;
        }
        if (op == BIN_ADD || op == BIN_SUB || op == BIN_MUL || op == BIN_DIV || op == BIN_MOD) {
            return eval_arith(e, op, lv, rv, out);
        }
        /* comparison */
        if (lv.tag == VAL_NULL || rv.tag == VAL_NULL) {
            *out = val_null();
            return 1;
        }
        int cmp = 0;
        if (!val_compare(lv, rv, &cmp)) {
            ev_fail(e, "cannot compare incompatible values");
            return 0;
        }
        int b = 0;
        if (op == BIN_EQ) b = cmp == 0;
        else if (op == BIN_NE) b = cmp != 0;
        else if (op == BIN_LT) b = cmp < 0;
        else if (op == BIN_LE) b = cmp <= 0;
        else if (op == BIN_GT) b = cmp > 0;
        else if (op == BIN_GE) b = cmp >= 0;
        *out = val_bool(b);
        return 1;
    }
    case EX_ISNULL: {
        SqlVal v;
        if (!eval_expr(e, ctx, x->a, &v)) return 0;
        int b = v.tag == VAL_NULL;
        *out = val_bool(x->negated ? !b : b);
        return 1;
    }
    case EX_LIKE: {
        SqlVal lv, pv;
        if (!eval_expr(e, ctx, x->a, &lv)) return 0;
        if (!eval_expr(e, ctx, x->b, &pv)) return 0;
        if (lv.tag == VAL_NULL || pv.tag == VAL_NULL) {
            *out = val_null();
            return 1;
        }
        if (lv.tag != VAL_TEXT || pv.tag != VAL_TEXT) {
            ev_fail(e, "LIKE requires text operands");
            return 0;
        }
        int b = like_rec(lv.s, lv.len, 0, pv.s, pv.len, 0);
        *out = val_bool(x->negated ? !b : b);
        return 1;
    }
    case EX_IN: {
        SqlVal lv;
        if (!eval_expr(e, ctx, x->a, &lv)) return 0;
        if (lv.tag == VAL_NULL) {
            *out = val_null();
            return 1;
        }
        int found = 0;
        int saw_unknown = 0;
        int i = 0;
        while (i < x->nargs) {
            SqlVal iv;
            if (!eval_expr(e, ctx, x->args[i], &iv)) return 0;
            if (iv.tag == VAL_NULL) {
                saw_unknown = 1;
            } else {
                int cmp = 0;
                if (!val_compare(lv, iv, &cmp)) {
                    ev_fail(e, "IN comparison type mismatch");
                    return 0;
                }
                if (cmp == 0) {
                    found = 1;
                    break;
                }
            }
            i += 1;
        }
        int sb = found ? 1 : (saw_unknown ? 2 : 0);
        if (x->negated) sb = sb_not(sb);
        *out = sb_value(sb);
        return 1;
    }
    case EX_BETWEEN: {
        SqlVal v, low, high;
        if (!eval_expr(e, ctx, x->a, &v)) return 0;
        if (!eval_expr(e, ctx, x->b, &low)) return 0;
        if (!eval_expr(e, ctx, x->c, &high)) return 0;
        if (v.tag == VAL_NULL || low.tag == VAL_NULL || high.tag == VAL_NULL) {
            *out = val_null();
            return 1;
        }
        int c1 = 0, c2 = 0;
        if (!val_compare(v, low, &c1) || !val_compare(v, high, &c2)) {
            ev_fail(e, "BETWEEN comparison type mismatch");
            return 0;
        }
        int b = (c1 >= 0 && c2 <= 0);
        *out = val_bool(x->negated ? !b : b);
        return 1;
    }
    case EX_FUNC:
        return eval_function(e, ctx, x, out);
    case EX_CAST: {
        SqlVal v;
        if (!eval_expr(e, ctx, x->a, &v)) return 0;
        return cast_value(e, x->op, v, out);
    }
    }
    ev_fail(e, "invalid expression");
    return 0;
}

static int eval_predicate(Eval *e, const EvalCtx *ctx, const Expr *x, int *out_bool) {
    SqlVal v;
    if (!eval_expr(e, ctx, x, &v)) {
        return 0;
    }
    int sb = 0;
    if (!sql_bool_value(e, v, &sb)) {
        return 0;
    }
    *out_bool = sb == 1;
    return 1;
}

/* ------------------------------------------------------------------ */
/* Query execution                                                     */
/* ------------------------------------------------------------------ */

typedef struct {
    SqlRow *items;
    int n;
    int cap;
} RowVec;

static int rowvec_push(RowVec *v, SqlRow row) {
    if (v->n == v->cap) {
        int next = v->cap == 0 ? 16 : v->cap * 2;
        SqlRow *grown = (SqlRow *)realloc(v->items, (size_t)next * sizeof(SqlRow));
        if (grown == 0) {
            return 0;
        }
        v->items = grown;
        v->cap = next;
    }
    v->items[v->n] = row;
    v->n += 1;
    return 1;
}

static int scoped_from_table(Eval *e, const TableRef *ref, SqlTable *t, ScopedRel *out) {
    ScopedCol *cols = (ScopedCol *)arena_alloc(e->arena,
        (size_t)(t->ncols > 0 ? t->ncols : 1) * sizeof(ScopedCol));
    if (cols == 0) {
        ev_fail(e, "out of memory");
        return 0;
    }
    const char *qual = ref->alias != 0 ? ref->alias : ref->value;
    int i = 0;
    while (i < t->ncols) {
        cols[i].qualifier = (char *)qual;
        cols[i].name = t->cols[i].name;
        i += 1;
    }
    out->cols = cols;
    out->ncols = t->ncols;
    out->rows = t->rows;
    out->nrows = t->nrows;
    return 1;
}

static int scoped_from_source(SqlDatabase *db, Eval *e, const TableRef *ref,
                              ScopedRel *out) {
    SqlTable *t = db_lookup(db, ref->kind == SRC_PATH, ref->value,
                            e->error, e->error_cap);
    if (t == 0) {
        e->failed = 1;
        return 0;
    }
    return scoped_from_table(e, ref, t, out);
}

static int join_scoped(Eval *e, const ScopedRel *left, const ScopedRel *right,
                       JoinKind kind, const Expr *on, ScopedRel *out) {
    int ncols = left->ncols + right->ncols;
    ScopedCol *cols = (ScopedCol *)arena_alloc(e->arena,
        (size_t)(ncols > 0 ? ncols : 1) * sizeof(ScopedCol));
    if (cols == 0) {
        ev_fail(e, "out of memory");
        return 0;
    }
    int i = 0;
    while (i < left->ncols) {
        cols[i] = left->cols[i];
        i += 1;
    }
    i = 0;
    while (i < right->ncols) {
        cols[left->ncols + i] = right->cols[i];
        i += 1;
    }
    RowVec rv;
    memset(&rv, 0, sizeof(rv));
    int li = 0;
    while (li < left->nrows) {
        int matched = 0;
        int ri = 0;
        while (ri < right->nrows) {
            SqlVal *cells = (SqlVal *)arena_alloc(e->arena,
                (size_t)(ncols > 0 ? ncols : 1) * sizeof(SqlVal));
            if (cells == 0) {
                free(rv.items);
                ev_fail(e, "out of memory");
                return 0;
            }
            int c = 0;
            while (c < left->ncols) {
                cells[c] = left->rows[li].cells[c];
                c += 1;
            }
            c = 0;
            while (c < right->ncols) {
                cells[left->ncols + c] = right->rows[ri].cells[c];
                c += 1;
            }
            int keep = 1;
            if (kind != JOIN_CROSS && on != 0) {
                EvalCtx ctx;
                memset(&ctx, 0, sizeof(ctx));
                ctx.cols = cols;
                ctx.ncols = ncols;
                ctx.row = cells;
                ctx.nrow = ncols;
                if (!eval_predicate(e, &ctx, on, &keep)) {
                    free(rv.items);
                    return 0;
                }
            }
            if (keep) {
                SqlRow row = { cells, ncols };
                if (!rowvec_push(&rv, row)) {
                    free(rv.items);
                    ev_fail(e, "out of memory");
                    return 0;
                }
                matched = 1;
            }
            ri += 1;
        }
        if (kind == JOIN_LEFT && !matched) {
            SqlVal *cells = (SqlVal *)arena_alloc(e->arena,
                (size_t)(ncols > 0 ? ncols : 1) * sizeof(SqlVal));
            if (cells == 0) {
                free(rv.items);
                ev_fail(e, "out of memory");
                return 0;
            }
            int c = 0;
            while (c < left->ncols) {
                cells[c] = left->rows[li].cells[c];
                c += 1;
            }
            while (c < ncols) {
                cells[c] = val_null();
                c += 1;
            }
            SqlRow row = { cells, ncols };
            if (!rowvec_push(&rv, row)) {
                free(rv.items);
                ev_fail(e, "out of memory");
                return 0;
            }
        }
        li += 1;
    }
    SqlRow *rows = (SqlRow *)arena_alloc(e->arena,
        (size_t)(rv.n > 0 ? rv.n : 1) * sizeof(SqlRow));
    if (rows == 0) {
        free(rv.items);
        ev_fail(e, "out of memory");
        return 0;
    }
    if (rv.n > 0) {
        memcpy(rows, rv.items, (size_t)rv.n * sizeof(SqlRow));
    }
    free(rv.items);
    out->cols = cols;
    out->ncols = ncols;
    out->rows = rows;
    out->nrows = rv.n;
    return 1;
}

static int build_from(SqlDatabase *db, Eval *e, const SelectQuery *q, ScopedRel *out) {
    if (!q->has_from) {
        SqlRow *rows = (SqlRow *)arena_alloc(e->arena, sizeof(SqlRow));
        if (rows == 0) {
            ev_fail(e, "out of memory");
            return 0;
        }
        rows[0].cells = 0;
        rows[0].n = 0;
        out->cols = 0;
        out->ncols = 0;
        out->rows = rows;
        out->nrows = 1;
        return 1;
    }
    ScopedRel current;
    if (!scoped_from_source(db, e, &q->from, &current)) {
        return 0;
    }
    int j = 0;
    while (j < q->njoins) {
        ScopedRel right;
        if (!scoped_from_source(db, e, &q->joins[j].table, &right)) {
            return 0;
        }
        ScopedRel next;
        if (!join_scoped(e, &current, &right, q->joins[j].kind, q->joins[j].on, &next)) {
            return 0;
        }
        current = next;
        j += 1;
    }
    *out = current;
    return 1;
}

static int filter_rel(Eval *e, const ScopedRel *rel, const Expr *filter, ScopedRel *out) {
    if (filter == 0) {
        *out = *rel;
        return 1;
    }
    RowVec rv;
    memset(&rv, 0, sizeof(rv));
    int i = 0;
    while (i < rel->nrows) {
        EvalCtx ctx;
        memset(&ctx, 0, sizeof(ctx));
        ctx.cols = rel->cols;
        ctx.ncols = rel->ncols;
        ctx.row = rel->rows[i].cells;
        ctx.nrow = rel->rows[i].n;
        int keep = 0;
        if (!eval_predicate(e, &ctx, filter, &keep)) {
            free(rv.items);
            return 0;
        }
        if (keep) {
            if (!rowvec_push(&rv, rel->rows[i])) {
                free(rv.items);
                ev_fail(e, "out of memory");
                return 0;
            }
        }
        i += 1;
    }
    SqlRow *rows = (SqlRow *)arena_alloc(e->arena,
        (size_t)(rv.n > 0 ? rv.n : 1) * sizeof(SqlRow));
    if (rows == 0) {
        free(rv.items);
        ev_fail(e, "out of memory");
        return 0;
    }
    if (rv.n > 0) {
        memcpy(rows, rv.items, (size_t)rv.n * sizeof(SqlRow));
    }
    free(rv.items);
    out->cols = rel->cols;
    out->ncols = rel->ncols;
    out->rows = rows;
    out->nrows = rv.n;
    return 1;
}

static int contains_aggregate(const Expr *x) {
    if (x == 0) return 0;
    switch (x->kind) {
    case EX_FUNC:
        if (is_aggregate_name(x->name)) return 1;
        {
            int i = 0;
            while (i < x->nargs) {
                if (contains_aggregate(x->args[i])) return 1;
                i += 1;
            }
        }
        return 0;
    case EX_UNARY:
    case EX_ISNULL:
    case EX_CAST:
        return contains_aggregate(x->a);
    case EX_BINARY:
    case EX_LIKE:
        return contains_aggregate(x->a) || contains_aggregate(x->b);
    case EX_IN:
        if (contains_aggregate(x->a)) return 1;
        {
            int i = 0;
            while (i < x->nargs) {
                if (contains_aggregate(x->args[i])) return 1;
                i += 1;
            }
        }
        return 0;
    case EX_BETWEEN:
        return contains_aggregate(x->a) || contains_aggregate(x->b) || contains_aggregate(x->c);
    default:
        return 0;
    }
}

static int query_has_aggregate(const SelectQuery *q) {
    if (q->ngroup > 0) return 1;
    int i = 0;
    while (i < q->nitems) {
        if (!q->items[i].is_wildcard && contains_aggregate(q->items[i].expr)) return 1;
        i += 1;
    }
    if (q->has_having && contains_aggregate(q->having)) return 1;
    i = 0;
    while (i < q->norders) {
        if (contains_aggregate(q->orders[i].expr)) return 1;
        i += 1;
    }
    return 0;
}

static char *expr_column_name(const Expr *x) {
    if (x == 0) return "expr";
    if (x->kind == EX_COLUMN) return x->name;
    if (x->kind == EX_FUNC) return x->name;
    if (x->kind == EX_CAST) return expr_column_name(x->a);
    if (x->kind == EX_LITERAL) return "column";
    return "expr";
}

static int projection_names(Eval *e, const SelectQuery *q, const ScopedRel *rel,
                            char ***out_names, int *out_n) {
    char **names = 0;
    int n = 0;
    int cap = 0;
    int i = 0;
    while (i < q->nitems) {
        const SelectItem *item = &q->items[i];
        if (item->is_wildcard) {
            int matched = 0;
            int c = 0;
            while (c < rel->ncols) {
                int ok = 1;
                if (item->qualifier != 0) {
                    ok = rel->cols[c].qualifier != 0 && ieq(rel->cols[c].qualifier, item->qualifier);
                }
                if (ok) {
                    if (n == cap) {
                        int next = cap == 0 ? 8 : cap * 2;
                        char **grown = (char **)realloc(names, (size_t)next * sizeof(char *));
                        if (grown == 0) { free(names); ev_fail(e, "out of memory"); return 0; }
                        names = grown;
                        cap = next;
                    }
                    names[n++] = rel->cols[c].name;
                    matched += 1;
                }
                c += 1;
            }
            if (item->qualifier != 0 && matched == 0) {
                free(names);
                ev_fail(e, "unknown table qualifier in wildcard projection");
                return 0;
            }
        } else {
            if (n == cap) {
                int next = cap == 0 ? 8 : cap * 2;
                char **grown = (char **)realloc(names, (size_t)next * sizeof(char *));
                if (grown == 0) { free(names); ev_fail(e, "out of memory"); return 0; }
                names = grown;
                cap = next;
            }
            names[n++] = item->alias != 0 ? item->alias : expr_column_name(item->expr);
            if (item->alias != 0) {
                /* move alias copy into arena for stable output ownership */
                names[n - 1] = arena_strdup(e->arena, item->alias);
            }
        }
        i += 1;
    }
    char **copy = (char **)arena_alloc(e->arena, (size_t)(n > 0 ? n : 1) * sizeof(char *));
    if (copy == 0) {
        free(names);
        ev_fail(e, "out of memory");
        return 0;
    }
    if (n > 0) {
        memcpy(copy, names, (size_t)n * sizeof(char *));
    }
    free(names);
    *out_names = copy;
    *out_n = n;
    return 1;
}

static int eval_projection(Eval *e, const SelectQuery *q, const ScopedRel *rel,
                           const EvalCtx *ctx, SqlVal **out_vals, int out_n) {
    SqlVal *vals = (SqlVal *)arena_alloc(e->arena,
        (size_t)(out_n > 0 ? out_n : 1) * sizeof(SqlVal));
    if (vals == 0) {
        ev_fail(e, "out of memory");
        return 0;
    }
    int at = 0;
    int i = 0;
    while (i < q->nitems) {
        const SelectItem *item = &q->items[i];
        if (item->is_wildcard) {
            int c = 0;
            while (c < rel->ncols) {
                int ok = 1;
                if (item->qualifier != 0) {
                    ok = rel->cols[c].qualifier != 0 && ieq(rel->cols[c].qualifier, item->qualifier);
                }
                if (ok) {
                    if (at >= out_n) {
                        ev_fail(e, "projection width mismatch");
                        return 0;
                    }
                    vals[at] = (ctx->row != 0 && c < ctx->nrow) ? ctx->row[c] : val_null();
                    at += 1;
                }
                c += 1;
            }
        } else {
            if (at >= out_n) {
                ev_fail(e, "projection width mismatch");
                return 0;
            }
            SqlVal v;
            if (!eval_expr(e, ctx, item->expr, &v)) {
                return 0;
            }
            vals[at] = v;
            at += 1;
        }
        i += 1;
    }
    if (at != out_n) {
        ev_fail(e, "projection width mismatch");
        return 0;
    }
    *out_vals = vals;
    return 1;
}

typedef struct {
    SqlVal *values;
    int nvalues;
    SqlVal *order;
    int norder;
} ProjRow;

typedef struct {
    ProjRow *items;
    int n;
    int cap;
} ProjVec;

static int projvec_push(ProjVec *v, ProjRow row) {
    if (v->n == v->cap) {
        int next = v->cap == 0 ? 16 : v->cap * 2;
        ProjRow *grown = (ProjRow *)realloc(v->items, (size_t)next * sizeof(ProjRow));
        if (grown == 0) {
            return 0;
        }
        v->items = grown;
        v->cap = next;
    }
    v->items[v->n] = row;
    v->n += 1;
    return 1;
}

static int row_values_equal(SqlVal *a, SqlVal *b, int n, int *equal) {
    int i = 0;
    while (i < n) {
        int eq = 0;
        if (!val_equal(a[i], b[i], &eq)) {
            return 0;
        }
        if (!eq) {
            *equal = 0;
            return 1;
        }
        i += 1;
    }
    *equal = 1;
    return 1;
}

static int compare_order_value(const OrderItem *o, SqlVal a, SqlVal b, int *cmp) {
    int nulls_first = o->has_nulls_first ? o->nulls_first : o->descending;
    if (a.tag == VAL_NULL && b.tag == VAL_NULL) {
        *cmp = 0;
        return 1;
    }
    if (a.tag == VAL_NULL) {
        *cmp = nulls_first ? -1 : 1;
        return 1;
    }
    if (b.tag == VAL_NULL) {
        *cmp = nulls_first ? 1 : -1;
        return 1;
    }
    int c = 0;
    if (!val_compare(a, b, &c)) {
        return 0;
    }
    if (o->descending) {
        c = -c;
    }
    *cmp = c;
    return 1;
}

static int compare_proj(const SelectQuery *q, const ProjRow *a, const ProjRow *b, int *cmp) {
    int i = 0;
    while (i < q->norders) {
        int c = 0;
        if (!compare_order_value(&q->orders[i], a->order[i], b->order[i], &c)) {
            return 0;
        }
        if (c != 0) {
            *cmp = c;
            return 1;
        }
        i += 1;
    }
    *cmp = 0;
    return 1;
}

typedef struct {
    char **cols;
    int ncols;
    SqlRow *rows;
    int nrows;
} SqlRelation;

static int execute_query(Eval *e, SqlDatabase *db, const SelectQuery *q, SqlRelation *out) {
    ScopedRel from_rel;
    if (!build_from(db, e, q, &from_rel)) {
        return 0;
    }
    ScopedRel filtered;
    if (!filter_rel(e, &from_rel, q->has_filter ? q->filter : 0, &filtered)) {
        return 0;
    }
    char **names = 0;
    int nnames = 0;
    if (!projection_names(e, q, &filtered, &names, &nnames)) {
        return 0;
    }
    int aggregate = query_has_aggregate(q);
    EvalCtx *ctxs = 0;
    int nctx = 0;
    int capctx = 0;
    if (aggregate) {
        typedef struct {
            SqlVal *key;
            int nkey;
            RowVec rows;
        } Group;
        Group *groups = 0;
        int ngroups = 0;
        int capgroups = 0;
        if (q->ngroup == 0) {
            groups = (Group *)calloc(1, sizeof(Group));
            if (groups == 0) {
                ev_fail(e, "out of memory");
                return 0;
            }
            capgroups = 1;
            groups[0].key = 0;
            groups[0].nkey = 0;
            memset(&groups[0].rows, 0, sizeof(RowVec));
            int i = 0;
            while (i < filtered.nrows) {
                if (!rowvec_push(&groups[0].rows, filtered.rows[i])) {
                    free(groups);
                    ev_fail(e, "out of memory");
                    return 0;
                }
                i += 1;
            }
            ngroups = 1;
        } else {
            int i = 0;
            while (i < filtered.nrows) {
                EvalCtx row_ctx;
                memset(&row_ctx, 0, sizeof(row_ctx));
                row_ctx.cols = filtered.cols;
                row_ctx.ncols = filtered.ncols;
                row_ctx.row = filtered.rows[i].cells;
                row_ctx.nrow = filtered.rows[i].n;
                SqlVal *key = (SqlVal *)arena_alloc(e->arena,
                    (size_t)q->ngroup * sizeof(SqlVal));
                if (key == 0) {
                    int gi = 0;
                    while (gi < ngroups) { free(groups[gi].rows.items); gi += 1; }
                    free(groups);
                    ev_fail(e, "out of memory");
                    return 0;
                }
                int k = 0;
                while (k < q->ngroup) {
                    if (!eval_expr(e, &row_ctx, q->group_by[k], &key[k])) {
                        int gi = 0;
                        while (gi < ngroups) { free(groups[gi].rows.items); gi += 1; }
                        free(groups);
                        return 0;
                    }
                    k += 1;
                }
                int found = -1;
                int gi = 0;
                while (gi < ngroups) {
                    int eq = 0;
                    if (!row_values_equal(groups[gi].key, key, q->ngroup, &eq)) {
                        int g = 0;
                        while (g < ngroups) { free(groups[g].rows.items); g += 1; }
                        free(groups);
                        ev_fail(e, "GROUP BY comparison type mismatch");
                        return 0;
                    }
                    if (eq) {
                        found = gi;
                        break;
                    }
                    gi += 1;
                }
                if (found < 0) {
                    if (ngroups == capgroups) {
                        int next = capgroups == 0 ? 8 : capgroups * 2;
                        Group *grown = (Group *)realloc(groups, (size_t)next * sizeof(Group));
                        if (grown == 0) {
                            int g = 0;
                            while (g < ngroups) { free(groups[g].rows.items); g += 1; }
                            free(groups);
                            ev_fail(e, "out of memory");
                            return 0;
                        }
                        groups = grown;
                        capgroups = next;
                    }
                    memset(&groups[ngroups], 0, sizeof(Group));
                    groups[ngroups].key = key;
                    groups[ngroups].nkey = q->ngroup;
                    found = ngroups;
                    ngroups += 1;
                }
                if (!rowvec_push(&groups[found].rows, filtered.rows[i])) {
                    int g = 0;
                    while (g < ngroups) { free(groups[g].rows.items); g += 1; }
                    free(groups);
                    ev_fail(e, "out of memory");
                    return 0;
                }
                i += 1;
            }
        }
        int maxctx = ngroups > 0 ? ngroups : 1;
        ctxs = (EvalCtx *)arena_alloc(e->arena, (size_t)maxctx * sizeof(EvalCtx));
        if (ctxs == 0) {
            int gi = 0;
            while (gi < ngroups) { free(groups[gi].rows.items); gi += 1; }
            free(groups);
            ev_fail(e, "out of memory");
            return 0;
        }
        int gi = 0;
        while (gi < ngroups) {
            EvalCtx ctx;
            memset(&ctx, 0, sizeof(ctx));
            ctx.cols = filtered.cols;
            ctx.ncols = filtered.ncols;
            ctx.has_group = 1;
            if (groups[gi].rows.n > 0) {
                ctx.row = groups[gi].rows.items[0].cells;
                ctx.nrow = groups[gi].rows.items[0].n;
            } else {
                SqlVal *nulls = (SqlVal *)arena_alloc(e->arena,
                    (size_t)(filtered.ncols > 0 ? filtered.ncols : 1) * sizeof(SqlVal));
                if (nulls == 0) {
                    int g = 0;
                    while (g < ngroups) { free(groups[g].rows.items); g += 1; }
                    free(groups);
                    ev_fail(e, "out of memory");
                    return 0;
                }
                int c = 0;
                while (c < filtered.ncols) {
                    nulls[c] = val_null();
                    c += 1;
                }
                ctx.row = nulls;
                ctx.nrow = filtered.ncols;
            }
            SqlRow *grows = (SqlRow *)arena_alloc(e->arena,
                (size_t)(groups[gi].rows.n > 0 ? groups[gi].rows.n : 1) * sizeof(SqlRow));
            if (grows == 0) {
                int g = 0;
                while (g < ngroups) { free(groups[g].rows.items); g += 1; }
                free(groups);
                ev_fail(e, "out of memory");
                return 0;
            }
            if (groups[gi].rows.n > 0) {
                memcpy(grows, groups[gi].rows.items,
                       (size_t)groups[gi].rows.n * sizeof(SqlRow));
            }
            ctx.group_rows = grows;
            ctx.ngroup = groups[gi].rows.n;
            int keep = 1;
            if (q->has_having) {
                if (!eval_predicate(e, &ctx, q->having, &keep)) {
                    int g = 0;
                    while (g < ngroups) { free(groups[g].rows.items); g += 1; }
                    free(groups);
                    return 0;
                }
            }
            if (keep) {
                if (nctx == capctx) {
                    capctx = maxctx;
                }
                ctxs[nctx] = ctx;
                nctx += 1;
            }
            gi += 1;
        }
        gi = 0;
        while (gi < ngroups) {
            free(groups[gi].rows.items);
            gi += 1;
        }
        free(groups);
    } else {
        ctxs = (EvalCtx *)arena_alloc(e->arena,
            (size_t)(filtered.nrows > 0 ? filtered.nrows : 1) * sizeof(EvalCtx));
        if (ctxs == 0) {
            ev_fail(e, "out of memory");
            return 0;
        }
        int i = 0;
        while (i < filtered.nrows) {
            EvalCtx ctx;
            memset(&ctx, 0, sizeof(ctx));
            ctx.cols = filtered.cols;
            ctx.ncols = filtered.ncols;
            ctx.row = filtered.rows[i].cells;
            ctx.nrow = filtered.rows[i].n;
            int keep = 1;
            if (q->has_having) {
                if (!eval_predicate(e, &ctx, q->having, &keep)) {
                    return 0;
                }
            }
            if (keep) {
                ctxs[nctx] = ctx;
                nctx += 1;
            }
            i += 1;
        }
    }
    ProjVec proj;
    memset(&proj, 0, sizeof(proj));
    int ci = 0;
    while (ci < nctx) {
        SqlVal *values = 0;
        if (!eval_projection(e, q, &filtered, &ctxs[ci], &values, nnames)) {
            free(proj.items);
            return 0;
        }
        Alias *aliases = (Alias *)arena_alloc(e->arena,
            (size_t)(nnames > 0 ? nnames : 1) * sizeof(Alias));
        if (aliases == 0) {
            free(proj.items);
            ev_fail(e, "out of memory");
            return 0;
        }
        int a = 0;
        while (a < nnames) {
            aliases[a].name = names[a];
            aliases[a].value = values[a];
            a += 1;
        }
        EvalCtx octx = ctxs[ci];
        octx.aliases = aliases;
        octx.naliases = nnames;
        SqlVal *order = (SqlVal *)arena_alloc(e->arena,
            (size_t)(q->norders > 0 ? q->norders : 1) * sizeof(SqlVal));
        if (order == 0) {
            free(proj.items);
            ev_fail(e, "out of memory");
            return 0;
        }
        int oi = 0;
        while (oi < q->norders) {
            if (!eval_expr(e, &octx, q->orders[oi].expr, &order[oi])) {
                free(proj.items);
                return 0;
            }
            oi += 1;
        }
        ProjRow row = { values, nnames, order, q->norders };
        if (!projvec_push(&proj, row)) {
            free(proj.items);
            ev_fail(e, "out of memory");
            return 0;
        }
        ci += 1;
    }
    if (q->distinct) {
        ProjVec dedup;
        memset(&dedup, 0, sizeof(dedup));
        int i = 0;
        while (i < proj.n) {
            int seen = 0;
            int j = 0;
            while (j < dedup.n) {
                int eq = 0;
                if (!row_values_equal(dedup.items[j].values, proj.items[i].values,
                                      nnames, &eq)) {
                    free(proj.items);
                    free(dedup.items);
                    ev_fail(e, "DISTINCT comparison type mismatch");
                    return 0;
                }
                if (eq) {
                    seen = 1;
                    break;
                }
                j += 1;
            }
            if (!seen) {
                if (!projvec_push(&dedup, proj.items[i])) {
                    free(proj.items);
                    free(dedup.items);
                    ev_fail(e, "out of memory");
                    return 0;
                }
            }
            i += 1;
        }
        free(proj.items);
        proj = dedup;
    }
    if (q->norders > 0) {
        int i = 1;
        while (i < proj.n) {
            ProjRow x = proj.items[i];
            int j = i;
            while (j > 0) {
                int cmp = 0;
                if (!compare_proj(q, &proj.items[j - 1], &x, &cmp)) {
                    free(proj.items);
                    ev_fail(e, "ORDER BY comparison type mismatch");
                    return 0;
                }
                if (cmp <= 0) {
                    break;
                }
                proj.items[j] = proj.items[j - 1];
                j -= 1;
            }
            proj.items[j] = x;
            i += 1;
        }
    }
    int64_t start = q->offset;
    if (start < 0) start = 0;
    if (start > proj.n) start = proj.n;
    int64_t end = proj.n;
    if (q->has_limit) {
        int64_t limit = q->limit;
        if (limit < 0) limit = 0;
        end = start + limit;
        if (end > proj.n) end = proj.n;
    }
    int outn = (int)(end - start);
    SqlRow *rows = (SqlRow *)arena_alloc(e->arena,
        (size_t)(outn > 0 ? outn : 1) * sizeof(SqlRow));
    if (rows == 0) {
        free(proj.items);
        ev_fail(e, "out of memory");
        return 0;
    }
    int oi = 0;
    while (oi < outn) {
        ProjRow *pr = &proj.items[start + oi];
        rows[oi].cells = pr->values;
        rows[oi].n = pr->nvalues;
        oi += 1;
    }
    free(proj.items);
    out->cols = names;
    out->ncols = nnames;
    out->rows = rows;
    out->nrows = outn;
    return 1;
}

/* ------------------------------------------------------------------ */
/* CSV and JSON Lines output                                           */
/* ------------------------------------------------------------------ */

static void write_csv_field(FILE *out, SqlVal v, Arena *a) {
    if (v.tag == VAL_NULL) {
        return;
    }
    char *s = 0;
    size_t len = 0;
    if (!val_to_canonical(a, v, &s, &len)) {
        return;
    }
    int quote = 0;
    size_t i = 0;
    while (i < len) {
        if (s[i] == ',' || s[i] == '"' || s[i] == '\n' || s[i] == '\r') {
            quote = 1;
            break;
        }
        i += 1;
    }
    if (!quote) {
        fwrite(s, 1, len, out);
        return;
    }
    fputc('"', out);
    i = 0;
    while (i < len) {
        if (s[i] == '"') {
            fputc('"', out);
        }
        fputc(s[i], out);
        i += 1;
    }
    fputc('"', out);
}

static void write_json_string(FILE *out, const char *s, size_t len) {
    fputc('"', out);
    size_t i = 0;
    while (i < len) {
        unsigned char c = (unsigned char)s[i];
        if (c == '"') fputs("\\\"", out);
        else if (c == '\\') fputs("\\\\", out);
        else if (c == '\n') fputs("\\n", out);
        else if (c == '\r') fputs("\\r", out);
        else if (c == '\t') fputs("\\t", out);
        else if (c < 0x20) fprintf(out, "\\u%04x", (unsigned int)c);
        else fputc((int)c, out);
        i += 1;
    }
    fputc('"', out);
}

static void write_json_value(FILE *out, SqlVal v, Arena *a) {
    if (v.tag == VAL_NULL) {
        fputs("null", out);
        return;
    }
    if (v.tag == VAL_BOOL) {
        fputs(v.b ? "true" : "false", out);
        return;
    }
    if (v.tag == VAL_INT) {
        fprintf(out, "%" PRId64, v.i);
        return;
    }
    if (v.tag == VAL_FLOAT) {
        if (isnan(v.f) || isinf(v.f)) {
            fputs("null", out);
            return;
        }
        char *s = 0;
        size_t len = 0;
        if (val_to_canonical(a, v, &s, &len)) {
            fwrite(s, 1, len, out);
        } else {
            fputs("null", out);
        }
        return;
    }
    if (v.tag == VAL_TEXT) {
        write_json_string(out, v.s, v.len);
        return;
    }
    char *s = 0;
    size_t len = 0;
    if (val_to_canonical(a, v, &s, &len)) {
        write_json_string(out, s, len);
    } else {
        fputs("null", out);
    }
}

static void render_csv(FILE *out, const SqlRelation *rel, Arena *a) {
    int c = 0;
    while (c < rel->ncols) {
        if (c > 0) fputc(',', out);
        SqlVal v = val_text(rel->cols[c], strlen(rel->cols[c]));
        write_csv_field(out, v, a);
        c += 1;
    }
    fputc('\n', out);
    int r = 0;
    while (r < rel->nrows) {
        c = 0;
        while (c < rel->ncols) {
            if (c > 0) fputc(',', out);
            if (c < rel->rows[r].n) {
                write_csv_field(out, rel->rows[r].cells[c], a);
            }
            c += 1;
        }
        fputc('\n', out);
        r += 1;
    }
}

static void render_jsonl(FILE *out, const SqlRelation *rel, Arena *a) {
    int r = 0;
    while (r < rel->nrows) {
        fputc('{', out);
        int c = 0;
        while (c < rel->ncols) {
            if (c > 0) fputc(',', out);
            write_json_string(out, rel->cols[c], strlen(rel->cols[c]));
            fputc(':', out);
            if (c < rel->rows[r].n) {
                write_json_value(out, rel->rows[r].cells[c], a);
            } else {
                fputs("null", out);
            }
            c += 1;
        }
        fputs("}\n", out);
        r += 1;
    }
}

int sql_execute(SqlDatabase *db, const char *sql, const char *format,
                FILE *out, char *error, size_t error_cap) {
    if (db == 0 || sql == 0 || out == 0) {
        set_error(error, error_cap, "invalid execute arguments");
        return 1;
    }
    int json = ieq(format, "jsonl") || ieq(format, "json");
    if (!json && !ieq(format, "csv")) {
        set_error(error, error_cap, "unknown format %s", format);
        return 1;
    }
    Arena arena;
    memset(&arena, 0, sizeof(arena));
    SelectQuery *q = parse_sql(&arena, sql, error, error_cap);
    if (q == 0) {
        arena_destroy(&arena);
        return 1;
    }
    Eval e;
    memset(&e, 0, sizeof(e));
    e.arena = &arena;
    e.error = error;
    e.error_cap = error_cap;
    SqlRelation rel;
    memset(&rel, 0, sizeof(rel));
    if (!execute_query(&e, db, q, &rel)) {
        if (!e.failed) {
            set_error(error, error_cap, "query execution failed");
        }
        arena_destroy(&arena);
        return 1;
    }
    if (json) {
        render_jsonl(out, &rel, &arena);
    } else {
        render_csv(out, &rel, &arena);
    }
    arena_destroy(&arena);
    return 0;
}
