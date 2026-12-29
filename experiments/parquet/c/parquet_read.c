#include "parquet.h"
#include <string.h>

#define PARQUET_MAX_SCHEMA (PARQUET_MAX_COLUMNS + 2)
#define PARQUET_MAX_PAGE_VALUES PARQUET_MAX_ROWS

#define TYPE_BOOLEAN 0
#define TYPE_INT32 1
#define TYPE_INT64 2
#define TYPE_FLOAT 4
#define TYPE_DOUBLE 5
#define TYPE_BYTE_ARRAY 6

#define REP_REQUIRED 0
#define REP_OPTIONAL 1

#define ENCODING_PLAIN 0
#define ENCODING_RLE 3
#define CODEC_UNCOMPRESSED 0
#define PAGE_DATA_PAGE 0

#define CT_STOP 0
#define CT_BOOLEAN_TRUE 1
#define CT_BOOLEAN_FALSE 2
#define CT_BYTE 3
#define CT_I16 4
#define CT_I32 5
#define CT_I64 6
#define CT_DOUBLE 7
#define CT_BINARY 8
#define CT_LIST 9
#define CT_SET 10
#define CT_MAP 11
#define CT_STRUCT 12

typedef struct {
    const uint8_t *data;
    uint64_t length;
    uint64_t pos;
} Reader;

typedef struct {
    int has_type;
    int type;
    int has_type_length;
    int type_length;
    int has_repetition;
    int repetition;
    char name[PARQUET_MAX_NAME];
    int has_num_children;
    int num_children;
    int has_converted;
    int converted;
} SchemaElement;

typedef struct {
    int type;
    int has_plain;
    int path_count;
    char path[PARQUET_MAX_NAME];
    int codec;
    int64_t num_values;
    int64_t data_page_offset;
    int has_dictionary_offset;
    int64_t dictionary_page_offset;
} ColumnMetaData;

typedef struct {
    int64_t file_offset;
    int has_meta;
    ColumnMetaData meta;
} ColumnChunk;

typedef struct {
    ColumnChunk columns[PARQUET_MAX_COLUMNS];
    int column_count;
    int64_t num_rows;
} RowGroup;

typedef struct {
    int version;
    SchemaElement schema[PARQUET_MAX_SCHEMA];
    int schema_count;
    int64_t num_rows;
    RowGroup row_groups[PARQUET_MAX_ROW_GROUPS];
    int row_group_count;
} FileMetaData;

typedef struct {
    int type;
    int uncompressed_size;
    int compressed_size;
    int has_data;
    int num_values;
    int encoding;
    int def_encoding;
    int rep_encoding;
} PageHeader;

static void set_error(char *error, uint64_t capacity, const char *message) {
    if (error == 0 || capacity == 0) {
        return;
    }
    uint64_t n = (uint64_t)strlen(message);
    if (n >= capacity) {
        n = capacity - 1;
    }
    memcpy(error, message, (size_t)n);
    error[n] = 0;
}

static int read_byte(Reader *r, uint8_t *out) {
    if (r->pos >= r->length) {
        return 0;
    }
    *out = r->data[r->pos];
    r->pos += 1;
    return 1;
}

static int read_exact(Reader *r, uint64_t n, const uint8_t **out) {
    if (n > r->length - r->pos) {
        return 0;
    }
    if (out != 0) {
        *out = r->data + r->pos;
    }
    r->pos += n;
    return 1;
}

static int skip_bytes(Reader *r, uint64_t n) {
    return read_exact(r, n, 0);
}

static int read_varint(Reader *r, uint64_t *out) {
    uint64_t value = 0;
    int shift = 0;
    while (1) {
        uint8_t b = 0;
        if (!read_byte(r, &b)) {
            return 0;
        }
        if (shift >= 64) {
            return 0;
        }
        value |= ((uint64_t)(b & 0x7f)) << shift;
        if ((b & 0x80) == 0) {
            *out = value;
            return 1;
        }
        shift += 7;
        if (shift > 63) {
            return 0;
        }
    }
}

static int read_zigzag(Reader *r, int64_t *out) {
    uint64_t raw = 0;
    if (!read_varint(r, &raw)) {
        return 0;
    }
    if ((raw & 1) != 0) {
        *out = -(int64_t)(raw >> 1) - 1;
    } else {
        *out = (int64_t)(raw >> 1);
    }
    return 1;
}

static int read_i32(Reader *r, int *out) {
    int64_t v = 0;
    if (!read_zigzag(r, &v)) {
        return 0;
    }
    *out = (int)v;
    return 1;
}

static int read_i64(Reader *r, int64_t *out) {
    return read_zigzag(r, out);
}

static int read_list_header(Reader *r, int *kind, int *size) {
    uint8_t b = 0;
    if (!read_byte(r, &b)) {
        return 0;
    }
    int k = (int)(b & 0x0f);
    uint64_t n = (uint64_t)(b >> 4);
    if (n == 15) {
        if (!read_varint(r, &n)) {
            return 0;
        }
    }
    if (n > 1000000) {
        return 0;
    }
    *kind = k;
    *size = (int)n;
    return 1;
}

static int field_header(Reader *r, int *last_id, int *id, int *kind) {
    uint8_t b = 0;
    if (!read_byte(r, &b)) {
        return -1;
    }
    if (b == CT_STOP) {
        return 0;
    }
    int k = (int)(b & 0x0f);
    int delta = (int)(b >> 4);
    if (delta == 0) {
        int64_t fid = 0;
        if (!read_zigzag(r, &fid)) {
            return -1;
        }
        if (fid < -32768 || fid > 32767) {
            return -1;
        }
        *id = (int)fid;
    } else {
        *id = *last_id + delta;
    }
    *last_id = *id;
    *kind = k;
    return 1;
}

static int skip_field(Reader *r, int kind, int in_collection);

static int skip_struct(Reader *r) {
    int last = 0;
    while (1) {
        int id = 0;
        int kind = 0;
        int rc = field_header(r, &last, &id, &kind);
        if (rc == 0) {
            return 1;
        }
        if (rc < 0) {
            return 0;
        }
        if (!skip_field(r, kind, 0)) {
            return 0;
        }
    }
}

static int skip_field(Reader *r, int kind, int in_collection) {
    if (kind == CT_BOOLEAN_TRUE || kind == CT_BOOLEAN_FALSE) {
        if (in_collection) {
            return skip_bytes(r, 1);
        }
        return 1;
    }
    if (kind == CT_BYTE) {
        return skip_bytes(r, 1);
    }
    if (kind == CT_I16 || kind == CT_I32 || kind == CT_I64) {
        uint64_t ignored = 0;
        return read_varint(r, &ignored);
    }
    if (kind == CT_DOUBLE) {
        return skip_bytes(r, 8);
    }
    if (kind == CT_BINARY) {
        uint64_t n = 0;
        if (!read_varint(r, &n)) {
            return 0;
        }
        return skip_bytes(r, n);
    }
    if (kind == CT_LIST || kind == CT_SET) {
        int elem_kind = 0;
        int n = 0;
        if (!read_list_header(r, &elem_kind, &n)) {
            return 0;
        }
        int i = 0;
        while (i < n) {
            if (!skip_field(r, elem_kind, 1)) {
                return 0;
            }
            i += 1;
        }
        return 1;
    }
    if (kind == CT_MAP) {
        uint64_t n = 0;
        if (!read_varint(r, &n)) {
            return 0;
        }
        if (n == 0) {
            return 1;
        }
        uint8_t kv = 0;
        if (!read_byte(r, &kv)) {
            return 0;
        }
        int key_kind = (int)(kv >> 4);
        int val_kind = (int)(kv & 0x0f);
        uint64_t i = 0;
        while (i < n) {
            if (!skip_field(r, key_kind, 1)) {
                return 0;
            }
            if (!skip_field(r, val_kind, 1)) {
                return 0;
            }
            i += 1;
        }
        return 1;
    }
    if (kind == CT_STRUCT) {
        return skip_struct(r);
    }
    return 0;
}

static int read_string(Reader *r, char *out, uint64_t capacity) {
    uint64_t n = 0;
    if (!read_varint(r, &n)) {
        return 0;
    }
    if (n >= capacity) {
        return 0;
    }
    const uint8_t *p = 0;
    if (!read_exact(r, n, &p)) {
        return 0;
    }
    if (n > 0) {
        memcpy(out, p, (size_t)n);
    }
    out[n] = 0;
    return 1;
}

static int parse_schema_element(Reader *r, SchemaElement *e) {
    memset(e, 0, sizeof(*e));
    int last = 0;
    while (1) {
        int id = 0;
        int kind = 0;
        int rc = field_header(r, &last, &id, &kind);
        if (rc == 0) {
            return 1;
        }
        if (rc < 0) {
            return 0;
        }
        if (id == 1) {
            if (kind != CT_I32 || !read_i32(r, &e->type)) {
                return 0;
            }
            e->has_type = 1;
        } else if (id == 2) {
            if (kind != CT_I32 || !read_i32(r, &e->type_length)) {
                return 0;
            }
            e->has_type_length = 1;
        } else if (id == 3) {
            if (kind != CT_I32 || !read_i32(r, &e->repetition)) {
                return 0;
            }
            e->has_repetition = 1;
        } else if (id == 4) {
            if (kind != CT_BINARY || !read_string(r, e->name, PARQUET_MAX_NAME)) {
                return 0;
            }
        } else if (id == 5) {
            if (kind != CT_I32 || !read_i32(r, &e->num_children)) {
                return 0;
            }
            e->has_num_children = 1;
        } else if (id == 6) {
            if (kind != CT_I32 || !read_i32(r, &e->converted)) {
                return 0;
            }
            e->has_converted = 1;
        } else {
            if (!skip_field(r, kind, 0)) {
                return 0;
            }
        }
    }
}

static int parse_column_metadata(Reader *r, ColumnMetaData *m) {
    memset(m, 0, sizeof(*m));
    m->type = -1;
    m->codec = -1;
    int last = 0;
    while (1) {
        int id = 0;
        int kind = 0;
        int rc = field_header(r, &last, &id, &kind);
        if (rc == 0) {
            return 1;
        }
        if (rc < 0) {
            return 0;
        }
        if (id == 1) {
            if (kind != CT_I32 || !read_i32(r, &m->type)) {
                return 0;
            }
        } else if (id == 2) {
            if (kind != CT_LIST) {
                return 0;
            }
            int elem_kind = 0;
            int n = 0;
            if (!read_list_header(r, &elem_kind, &n)) {
                return 0;
            }
            if (elem_kind != CT_I32) {
                return 0;
            }
            int i = 0;
            while (i < n) {
                int enc = 0;
                if (!read_i32(r, &enc)) {
                    return 0;
                }
                if (enc == ENCODING_PLAIN) {
                    m->has_plain = 1;
                }
                i += 1;
            }
        } else if (id == 3) {
            if (kind != CT_LIST) {
                return 0;
            }
            int elem_kind = 0;
            int n = 0;
            if (!read_list_header(r, &elem_kind, &n)) {
                return 0;
            }
            if (elem_kind != CT_BINARY || n <= 0 || n > PARQUET_MAX_PATH) {
                return 0;
            }
            int i = 0;
            while (i < n) {
                char tmp[PARQUET_MAX_NAME];
                if (!read_string(r, tmp, PARQUET_MAX_NAME)) {
                    return 0;
                }
                if (i == 0) {
                    memcpy(m->path, tmp, sizeof(m->path));
                }
                i += 1;
            }
            m->path_count = n;
        } else if (id == 4) {
            if (kind != CT_I32 || !read_i32(r, &m->codec)) {
                return 0;
            }
        } else if (id == 5) {
            if (kind != CT_I64 || !read_i64(r, &m->num_values)) {
                return 0;
            }
        } else if (id == 6 || id == 7) {
            int64_t ignored = 0;
            if (kind != CT_I64 || !read_i64(r, &ignored)) {
                return 0;
            }
        } else if (id == 9) {
            if (kind != CT_I64 || !read_i64(r, &m->data_page_offset)) {
                return 0;
            }
        } else if (id == 11) {
            if (kind != CT_I64 || !read_i64(r, &m->dictionary_page_offset)) {
                return 0;
            }
            m->has_dictionary_offset = 1;
        } else {
            if (!skip_field(r, kind, 0)) {
                return 0;
            }
        }
    }
}

static int parse_column_chunk(Reader *r, ColumnChunk *c) {
    memset(c, 0, sizeof(*c));
    int last = 0;
    while (1) {
        int id = 0;
        int kind = 0;
        int rc = field_header(r, &last, &id, &kind);
        if (rc == 0) {
            return 1;
        }
        if (rc < 0) {
            return 0;
        }
        if (id == 2) {
            if (kind != CT_I64 || !read_i64(r, &c->file_offset)) {
                return 0;
            }
        } else if (id == 3) {
            if (kind != CT_STRUCT || !parse_column_metadata(r, &c->meta)) {
                return 0;
            }
            c->has_meta = 1;
        } else {
            if (!skip_field(r, kind, 0)) {
                return 0;
            }
        }
    }
}

static int parse_row_group(Reader *r, RowGroup *g) {
    memset(g, 0, sizeof(*g));
    int last = 0;
    while (1) {
        int id = 0;
        int kind = 0;
        int rc = field_header(r, &last, &id, &kind);
        if (rc == 0) {
            return 1;
        }
        if (rc < 0) {
            return 0;
        }
        if (id == 1) {
            if (kind != CT_LIST) {
                return 0;
            }
            int elem_kind = 0;
            int n = 0;
            if (!read_list_header(r, &elem_kind, &n)) {
                return 0;
            }
            if (elem_kind != CT_STRUCT || n > PARQUET_MAX_COLUMNS) {
                return 0;
            }
            int i = 0;
            while (i < n) {
                if (!parse_column_chunk(r, &g->columns[i])) {
                    return 0;
                }
                i += 1;
            }
            g->column_count = n;
        } else if (id == 2) {
            int64_t ignored = 0;
            if (kind != CT_I64 || !read_i64(r, &ignored)) {
                return 0;
            }
        } else if (id == 3) {
            if (kind != CT_I64 || !read_i64(r, &g->num_rows)) {
                return 0;
            }
        } else {
            if (!skip_field(r, kind, 0)) {
                return 0;
            }
        }
    }
}

static int parse_file_metadata(Reader *r, FileMetaData *m) {
    memset(m, 0, sizeof(*m));
    int last = 0;
    while (1) {
        int id = 0;
        int kind = 0;
        int rc = field_header(r, &last, &id, &kind);
        if (rc == 0) {
            return 1;
        }
        if (rc < 0) {
            return 0;
        }
        if (id == 1) {
            if (kind != CT_I32 || !read_i32(r, &m->version)) {
                return 0;
            }
        } else if (id == 2) {
            if (kind != CT_LIST) {
                return 0;
            }
            int elem_kind = 0;
            int n = 0;
            if (!read_list_header(r, &elem_kind, &n)) {
                return 0;
            }
            if (elem_kind != CT_STRUCT || n <= 0 || n > PARQUET_MAX_SCHEMA) {
                return 0;
            }
            int i = 0;
            while (i < n) {
                if (!parse_schema_element(r, &m->schema[i])) {
                    return 0;
                }
                i += 1;
            }
            m->schema_count = n;
        } else if (id == 3) {
            if (kind != CT_I64 || !read_i64(r, &m->num_rows)) {
                return 0;
            }
        } else if (id == 4) {
            if (kind != CT_LIST) {
                return 0;
            }
            int elem_kind = 0;
            int n = 0;
            if (!read_list_header(r, &elem_kind, &n)) {
                return 0;
            }
            if (elem_kind != CT_STRUCT || n > PARQUET_MAX_ROW_GROUPS) {
                return 0;
            }
            int i = 0;
            while (i < n) {
                if (!parse_row_group(r, &m->row_groups[i])) {
                    return 0;
                }
                i += 1;
            }
            m->row_group_count = n;
        } else {
            if (!skip_field(r, kind, 0)) {
                return 0;
            }
        }
    }
}

static int parse_page_header(Reader *r, PageHeader *h) {
    memset(h, 0, sizeof(*h));
    h->encoding = -1;
    h->def_encoding = -1;
    h->rep_encoding = -1;
    int last = 0;
    while (1) {
        int id = 0;
        int kind = 0;
        int rc = field_header(r, &last, &id, &kind);
        if (rc == 0) {
            return 1;
        }
        if (rc < 0) {
            return 0;
        }
        if (id == 1) {
            if (kind != CT_I32 || !read_i32(r, &h->type)) {
                return 0;
            }
        } else if (id == 2) {
            if (kind != CT_I32 || !read_i32(r, &h->uncompressed_size)) {
                return 0;
            }
        } else if (id == 3) {
            if (kind != CT_I32 || !read_i32(r, &h->compressed_size)) {
                return 0;
            }
        } else if (id == 5) {
            if (kind != CT_STRUCT) {
                return 0;
            }
            int inner_last = 0;
            while (1) {
                int inner_id = 0;
                int inner_kind = 0;
                int inner_rc = field_header(r, &inner_last, &inner_id, &inner_kind);
                if (inner_rc == 0) {
                    break;
                }
                if (inner_rc < 0) {
                    return 0;
                }
                if (inner_id == 1) {
                    if (inner_kind != CT_I32 || !read_i32(r, &h->num_values)) {
                        return 0;
                    }
                } else if (inner_id == 2) {
                    if (inner_kind != CT_I32 || !read_i32(r, &h->encoding)) {
                        return 0;
                    }
                } else if (inner_id == 3) {
                    if (inner_kind != CT_I32 || !read_i32(r, &h->def_encoding)) {
                        return 0;
                    }
                } else if (inner_id == 4) {
                    if (inner_kind != CT_I32 || !read_i32(r, &h->rep_encoding)) {
                        return 0;
                    }
                } else {
                    if (!skip_field(r, inner_kind, 0)) {
                        return 0;
                    }
                }
            }
            h->has_data = 1;
        } else {
            if (!skip_field(r, kind, 0)) {
                return 0;
            }
        }
    }
}

static uint32_t read_u32_le(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static uint64_t read_u64_le(const uint8_t *p) {
    uint64_t v = 0;
    int i = 0;
    while (i < 8) {
        v |= ((uint64_t)p[i]) << (i * 8);
        i += 1;
    }
    return v;
}

static int64_t signed_from_u64(uint64_t raw) {
    if ((raw & 0x8000000000000000ULL) != 0) {
        return -1 - (int64_t)(~raw);
    }
    return (int64_t)raw;
}

static int64_t signed_from_u32(uint32_t raw) {
    if ((raw & 0x80000000U) != 0) {
        return -1 - (int64_t)(~raw & 0xffffffffU);
    }
    return (int64_t)raw;
}

static int decode_plain_values(const uint8_t *data, uint64_t available,
                               int physical_type, int count,
                               ParquetValue *out, uint64_t *consumed) {
    if (count < 0 || count > PARQUET_MAX_PAGE_VALUES) {
        return 0;
    }
    if (physical_type == TYPE_BOOLEAN) {
        uint64_t need = (uint64_t)((count + 7) / 8);
        if (available < need) {
            return 0;
        }
        int i = 0;
        while (i < count) {
            uint8_t byte = data[i / 8];
            memset(&out[i], 0, sizeof(out[i]));
            out[i].tag = PARQUET_TAG_BOOL;
            out[i].bool_value = (int)((byte >> (i % 8)) & 1);
            i += 1;
        }
        *consumed = need;
        return 1;
    }
    if (physical_type == TYPE_INT32) {
        uint64_t need = (uint64_t)count * 4;
        if (available < need) {
            return 0;
        }
        int i = 0;
        while (i < count) {
            memset(&out[i], 0, sizeof(out[i]));
            out[i].tag = PARQUET_TAG_INT32;
            out[i].int_value = signed_from_u32(read_u32_le(data + (uint64_t)i * 4));
            i += 1;
        }
        *consumed = need;
        return 1;
    }
    if (physical_type == TYPE_INT64) {
        uint64_t need = (uint64_t)count * 8;
        if (available < need) {
            return 0;
        }
        int i = 0;
        while (i < count) {
            memset(&out[i], 0, sizeof(out[i]));
            out[i].tag = PARQUET_TAG_INT64;
            out[i].int_value = signed_from_u64(read_u64_le(data + (uint64_t)i * 8));
            i += 1;
        }
        *consumed = need;
        return 1;
    }
    if (physical_type == TYPE_FLOAT) {
        uint64_t need = (uint64_t)count * 4;
        if (available < need) {
            return 0;
        }
        int i = 0;
        while (i < count) {
            memset(&out[i], 0, sizeof(out[i]));
            out[i].tag = PARQUET_TAG_FLOAT;
            out[i].bits = (uint64_t)read_u32_le(data + (uint64_t)i * 4);
            i += 1;
        }
        *consumed = need;
        return 1;
    }
    if (physical_type == TYPE_DOUBLE) {
        uint64_t need = (uint64_t)count * 8;
        if (available < need) {
            return 0;
        }
        int i = 0;
        while (i < count) {
            memset(&out[i], 0, sizeof(out[i]));
            out[i].tag = PARQUET_TAG_DOUBLE;
            out[i].bits = read_u64_le(data + (uint64_t)i * 8);
            i += 1;
        }
        *consumed = need;
        return 1;
    }
    if (physical_type == TYPE_BYTE_ARRAY) {
        uint64_t pos = 0;
        int i = 0;
        while (i < count) {
            if (available - pos < 4) {
                return 0;
            }
            uint32_t n = read_u32_le(data + pos);
            pos += 4;
            if ((uint64_t)n > available - pos) {
                return 0;
            }
            memset(&out[i], 0, sizeof(out[i]));
            out[i].tag = PARQUET_TAG_BYTES;
            out[i].bytes = data + pos;
            out[i].bytes_len = n;
            pos += (uint64_t)n;
            i += 1;
        }
        *consumed = pos;
        return 1;
    }
    return 0;
}

static int decode_levels(const uint8_t *data, uint64_t length, int count,
                         uint8_t *levels) {
    if (count < 0 || count > PARQUET_MAX_PAGE_VALUES) {
        return 0;
    }
    Reader r;
    r.data = data;
    r.length = length;
    r.pos = 0;
    int produced = 0;
    while (produced < count) {
        uint64_t header = 0;
        if (!read_varint(&r, &header)) {
            return 0;
        }
        if ((header & 1) == 0) {
            uint64_t run = header >> 1;
            if (run == 0 || run > (uint64_t)(count - produced)) {
                return 0;
            }
            uint8_t v = 0;
            if (!read_byte(&r, &v) || v > 1) {
                return 0;
            }
            uint64_t j = 0;
            while (j < run) {
                levels[produced] = v;
                produced += 1;
                j += 1;
            }
        } else {
            uint64_t groups = header >> 1;
            if (groups == 0 || groups > length - r.pos) {
                return 0;
            }
            uint64_t g = 0;
            while (g < groups) {
                uint8_t byte = 0;
                if (!read_byte(&r, &byte)) {
                    return 0;
                }
                int bit = 0;
                while (bit < 8) {
                    if (produced < count) {
                        levels[produced] = (uint8_t)((byte >> bit) & 1);
                        produced += 1;
                    }
                    bit += 1;
                }
                g += 1;
            }
        }
    }
    return r.pos == length;
}

static int decode_page_cells(int physical_type, int repetition,
                             const PageHeader *h, const uint8_t *payload,
                             uint64_t payload_len, ParquetValue *cells,
                             int *cell_count) {
    if (!h->has_data || h->type != PAGE_DATA_PAGE) {
        return 0;
    }
    if (h->encoding != ENCODING_PLAIN) {
        return 0;
    }
    if (h->def_encoding != ENCODING_RLE || h->rep_encoding != ENCODING_RLE) {
        return 0;
    }
    if (h->num_values <= 0 || h->num_values > PARQUET_MAX_PAGE_VALUES) {
        return 0;
    }
    if (h->compressed_size < 0 || h->uncompressed_size < 0) {
        return 0;
    }
    if (h->compressed_size != h->uncompressed_size) {
        return 0;
    }
    int count = h->num_values;
    if (repetition == REP_REQUIRED) {
        ParquetValue values[PARQUET_MAX_PAGE_VALUES];
        uint64_t used = 0;
        if (!decode_plain_values(payload, payload_len, physical_type, count, values, &used)) {
            return 0;
        }
        if (used != payload_len) {
            return 0;
        }
        int i = 0;
        while (i < count) {
            cells[i] = values[i];
            i += 1;
        }
        *cell_count = count;
        return 1;
    }
    if (repetition == REP_OPTIONAL) {
        if (payload_len < 4) {
            return 0;
        }
        uint32_t level_len = read_u32_le(payload);
        if ((uint64_t)level_len > payload_len - 4) {
            return 0;
        }
        uint8_t levels[PARQUET_MAX_PAGE_VALUES];
        if (!decode_levels(payload + 4, (uint64_t)level_len, count, levels)) {
            return 0;
        }
        int defined = 0;
        int i = 0;
        while (i < count) {
            if (levels[i]) {
                defined += 1;
            }
            i += 1;
        }
        const uint8_t *value_data = payload + 4 + (uint64_t)level_len;
        uint64_t value_len = payload_len - 4 - (uint64_t)level_len;
        ParquetValue values[PARQUET_MAX_PAGE_VALUES];
        uint64_t used = 0;
        if (!decode_plain_values(value_data, value_len, physical_type, defined, values, &used)) {
            return 0;
        }
        if (used != value_len) {
            return 0;
        }
        int vi = 0;
        i = 0;
        while (i < count) {
            if (levels[i]) {
                cells[i] = values[vi];
                vi += 1;
            } else {
                memset(&cells[i], 0, sizeof(cells[i]));
                cells[i].tag = PARQUET_TAG_NULL;
            }
            i += 1;
        }
        *cell_count = count;
        return 1;
    }
    return 0;
}

static int decode_column_chunk(const uint8_t *data, uint64_t data_limit,
                               const SchemaElement *schema, const ColumnChunk *chunk,
                               int row_count, ParquetValue *cells) {
    if (!chunk->has_meta) {
        return 0;
    }
    const ColumnMetaData *m = &chunk->meta;
    if (m->type != schema->type || m->codec != CODEC_UNCOMPRESSED) {
        return 0;
    }
    if (!m->has_plain || m->has_dictionary_offset) {
        return 0;
    }
    if (m->path_count != 1 || strcmp(m->path, schema->name) != 0) {
        return 0;
    }
    if (row_count < 0 || row_count > PARQUET_MAX_ROWS || m->num_values != row_count) {
        return 0;
    }
    if (m->data_page_offset < 4) {
        return 0;
    }
    uint64_t pos = (uint64_t)m->data_page_offset;
    if (pos >= data_limit) {
        return 0;
    }
    int seen = 0;
    while (seen < row_count) {
        Reader r;
        r.data = data;
        r.length = data_limit;
        r.pos = pos;
        PageHeader h;
        if (!parse_page_header(&r, &h)) {
            return 0;
        }
        uint64_t payload_start = r.pos;
        if (h.compressed_size < 0 || h.uncompressed_size < 0 ||
            h.compressed_size != h.uncompressed_size) {
            return 0;
        }
        uint64_t payload_len = (uint64_t)h.compressed_size;
        if (payload_start > data_limit || payload_len > data_limit - payload_start) {
            return 0;
        }
        ParquetValue page_cells[PARQUET_MAX_PAGE_VALUES];
        int page_count = 0;
        if (!decode_page_cells(schema->type, schema->repetition, &h,
                               data + payload_start, payload_len,
                               page_cells, &page_count)) {
            return 0;
        }
        if (page_count <= 0 || seen + page_count > row_count) {
            return 0;
        }
        int i = 0;
        while (i < page_count) {
            cells[seen + i] = page_cells[i];
            i += 1;
        }
        seen += page_count;
        pos = payload_start + payload_len;
    }
    return seen == row_count;
}

static int validate_metadata(const FileMetaData *m, uint64_t footer_start,
                             int *column_count) {
    if (m->schema_count < 1) {
        return 0;
    }
    const SchemaElement *root = &m->schema[0];
    if (root->has_type) {
        return 0;
    }
    if (!root->has_num_children || root->num_children != m->schema_count - 1) {
        return 0;
    }
    int cols = m->schema_count - 1;
    if (cols < 0 || cols > PARQUET_MAX_COLUMNS) {
        return 0;
    }
    if (m->num_rows < 0 || m->num_rows > PARQUET_MAX_ROWS) {
        return 0;
    }
    int i = 1;
    while (i < m->schema_count) {
        const SchemaElement *e = &m->schema[i];
        if (!e->has_type || !e->has_repetition) {
            return 0;
        }
        if (e->repetition != REP_REQUIRED && e->repetition != REP_OPTIONAL) {
            return 0;
        }
        if (e->has_num_children && e->num_children != 0) {
            return 0;
        }
        if (e->type != TYPE_BOOLEAN && e->type != TYPE_INT32 &&
            e->type != TYPE_INT64 && e->type != TYPE_FLOAT &&
            e->type != TYPE_DOUBLE && e->type != TYPE_BYTE_ARRAY) {
            return 0;
        }
        if (e->name[0] == 0) {
            return 0;
        }
        i += 1;
    }
    if (m->row_group_count > 0 && footer_start < 12) {
        return 0;
    }
    *column_count = cols;
    return 1;
}

int parquet_read(const uint8_t *data, uint64_t length, ParquetTable *out,
                 char *error, uint64_t error_capacity) {
    if (data == 0 || out == 0) {
        set_error(error, error_capacity, "parquet: null argument");
        return 1;
    }
    memset(out, 0, sizeof(*out));
    if (length < 12) {
        set_error(error, error_capacity, "parquet: file shorter than the minimum header and footer");
        return 1;
    }
    if (data[0] != 'P' || data[1] != 'A' || data[2] != 'R' || data[3] != '1') {
        set_error(error, error_capacity, "parquet: missing leading PAR1 magic");
        return 1;
    }
    if (data[length - 4] != 'P' || data[length - 3] != 'A' ||
        data[length - 2] != 'R' || data[length - 1] != '1') {
        set_error(error, error_capacity, "parquet: missing trailing PAR1 magic");
        return 1;
    }
    uint64_t footer_length = (uint64_t)read_u32_le(data + length - 8);
    if (footer_length > length - 12) {
        set_error(error, error_capacity, "parquet: footer length exceeds file bounds");
        return 1;
    }
    uint64_t footer_start = length - 8 - footer_length;
    Reader footer;
    footer.data = data + footer_start;
    footer.length = footer_length;
    footer.pos = 0;
    FileMetaData meta;
    if (!parse_file_metadata(&footer, &meta)) {
        set_error(error, error_capacity, "parquet: malformed Thrift Compact metadata");
        return 1;
    }
    int column_count = 0;
    if (!validate_metadata(&meta, footer_start, &column_count)) {
        set_error(error, error_capacity, "parquet: unsupported or invalid schema or footers");
        return 1;
    }
    out->column_count = column_count;
    int c = 0;
    while (c < column_count) {
        const SchemaElement *e = &meta.schema[c + 1];
        ParquetColumn *col = &out->columns[c];
        memset(col, 0, sizeof(*col));
        memcpy(col->name, e->name, sizeof(col->name));
        col->physical_type = e->type;
        col->repetition_type = e->repetition;
        col->converted_type = e->has_converted ? e->converted : -1;
        c += 1;
    }
    int row_base = 0;
    int g = 0;
    while (g < meta.row_group_count) {
        const RowGroup *group = &meta.row_groups[g];
        if (group->num_rows < 0 || group->num_rows > PARQUET_MAX_ROWS) {
            set_error(error, error_capacity, "parquet: row group row count out of bounds");
            return 1;
        }
        if (group->column_count != column_count) {
            set_error(error, error_capacity, "parquet: row group column count differs from schema");
            return 1;
        }
        if (row_base + (int)group->num_rows > PARQUET_MAX_ROWS) {
            set_error(error, error_capacity, "parquet: relation exceeds the bounded row capacity");
            return 1;
        }
        c = 0;
        while (c < column_count) {
            ParquetValue column_cells[PARQUET_MAX_ROWS];
            if (!decode_column_chunk(data, footer_start, &meta.schema[c + 1],
                                     &group->columns[c], (int)group->num_rows,
                                     column_cells)) {
                set_error(error, error_capacity, "parquet: malformed or unsupported column chunk or page");
                return 1;
            }
            int r = 0;
            while (r < (int)group->num_rows) {
                out->cells[row_base + r][c] = column_cells[r];
                r += 1;
            }
            c += 1;
        }
        row_base += (int)group->num_rows;
        g += 1;
    }
    if (row_base != meta.num_rows) {
        set_error(error, error_capacity, "parquet: decoded row count differs from footer num_rows");
        return 1;
    }
    out->row_count = row_base;
    return 0;
}
