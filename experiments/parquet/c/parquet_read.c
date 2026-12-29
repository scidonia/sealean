#include "parquet.h"
#include <stdlib.h>
#include <string.h>

#define PARQUET_MAX_METADATA_COLUMNS 128
#define PARQUET_MAX_METADATA_ROW_GROUPS 128
#define PARQUET_MAX_SCHEMA (PARQUET_MAX_METADATA_COLUMNS + 2)
#define PARQUET_MAX_VALUES (4u * 1024u * 1024u)
#define PARQUET_MAX_DECOMPRESSED (64u * 1024u * 1024u)

#define TYPE_BOOLEAN 0
#define TYPE_INT32 1
#define TYPE_INT64 2
#define TYPE_FLOAT 4
#define TYPE_DOUBLE 5
#define TYPE_BYTE_ARRAY 6
#define TYPE_FIXED_LEN_BYTE_ARRAY 7

#define REP_REQUIRED 0
#define REP_OPTIONAL 1

#define ENCODING_PLAIN 0
#define ENCODING_PLAIN_DICTIONARY 2
#define ENCODING_RLE 3
#define ENCODING_RLE_DICTIONARY 8
#define CODEC_UNCOMPRESSED 0
#define CODEC_SNAPPY 1
#define PAGE_DATA_PAGE 0
#define PAGE_INDEX_PAGE 1
#define PAGE_DICTIONARY_PAGE 2
#define PAGE_DATA_PAGE_V2 3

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
    ColumnChunk columns[PARQUET_MAX_METADATA_COLUMNS];
    int column_count;
    int64_t num_rows;
} RowGroup;

typedef struct {
    int version;
    SchemaElement schema[PARQUET_MAX_SCHEMA];
    int schema_count;
    int64_t num_rows;
    RowGroup row_groups[PARQUET_MAX_METADATA_ROW_GROUPS];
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
    int has_dictionary;
    int dict_num_values;
    int dict_encoding;
    int has_data_v2;
    int v2_num_values;
    int v2_encoding;
    int v2_def_length;
    int v2_rep_length;
    int v2_is_compressed;
} PageHeader;

static void parquet_free_buffers(ParquetTable *table) {
    if (table == 0) {
        return;
    }
    int i = 0;
    while (i < table->owned_count) {
        free(table->owned_buffers[i]);
        i += 1;
    }
    free(table->owned_buffers);
    table->owned_buffers = 0;
    table->owned_count = 0;
    table->owned_capacity = 0;
}

void parquet_free(ParquetTable *table) {
    if (table == 0) {
        return;
    }
    parquet_free_buffers(table);
    free(table->columns);
    free(table->cells);
    memset(table, 0, sizeof(*table));
}

static int keep_buffer(ParquetTable *table, void *buffer) {
    if (table->owned_count == table->owned_capacity) {
        int next = table->owned_capacity == 0 ? 8 : table->owned_capacity * 2;
        void **grown = (void **)realloc(table->owned_buffers,
                                        (size_t)next * sizeof(void *));
        if (grown == 0) {
            return 0;
        }
        table->owned_buffers = grown;
        table->owned_capacity = next;
    }
    table->owned_buffers[table->owned_count] = buffer;
    table->owned_count += 1;
    return 1;
}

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
            if (elem_kind != CT_STRUCT || n > PARQUET_MAX_METADATA_COLUMNS) {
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
            if (elem_kind != CT_STRUCT || n > PARQUET_MAX_METADATA_ROW_GROUPS) {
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
    h->dict_encoding = -1;
    h->v2_encoding = -1;
    h->v2_is_compressed = 1;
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
        } else if (id == 7) {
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
                    if (inner_kind != CT_I32 || !read_i32(r, &h->dict_num_values)) {
                        return 0;
                    }
                } else if (inner_id == 2) {
                    if (inner_kind != CT_I32 || !read_i32(r, &h->dict_encoding)) {
                        return 0;
                    }
                } else {
                    if (!skip_field(r, inner_kind, 0)) {
                        return 0;
                    }
                }
            }
            h->has_dictionary = 1;
        } else if (id == 8) {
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
                    if (inner_kind != CT_I32 || !read_i32(r, &h->v2_num_values)) {
                        return 0;
                    }
                } else if (inner_id == 2) {
                    int ignored = 0;
                    if (inner_kind != CT_I32 || !read_i32(r, &ignored)) {
                        return 0;
                    }
                } else if (inner_id == 3) {
                    int ignored = 0;
                    if (inner_kind != CT_I32 || !read_i32(r, &ignored)) {
                        return 0;
                    }
                } else if (inner_id == 4) {
                    if (inner_kind != CT_I32 || !read_i32(r, &h->v2_encoding)) {
                        return 0;
                    }
                } else if (inner_id == 5) {
                    if (inner_kind != CT_I32 || !read_i32(r, &h->v2_def_length)) {
                        return 0;
                    }
                } else if (inner_id == 6) {
                    if (inner_kind != CT_I32 || !read_i32(r, &h->v2_rep_length)) {
                        return 0;
                    }
                } else if (inner_id == 7) {
                    if (inner_kind != CT_BOOLEAN_TRUE &&
                        inner_kind != CT_BOOLEAN_FALSE) {
                        return 0;
                    }
                    h->v2_is_compressed = inner_kind == CT_BOOLEAN_TRUE;
                } else {
                    if (!skip_field(r, inner_kind, 0)) {
                        return 0;
                    }
                }
            }
            h->has_data_v2 = 1;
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
                               int physical_type, int type_length, int count,
                               ParquetValue *out, uint64_t *consumed) {
    if (count < 0 || (uint64_t)count > PARQUET_MAX_VALUES) {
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
    if (physical_type == TYPE_FIXED_LEN_BYTE_ARRAY) {
        if (type_length <= 0) {
            return 0;
        }
        uint64_t need = (uint64_t)count * (uint64_t)type_length;
        if (available < need) {
            return 0;
        }
        int i = 0;
        while (i < count) {
            memset(&out[i], 0, sizeof(out[i]));
            out[i].tag = PARQUET_TAG_BYTES;
            out[i].bytes = data + (uint64_t)i * (uint64_t)type_length;
            out[i].bytes_len = (uint32_t)type_length;
            i += 1;
        }
        *consumed = need;
        return 1;
    }
    return 0;
}

static int snappy_read_varint(const uint8_t *input, uint64_t length,
                              uint64_t *position, uint64_t *out) {
    uint64_t value = 0;
    int shift = 0;
    while (1) {
        if (*position >= length || shift >= 32) {
            return 0;
        }
        uint8_t b = input[*position];
        *position += 1;
        value |= ((uint64_t)(b & 0x7f)) << shift;
        if (b < 128) {
            *out = value;
            return 1;
        }
        shift += 7;
    }
}

static int snappy_decompress(const uint8_t *input, uint64_t length,
                             uint8_t **out_buffer, uint64_t *out_length) {
    uint64_t pos = 0;
    uint64_t expected = 0;
    if (!snappy_read_varint(input, length, &pos, &expected)) {
        return 0;
    }
    if (expected > PARQUET_MAX_DECOMPRESSED) {
        return 0;
    }
    uint8_t *out = (uint8_t *)malloc(expected == 0 ? 1 : (size_t)expected);
    if (out == 0) {
        return 0;
    }
    uint64_t produced = 0;
    while (pos < length) {
        uint8_t tag = input[pos];
        pos += 1;
        int tag_type = tag & 3;
        if (tag_type == 0) {
            uint64_t code = (uint64_t)(tag >> 2);
            uint64_t run = 0;
            if (code < 60) {
                run = code + 1;
            } else {
                uint64_t extra = code - 59;
                if (extra > 4 || extra > length - pos) {
                    free(out);
                    return 0;
                }
                uint64_t raw = 0;
                uint64_t i = 0;
                while (i < extra) {
                    raw |= ((uint64_t)input[pos + i]) << (8 * i);
                    i += 1;
                }
                pos += extra;
                run = raw + 1;
            }
            if (run > length - pos || run > expected - produced) {
                free(out);
                return 0;
            }
            memcpy(out + produced, input + pos, (size_t)run);
            produced += run;
            pos += run;
        } else {
            uint64_t run = 0;
            uint64_t offset = 0;
            if (tag_type == 1) {
                if (length - pos < 1) {
                    free(out);
                    return 0;
                }
                run = 4 + (((uint64_t)tag >> 2) & 7);
                offset = (((uint64_t)tag & 0xe0) << 3) | (uint64_t)input[pos];
                pos += 1;
            } else if (tag_type == 2) {
                if (length - pos < 2) {
                    free(out);
                    return 0;
                }
                run = 1 + ((uint64_t)tag >> 2);
                offset = (uint64_t)input[pos] | ((uint64_t)input[pos + 1] << 8);
                pos += 2;
            } else {
                if (length - pos < 4) {
                    free(out);
                    return 0;
                }
                run = 1 + ((uint64_t)tag >> 2);
                offset = (uint64_t)input[pos] |
                         ((uint64_t)input[pos + 1] << 8) |
                         ((uint64_t)input[pos + 2] << 16) |
                         ((uint64_t)input[pos + 3] << 24);
                pos += 4;
            }
            if (offset == 0 || offset > produced || run > expected - produced) {
                free(out);
                return 0;
            }
            uint64_t i = 0;
            while (i < run) {
                out[produced] = out[produced - offset];
                produced += 1;
                i += 1;
            }
        }
    }
    if (produced != expected) {
        free(out);
        return 0;
    }
    *out_buffer = out;
    *out_length = produced;
    return 1;
}

static int get_page_payload(const uint8_t *raw, uint64_t raw_length,
                            int codec, int uncompressed_size,
                            const uint8_t **out, ParquetTable *table) {
    if (uncompressed_size < 0 ||
        (uint64_t)uncompressed_size > PARQUET_MAX_DECOMPRESSED) {
        return 0;
    }
    uint64_t expected = (uint64_t)uncompressed_size;
    if (codec == CODEC_UNCOMPRESSED) {
        if (raw_length != expected) {
            return 0;
        }
        *out = raw;
        return 1;
    }
    if (codec == CODEC_SNAPPY) {
        uint8_t *buffer = 0;
        uint64_t length = 0;
        if (!snappy_decompress(raw, raw_length, &buffer, &length)) {
            return 0;
        }
        if (length != expected) {
            free(buffer);
            return 0;
        }
        if (!keep_buffer(table, buffer)) {
            free(buffer);
            return 0;
        }
        *out = buffer;
        return 1;
    }
    return 0;
}

static int decode_hybrid(const uint8_t *data, uint64_t length,
                         int bit_width, int count, uint32_t *out) {
    if (count < 0 || bit_width < 0 || bit_width > 32 ||
        (uint64_t)count > PARQUET_MAX_VALUES) {
        return 0;
    }
    if (count == 0) {
        return 1;
    }
    uint32_t mask = bit_width == 32 ? 0xffffffffu :
                    bit_width == 0 ? 0u : ((1u << bit_width) - 1u);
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
            if (run == 0) {
                return 0;
            }
            int byte_width = (bit_width + 7) / 8;
            if ((uint64_t)byte_width > r.length - r.pos) {
                return 0;
            }
            uint32_t raw = 0;
            int i = 0;
            while (i < byte_width) {
                raw |= ((uint32_t)r.data[r.pos + i]) << (8 * i);
                i += 1;
            }
            r.pos += (uint64_t)byte_width;
            uint32_t value = raw & mask;
            uint64_t emitted = 0;
            while (emitted < run && produced < count) {
                out[produced] = value;
                produced += 1;
                emitted += 1;
            }
        } else {
            uint64_t groups = header >> 1;
            if (groups == 0) {
                return 0;
            }
            uint64_t total_values = groups * 8;
            uint64_t total_bytes = groups * (uint64_t)bit_width;
            if (total_bytes > r.length - r.pos) {
                return 0;
            }
            const uint8_t *packed = r.data + r.pos;
            uint64_t take = total_values < (uint64_t)(count - produced)
                                ? total_values
                                : (uint64_t)(count - produced);
            uint64_t i = 0;
            while (i < take) {
                uint32_t value = 0;
                int bit = 0;
                while (bit < bit_width) {
                    uint64_t absolute = i * (uint64_t)bit_width + (uint64_t)bit;
                    uint64_t byte_index = absolute / 8;
                    int bit_index = (int)(absolute % 8);
                    uint32_t bit_value = (uint32_t)((packed[byte_index] >> bit_index) & 1u);
                    value |= bit_value << bit;
                    bit += 1;
                }
                out[produced] = value;
                produced += 1;
                i += 1;
            }
            r.pos += total_bytes;
        }
    }
    return 1;
}

static int decode_values_stream(const uint8_t *data, uint64_t length,
                                int physical_type, int type_length, int encoding,
                                int count, const ParquetValue *dictionary,
                                int dictionary_count, ParquetValue *out) {
    if (count == 0) {
        return 1;
    }
    if (encoding == ENCODING_PLAIN) {
        uint64_t used = 0;
        if (!decode_plain_values(data, length, physical_type, type_length,
                                 count, out, &used)) {
            return 0;
        }
        return used == length;
    }
    if (encoding == ENCODING_PLAIN_DICTIONARY ||
        encoding == ENCODING_RLE_DICTIONARY) {
        if (dictionary == 0 || dictionary_count <= 0 || length == 0) {
            return 0;
        }
        int width = (int)data[0];
        if (width > 32) {
            return 0;
        }
        uint32_t *indices = (uint32_t *)malloc((size_t)count * sizeof(uint32_t));
        if (indices == 0) {
            return 0;
        }
        if (!decode_hybrid(data + 1, length - 1, width, count, indices)) {
            free(indices);
            return 0;
        }
        int i = 0;
        while (i < count) {
            if (indices[i] >= (uint32_t)dictionary_count) {
                free(indices);
                return 0;
            }
            out[i] = dictionary[indices[i]];
            i += 1;
        }
        free(indices);
        return 1;
    }
    if (encoding == ENCODING_RLE) {
        if (physical_type != TYPE_BOOLEAN || length < 4) {
            return 0;
        }
        uint32_t n = read_u32_le(data);
        if ((uint64_t)n > length - 4) {
            return 0;
        }
        uint32_t *bits = (uint32_t *)malloc((size_t)count * sizeof(uint32_t));
        if (bits == 0) {
            return 0;
        }
        if (!decode_hybrid(data + 4, (uint64_t)n, 1, count, bits)) {
            free(bits);
            return 0;
        }
        int i = 0;
        while (i < count) {
            memset(&out[i], 0, sizeof(out[i]));
            out[i].tag = PARQUET_TAG_BOOL;
            out[i].bool_value = bits[i] != 0;
            i += 1;
        }
        free(bits);
        return 1;
    }
    return 0;
}

static int decode_page_v1(const uint8_t *payload, uint64_t payload_len,
                          int physical_type, int type_length, int repetition,
                          int encoding, int count,
                          const ParquetValue *dictionary, int dictionary_count,
                          ParquetValue *cells) {
    if (repetition == REP_REQUIRED) {
        return decode_values_stream(payload, payload_len, physical_type,
                                    type_length, encoding, count, dictionary,
                                    dictionary_count, cells);
    }
    if (repetition != REP_OPTIONAL || payload_len < 4) {
        return 0;
    }
    uint32_t level_len = read_u32_le(payload);
    if ((uint64_t)level_len > payload_len - 4) {
        return 0;
    }
    uint32_t *levels = (uint32_t *)malloc((size_t)count * sizeof(uint32_t));
    if (levels == 0) {
        return 0;
    }
    if (!decode_hybrid(payload + 4, (uint64_t)level_len, 1, count, levels)) {
        free(levels);
        return 0;
    }
    int defined = 0;
    int i = 0;
    while (i < count) {
        if (levels[i] != 0) {
            defined += 1;
        }
        i += 1;
    }
    ParquetValue *values = (ParquetValue *)malloc((size_t)(defined == 0 ? 1 : defined) *
                                                 sizeof(ParquetValue));
    if (values == 0) {
        free(levels);
        return 0;
    }
    const uint8_t *value_data = payload + 4 + (uint64_t)level_len;
    uint64_t value_len = payload_len - 4 - (uint64_t)level_len;
    if (!decode_values_stream(value_data, value_len, physical_type, type_length,
                              encoding, defined, dictionary, dictionary_count, values)) {
        free(values);
        free(levels);
        return 0;
    }
    int vi = 0;
    i = 0;
    while (i < count) {
        if (levels[i] != 0) {
            cells[i] = values[vi];
            vi += 1;
        } else {
            memset(&cells[i], 0, sizeof(cells[i]));
            cells[i].tag = PARQUET_TAG_NULL;
        }
        i += 1;
    }
    free(values);
    free(levels);
    return 1;
}

static int decode_page_v2(const uint8_t *level_bytes, uint64_t level_len,
                          const uint8_t *value_bytes, uint64_t value_len,
                          int physical_type, int type_length, int repetition,
                          int encoding, int count,
                          const ParquetValue *dictionary, int dictionary_count,
                          ParquetValue *cells) {
    if (repetition == REP_REQUIRED) {
        return decode_values_stream(value_bytes, value_len, physical_type,
                                    type_length, encoding, count, dictionary,
                                    dictionary_count, cells);
    }
    if (repetition != REP_OPTIONAL) {
        return 0;
    }
    uint32_t *levels = (uint32_t *)malloc((size_t)count * sizeof(uint32_t));
    if (levels == 0) {
        return 0;
    }
    if (!decode_hybrid(level_bytes, level_len, 1, count, levels)) {
        free(levels);
        return 0;
    }
    int defined = 0;
    int i = 0;
    while (i < count) {
        if (levels[i] != 0) {
            defined += 1;
        }
        i += 1;
    }
    ParquetValue *values = (ParquetValue *)malloc((size_t)(defined == 0 ? 1 : defined) *
                                                 sizeof(ParquetValue));
    if (values == 0) {
        free(levels);
        return 0;
    }
    if (!decode_values_stream(value_bytes, value_len, physical_type, type_length,
                              encoding, defined, dictionary, dictionary_count, values)) {
        free(values);
        free(levels);
        return 0;
    }
    int vi = 0;
    i = 0;
    while (i < count) {
        if (levels[i] != 0) {
            cells[i] = values[vi];
            vi += 1;
        } else {
            memset(&cells[i], 0, sizeof(cells[i]));
            cells[i].tag = PARQUET_TAG_NULL;
        }
        i += 1;
    }
    free(values);
    free(levels);
    return 1;
}

static int decode_column_chunk(const uint8_t *data, uint64_t data_limit,
                               const SchemaElement *schema, const ColumnChunk *chunk,
                               int row_count, ParquetValue *cells,
                               ParquetTable *table) {
    if (!chunk->has_meta) {
        return 0;
    }
    const ColumnMetaData *m = &chunk->meta;
    if (row_count < 0 || (uint64_t)row_count > PARQUET_MAX_VALUES ||
        m->num_values != row_count) {
        return 0;
    }
    if (m->type != schema->type || strcmp(m->path, schema->name) != 0 ||
        m->path_count != 1 ||
        (m->codec != CODEC_UNCOMPRESSED && m->codec != CODEC_SNAPPY)) {
        return 0;
    }
    if (m->data_page_offset < 4) {
        return 0;
    }
    uint64_t data_page_offset = (uint64_t)m->data_page_offset;
    if (data_page_offset >= data_limit) {
        return 0;
    }
    uint64_t start = data_page_offset;
    if (m->has_dictionary_offset) {
        if (m->dictionary_page_offset < 4 ||
            (uint64_t)m->dictionary_page_offset >= data_page_offset) {
            return 0;
        }
        start = (uint64_t)m->dictionary_page_offset;
    }
    if (row_count == 0) {
        return 1;
    }
    int type_length = schema->has_type_length ? schema->type_length : 0;
    ParquetValue *dictionary = 0;
    int dictionary_count = 0;
    int seen = 0;
    uint64_t pos = start;
    int result = 0;
    while (seen < row_count) {
        if (pos >= data_limit) {
            goto done;
        }
        Reader r;
        r.data = data;
        r.length = data_limit;
        r.pos = pos;
        PageHeader h;
        if (!parse_page_header(&r, &h)) {
            goto done;
        }
        uint64_t payload_start = r.pos;
        if (h.compressed_size < 0 || h.uncompressed_size < 0 ||
            (uint64_t)h.compressed_size > data_limit - payload_start) {
            goto done;
        }
        const uint8_t *raw = data + payload_start;
        uint64_t raw_len = (uint64_t)h.compressed_size;
        pos = payload_start + raw_len;
        if (h.type == PAGE_DICTIONARY_PAGE) {
            if (!h.has_dictionary || h.dict_num_values < 0 ||
                (uint64_t)h.dict_num_values > PARQUET_MAX_VALUES ||
                (h.dict_encoding != ENCODING_PLAIN &&
                 h.dict_encoding != ENCODING_PLAIN_DICTIONARY)) {
                goto done;
            }
            const uint8_t *payload = 0;
            if (!get_page_payload(raw, raw_len, m->codec, h.uncompressed_size,
                                  &payload, table)) {
                goto done;
            }
            int dc = h.dict_num_values;
            ParquetValue *new_dict = (ParquetValue *)malloc(
                (size_t)(dc == 0 ? 1 : dc) * sizeof(ParquetValue));
            if (new_dict == 0) {
                goto done;
            }
            uint64_t used = 0;
            if (!decode_plain_values(payload, (uint64_t)h.uncompressed_size,
                                     schema->type, type_length, dc, new_dict, &used) ||
                used != (uint64_t)h.uncompressed_size) {
                free(new_dict);
                goto done;
            }
            free(dictionary);
            dictionary = new_dict;
            dictionary_count = dc;
        } else if (h.type == PAGE_DATA_PAGE) {
            if (!h.has_data || h.num_values <= 0 ||
                h.def_encoding != ENCODING_RLE || h.rep_encoding != ENCODING_RLE ||
                seen + h.num_values > row_count) {
                goto done;
            }
            const uint8_t *payload = 0;
            if (!get_page_payload(raw, raw_len, m->codec, h.uncompressed_size,
                                  &payload, table)) {
                goto done;
            }
            if (!decode_page_v1(payload, (uint64_t)h.uncompressed_size,
                                schema->type, type_length, schema->repetition,
                                h.encoding, h.num_values, dictionary,
                                dictionary_count, cells + seen)) {
                goto done;
            }
            seen += h.num_values;
        } else if (h.type == PAGE_DATA_PAGE_V2) {
            if (!h.has_data_v2 || h.v2_num_values <= 0 ||
                h.v2_def_length < 0 || h.v2_rep_length < 0 ||
                h.v2_rep_length != 0 || h.v2_def_length > h.uncompressed_size ||
                (uint64_t)h.v2_def_length > raw_len ||
                (schema->repetition == REP_REQUIRED && h.v2_def_length != 0) ||
                seen + h.v2_num_values > row_count) {
                goto done;
            }
            uint64_t value_expected = (uint64_t)h.uncompressed_size -
                                      (uint64_t)h.v2_def_length;
            const uint8_t *value_payload = 0;
            if (h.v2_is_compressed) {
                if (!get_page_payload(raw + (uint64_t)h.v2_def_length,
                                      raw_len - (uint64_t)h.v2_def_length,
                                      m->codec, (int)value_expected,
                                      &value_payload, table)) {
                    goto done;
                }
            } else {
                if (raw_len - (uint64_t)h.v2_def_length != value_expected) {
                    goto done;
                }
                value_payload = raw + (uint64_t)h.v2_def_length;
            }
            if (!decode_page_v2(raw, (uint64_t)h.v2_def_length,
                                value_payload, value_expected,
                                schema->type, type_length, schema->repetition,
                                h.v2_encoding, h.v2_num_values, dictionary,
                                dictionary_count, cells + seen)) {
                goto done;
            }
            seen += h.v2_num_values;
        } else if (h.type == PAGE_INDEX_PAGE) {
            /* Optional index structure; ignore its payload. */
        } else {
            goto done;
        }
    }
    result = (seen == row_count);
done:
    free(dictionary);
    return result;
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
    if (cols < 0 || cols > PARQUET_MAX_METADATA_COLUMNS) {
        return 0;
    }
    if (m->num_rows < 0) {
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
            e->type != TYPE_DOUBLE && e->type != TYPE_BYTE_ARRAY &&
            e->type != TYPE_FIXED_LEN_BYTE_ARRAY) {
            return 0;
        }
        if (e->type == TYPE_FIXED_LEN_BYTE_ARRAY &&
            (!e->has_type_length || e->type_length <= 0)) {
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
    FileMetaData *meta = (FileMetaData *)calloc(1, sizeof(*meta));
    if (meta == 0) {
        set_error(error, error_capacity, "parquet: out of memory");
        return 1;
    }
    Reader footer;
    footer.data = data + footer_start;
    footer.length = footer_length;
    footer.pos = 0;
    int result = 1;
    if (!parse_file_metadata(&footer, meta)) {
        set_error(error, error_capacity, "parquet: malformed Thrift Compact metadata");
        goto cleanup;
    }
    int column_count = 0;
    if (!validate_metadata(meta, footer_start, &column_count)) {
        set_error(error, error_capacity, "parquet: unsupported or invalid schema or footers");
        goto cleanup;
    }
    if (meta->num_rows > 2147483647) {
        set_error(error, error_capacity, "parquet: relation row count exceeds the supported range");
        goto cleanup;
    }
    out->column_count = column_count;
    out->row_count = (int)meta->num_rows;
    out->columns = (ParquetColumn *)calloc(
        (size_t)(column_count == 0 ? 1 : column_count), sizeof(ParquetColumn));
    if (out->columns == 0) {
        set_error(error, error_capacity, "parquet: out of memory");
        goto cleanup;
    }
    uint64_t cell_count = (uint64_t)meta->num_rows * (uint64_t)column_count;
    if (cell_count > (uint64_t)((size_t)-1) / sizeof(ParquetValue)) {
        set_error(error, error_capacity, "parquet: relation allocation overflow");
        goto cleanup;
    }
    if (cell_count > 0) {
        out->cells = (ParquetValue *)calloc((size_t)cell_count, sizeof(ParquetValue));
        if (out->cells == 0) {
            set_error(error, error_capacity, "parquet: out of memory");
            goto cleanup;
        }
    }
    int c = 0;
    while (c < column_count) {
        const SchemaElement *e = &meta->schema[c + 1];
        ParquetColumn *col = &out->columns[c];
        memset(col, 0, sizeof(*col));
        memcpy(col->name, e->name, sizeof(col->name));
        col->physical_type = e->type;
        col->repetition_type = e->repetition;
        col->converted_type = e->has_converted ? e->converted : -1;
        c += 1;
    }
    uint64_t row_base = 0;
    int g = 0;
    while (g < meta->row_group_count) {
        const RowGroup *group = &meta->row_groups[g];
        if (group->num_rows < 0 || group->num_rows > PARQUET_MAX_VALUES) {
            set_error(error, error_capacity, "parquet: row group row count out of bounds");
            goto cleanup;
        }
        if (group->column_count != column_count) {
            set_error(error, error_capacity, "parquet: row group column count differs from schema");
            goto cleanup;
        }
        if (row_base + (uint64_t)group->num_rows > (uint64_t)meta->num_rows) {
            set_error(error, error_capacity, "parquet: row group rows exceed footer num_rows");
            goto cleanup;
        }
        c = 0;
        while (c < column_count) {
            ParquetValue *column_cells = (ParquetValue *)calloc(
                (size_t)(group->num_rows == 0 ? 1 : group->num_rows),
                sizeof(ParquetValue));
            if (column_cells == 0) {
                set_error(error, error_capacity, "parquet: out of memory");
                goto cleanup;
            }
            if (!decode_column_chunk(data, footer_start, &meta->schema[c + 1],
                                     &group->columns[c], (int)group->num_rows,
                                     column_cells, out)) {
                free(column_cells);
                set_error(error, error_capacity, "parquet: malformed or unsupported column chunk or page");
                goto cleanup;
            }
            int r = 0;
            while (r < (int)group->num_rows) {
                out->cells[(row_base + (uint64_t)r) * (uint64_t)column_count +
                           (uint64_t)c] = column_cells[r];
                r += 1;
            }
            free(column_cells);
            c += 1;
        }
        row_base += (uint64_t)group->num_rows;
        g += 1;
    }
    if (row_base != (uint64_t)meta->num_rows) {
        set_error(error, error_capacity, "parquet: decoded row count differs from footer num_rows");
        goto cleanup;
    }
    result = 0;
cleanup:
    free(meta);
    if (result != 0) {
        parquet_free(out);
        memset(out, 0, sizeof(*out));
    }
    return result;
}
