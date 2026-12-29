#include "parquet.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *physical_name(int t) {
    if (t == 0) return "BOOLEAN";
    if (t == 1) return "INT32";
    if (t == 2) return "INT64";
    if (t == 4) return "FLOAT";
    if (t == 5) return "DOUBLE";
    if (t == 6) return "BYTE_ARRAY";
    return "UNKNOWN";
}

static const char *repetition_name(int t) {
    if (t == 0) return "REQUIRED";
    if (t == 1) return "OPTIONAL";
    if (t == 2) return "REPEATED";
    return "UNKNOWN";
}

static void print_column_type(int converted) {
    if (converted < 0) {
        printf("NONE");
    } else if (converted == 0) {
        printf("UTF8");
    } else {
        printf("OTHER%d", converted);
    }
}

static void print_value(const ParquetValue *v) {
    if (v->tag == PARQUET_TAG_NULL) {
        printf("NULL");
    } else if (v->tag == PARQUET_TAG_BOOL) {
        printf("BOOL:%d", v->bool_value ? 1 : 0);
    } else if (v->tag == PARQUET_TAG_INT32) {
        printf("INT32:%lld", (long long)v->int_value);
    } else if (v->tag == PARQUET_TAG_INT64) {
        printf("INT64:%lld", (long long)v->int_value);
    } else if (v->tag == PARQUET_TAG_FLOAT) {
        printf("FLOAT:%08llx", (unsigned long long)(v->bits & 0xffffffffULL));
    } else if (v->tag == PARQUET_TAG_DOUBLE) {
        printf("DOUBLE:%016llx", (unsigned long long)v->bits);
    } else if (v->tag == PARQUET_TAG_BYTES) {
        printf("BYTES:");
        uint32_t i = 0;
        while (i < v->bytes_len) {
            printf("%02x", (unsigned int)v->bytes[i]);
            i += 1;
        }
    } else {
        printf("UNKNOWN");
    }
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: %s FILE.parquet\n", argv[0]);
        return 2;
    }
    FILE *f = fopen(argv[1], "rb");
    if (f == 0) {
        fprintf(stderr, "parquet: cannot open %s\n", argv[1]);
        return 2;
    }
    if (fseek(f, 0, SEEK_END) != 0) {
        fclose(f);
        fprintf(stderr, "parquet: cannot seek %s\n", argv[1]);
        return 2;
    }
    long size = ftell(f);
    if (size < 0) {
        fclose(f);
        fprintf(stderr, "parquet: cannot size %s\n", argv[1]);
        return 2;
    }
    if (fseek(f, 0, SEEK_SET) != 0) {
        fclose(f);
        fprintf(stderr, "parquet: cannot rewind %s\n", argv[1]);
        return 2;
    }
    unsigned char *bytes = (unsigned char *)malloc((size_t)size);
    if (bytes == 0 && size != 0) {
        fclose(f);
        fprintf(stderr, "parquet: out of memory\n");
        return 2;
    }
    if (size != 0 && fread(bytes, 1, (size_t)size, f) != (size_t)size) {
        free(bytes);
        fclose(f);
        fprintf(stderr, "parquet: cannot read %s\n", argv[1]);
        return 2;
    }
    fclose(f);

    ParquetTable table;
    char error[256];
    error[0] = 0;
    if (parquet_read(bytes, (uint64_t)size, &table, error, sizeof(error)) != 0) {
        fprintf(stderr, "%s\n", error);
        free(bytes);
        return 1;
    }

    printf("COLS %d\n", table.column_count);
    int c = 0;
    while (c < table.column_count) {
        printf("COL %s %s %s ", table.columns[c].name,
               physical_name(table.columns[c].physical_type),
               repetition_name(table.columns[c].repetition_type));
        print_column_type(table.columns[c].converted_type);
        printf("\n");
        c += 1;
    }
    printf("ROWS %d\n", table.row_count);
    int r = 0;
    while (r < table.row_count) {
        printf("ROW %d", r);
        c = 0;
        while (c < table.column_count) {
            printf(" ");
            print_value(&table.cells[(size_t)r * (size_t)table.column_count + (size_t)c]);
            c += 1;
        }
        printf("\n");
        r += 1;
    }
    parquet_free(&table);
    free(bytes);
    return 0;
}
