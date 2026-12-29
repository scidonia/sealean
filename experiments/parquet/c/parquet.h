#ifndef SEALEAN_PARQUET_H
#define SEALEAN_PARQUET_H

#include <stdint.h>

#define PARQUET_MAX_NAME 128
#define PARQUET_MAX_PATH 4

#define PARQUET_TAG_NULL 0
#define PARQUET_TAG_BOOL 1
#define PARQUET_TAG_INT32 2
#define PARQUET_TAG_INT64 3
#define PARQUET_TAG_FLOAT 4
#define PARQUET_TAG_DOUBLE 5
#define PARQUET_TAG_BYTES 6

typedef struct {
    int tag;
    int bool_value;
    int64_t int_value;
    uint64_t bits;
    const uint8_t *bytes;
    uint32_t bytes_len;
} ParquetValue;

typedef struct {
    char name[PARQUET_MAX_NAME];
    int physical_type;
    int repetition_type;
    int converted_type;
} ParquetColumn;

typedef struct {
    int column_count;
    int row_count;
    ParquetColumn *columns;
    ParquetValue *cells;
    void **owned_buffers;
    int owned_count;
    int owned_capacity;
} ParquetTable;

/* Release the table's columns, cells, and any decompressed page buffers. */
void parquet_free(ParquetTable *table);

/*
 * Decode a flat Parquet file in the supported subset: BOOLEAN, INT32, INT64,
 * FLOAT, DOUBLE, BYTE_ARRAY and FIXED_LEN_BYTE_ARRAY columns; REQUIRED or
 * OPTIONAL; UNCOMPRESSED or SNAPPY; DATA_PAGE v1/v2; PLAIN, dictionary and
 * RLE boolean encodings; RLE/bit-packed definition levels. Returns 0 on
 * success and a non-zero value on refusal, writing a message into error when
 * error_capacity is non-zero. Release the result with parquet_free.
 */
int parquet_read(const uint8_t *data, uint64_t length, ParquetTable *out,
                 char *error, uint64_t error_capacity);

#endif
