#ifndef SEALEAN_PARQUET_H
#define SEALEAN_PARQUET_H

#include <stdint.h>

#define PARQUET_MAX_COLUMNS 8
#define PARQUET_MAX_ROWS 64
#define PARQUET_MAX_ROW_GROUPS 16
#define PARQUET_MAX_NAME 32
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
    ParquetColumn columns[PARQUET_MAX_COLUMNS];
    ParquetValue cells[PARQUET_MAX_ROWS][PARQUET_MAX_COLUMNS];
} ParquetTable;

/*
 * Decode a flat, uncompressed Parquet file in the bounded PLAIN subset:
 * BOOLEAN, INT32, INT64, FLOAT, DOUBLE and BYTE_ARRAY columns; REQUIRED or
 * OPTIONAL; DATA_PAGE v1; PLAIN values; RLE/bit-packed definition levels.
 * Returns 0 on success and a non-zero value on refusal, writing a message
 * into error when error_capacity is non-zero.
 */
int parquet_read(const uint8_t *data, uint64_t length, ParquetTable *out,
                 char *error, uint64_t error_capacity);

#endif
