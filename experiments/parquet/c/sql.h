#ifndef SEALEAN_PARQUET_SQL_H
#define SEALEAN_PARQUET_SQL_H

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

typedef struct SqlDatabase SqlDatabase;

/* Create and release a catalog of named Parquet tables. */
SqlDatabase *sql_database_new(void);
void sql_database_free(SqlDatabase *db);

/* Register a Parquet file under a SQL table name. Returns 0 on success. */
int sql_database_add_parquet(SqlDatabase *db, const char *name,
                             const char *path, char *error, size_t error_cap);

/*
 * Parse and execute one SQL SELECT statement. `format` is "csv" or "jsonl"
 * (json is accepted as an alias for jsonl). Results are written to `out`.
 * Returns 0 on success and non-zero on a parse, binding, or execution error.
 */
int sql_execute(SqlDatabase *db, const char *sql, const char *format,
                FILE *out, char *error, size_t error_cap);

#endif
