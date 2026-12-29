#include "sql.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void usage(FILE *out, const char *program) {
    fprintf(out,
        "%s - SQL queries over flat Parquet files\n\n"
        "USAGE:\n"
        "    %s [OPTIONS] [SQL]\n\n"
        "OPTIONS:\n"
        "    -c, --command <SQL>       Execute SQL\n"
        "    -f, --file <PATH>         Execute SQL read from a file\n"
        "        --table <NAME=PATH>   Register a Parquet file as a named table\n"
        "        --format <FORMAT>     Output format: csv (default) or jsonl/json\n"
        "    -h, --help                Print this help\n\n"
        "SQL is read from standard input when neither SQL, -c, nor -f is given.\n"
        "FROM may name a registered table, a quoted Parquet path, or\n"
        "read_parquet('path').\n",
        program, program);
}

static char *read_all(FILE *f, size_t *out_len) {
    size_t cap = 4096;
    size_t len = 0;
    char *buf = (char *)malloc(cap);
    if (buf == 0) {
        return 0;
    }
    for (;;) {
        if (len + 1024 + 1 > cap) {
            size_t next = cap * 2;
            char *grown = (char *)realloc(buf, next);
            if (grown == 0) {
                free(buf);
                return 0;
            }
            buf = grown;
            cap = next;
        }
        size_t got = fread(buf + len, 1, 1024, f);
        len += got;
        if (got < 1024) {
            if (ferror(f)) {
                free(buf);
                return 0;
            }
            break;
        }
    }
    buf[len] = 0;
    *out_len = len;
    return buf;
}

int main(int argc, char **argv) {
    char *command = 0;
    char *file = 0;
    char *format = 0;
    SqlDatabase *db = sql_database_new();
    if (db == 0) {
        fprintf(stderr, "parquet_sql: out of memory\n");
        return 2;
    }
    int i = 1;
    while (i < argc) {
        const char *arg = argv[i];
        if (strcmp(arg, "-h") == 0 || strcmp(arg, "--help") == 0) {
            usage(stdout, argv[0]);
            sql_database_free(db);
            return 0;
        }
        if (strcmp(arg, "-c") == 0 || strcmp(arg, "--command") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "parquet_sql: option %s requires a value\n", arg);
                sql_database_free(db);
                return 2;
            }
            command = argv[i + 1];
            i += 2;
            continue;
        }
        if (strcmp(arg, "-f") == 0 || strcmp(arg, "--file") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "parquet_sql: option %s requires a value\n", arg);
                sql_database_free(db);
                return 2;
            }
            file = argv[i + 1];
            i += 2;
            continue;
        }
        if (strcmp(arg, "--table") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "parquet_sql: option --table requires a value\n");
                sql_database_free(db);
                return 2;
            }
            const char *value = argv[i + 1];
            const char *eq = strchr(value, '=');
            if (eq == 0 || eq == value || eq[1] == 0) {
                fprintf(stderr, "parquet_sql: --table expects NAME=PATH, found '%s'\n", value);
                sql_database_free(db);
                return 2;
            }
            size_t name_len = (size_t)(eq - value);
            char *name = (char *)malloc(name_len + 1);
            if (name == 0) {
                fprintf(stderr, "parquet_sql: out of memory\n");
                sql_database_free(db);
                return 2;
            }
            memcpy(name, value, name_len);
            name[name_len] = 0;
            char error[512];
            error[0] = 0;
            if (sql_database_add_parquet(db, name, eq + 1, error, sizeof(error)) != 0) {
                fprintf(stderr, "parquet_sql: %s\n", error[0] != 0 ? error : "cannot load table");
                free(name);
                sql_database_free(db);
                return 1;
            }
            free(name);
            i += 2;
            continue;
        }
        if (strcmp(arg, "--format") == 0) {
            if (i + 1 >= argc) {
                fprintf(stderr, "parquet_sql: option --format requires a value\n");
                sql_database_free(db);
                return 2;
            }
            format = argv[i + 1];
            i += 2;
            continue;
        }
        if (arg[0] == '-') {
            fprintf(stderr, "parquet_sql: unknown option '%s'\n", arg);
            sql_database_free(db);
            return 2;
        }
        if (command != 0) {
            fprintf(stderr, "parquet_sql: unexpected extra argument '%s'\n", arg);
            sql_database_free(db);
            return 2;
        }
        command = argv[i];
        i += 1;
    }
    if (format == 0) {
        format = "csv";
    }
    char *owned_sql = 0;
    const char *sql = 0;
    if (command != 0) {
        sql = command;
    } else if (file != 0) {
        FILE *f = fopen(file, "rb");
        if (f == 0) {
            fprintf(stderr, "parquet_sql: cannot open '%s'\n", file);
            sql_database_free(db);
            return 2;
        }
        size_t len = 0;
        owned_sql = read_all(f, &len);
        fclose(f);
        if (owned_sql == 0) {
            fprintf(stderr, "parquet_sql: cannot read '%s'\n", file);
            sql_database_free(db);
            return 2;
        }
        sql = owned_sql;
    } else {
        size_t len = 0;
        owned_sql = read_all(stdin, &len);
        if (owned_sql == 0) {
            fprintf(stderr, "parquet_sql: cannot read standard input\n");
            sql_database_free(db);
            return 2;
        }
        sql = owned_sql;
    }
    char error[512];
    error[0] = 0;
    int status = sql_execute(db, sql, format, stdout, error, sizeof(error));
    if (status != 0) {
        fprintf(stderr, "parquet_sql: %s\n", error[0] != 0 ? error : "query failed");
    }
    free(owned_sql);
    sql_database_free(db);
    return status == 0 ? 0 : 1;
}
