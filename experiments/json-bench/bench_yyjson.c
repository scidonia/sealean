#define _POSIX_C_SOURCE 200809L
#include "yyjson.h"
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
static inline void mix(uint64_t *h, const void *p, size_t n) {
    const unsigned char *b = p;
    for (size_t i = 0; i < n; i++) { *h ^= b[i]; *h *= 1099511628211ULL; }
}
static void walk(yyjson_val *v, uint64_t *h) {
    if (!v) return;
    switch (yyjson_get_type(v)) {
    case YYJSON_TYPE_ARR: {
        yyjson_arr_iter it; yyjson_arr_iter_init(v, &it);
        yyjson_val *x; while ((x = yyjson_arr_iter_next(&it))) walk(x, h);
        break;
    }
    case YYJSON_TYPE_OBJ: {
        yyjson_obj_iter it; yyjson_obj_iter_init(v, &it);
        yyjson_val *k; while ((k = yyjson_obj_iter_next(&it))) {
            mix(h, yyjson_get_str(k), yyjson_get_len(k));
            walk(yyjson_obj_iter_get_val(k), h);
        }
        break;
    }
    case YYJSON_TYPE_STR:
        mix(h, yyjson_get_str(v), yyjson_get_len(v));
        break;
    case YYJSON_TYPE_NUM:
        if (yyjson_is_uint(v)) { uint64_t x = yyjson_get_uint(v); mix(h, &x, sizeof x); }
        else if (yyjson_is_sint(v)) { int64_t x = yyjson_get_sint(v); mix(h, &x, sizeof x); }
        else { double x = yyjson_get_real(v); mix(h, &x, sizeof x); }
        break;
    case YYJSON_TYPE_BOOL: { bool x = yyjson_get_bool(v); mix(h, &x, sizeof x); break; }
    default: { unsigned char z = 0; mix(h, &z, 1); break; }
    }
}
static double now_ns(void) { struct timespec t; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec; }
int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s file [reps]\n", argv[0]); return 2; }
    FILE *f = fopen(argv[1], "rb"); if (!f) { perror(argv[1]); return 2; }
    fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
    char *buf = malloc((size_t)n + 1);
    if (fread(buf, 1, (size_t)n, f) != (size_t)n) { perror("read"); return 2; }
    fclose(f); buf[n] = 0;
    int reps = argc > 2 ? atoi(argv[2]) : 21;
    uint64_t acc = 0;
    { yyjson_doc *d = yyjson_read_opts(buf, (size_t)n, 0, NULL, NULL);
      if (!d) { fprintf(stderr, "yyjson refused\n"); return 1; }
      uint64_t h = 1469598103934665603ULL; walk(yyjson_doc_get_root(d), &h); acc ^= h;
      yyjson_doc_free(d); }
    double t0 = now_ns();
    for (int r = 0; r < reps; r++) {
        uint64_t h = 1469598103934665603ULL;
        yyjson_doc *d = yyjson_read_opts(buf, (size_t)n, 0, NULL, NULL);
        if (!d) { fprintf(stderr, "yyjson refused\n"); return 1; }
        walk(yyjson_doc_get_root(d), &h);
        acc ^= h;
        yyjson_doc_free(d);
    }
    double t1 = now_ns();
    printf("yyjson digest=%016llx ns/call=%.1f\n", (unsigned long long)acc, (t1 - t0) / reps);
    free(buf);
    return 0;
}
