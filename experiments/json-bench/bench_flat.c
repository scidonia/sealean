#define _POSIX_C_SOURCE 200809L
#include "tape_flat.h"
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
static uint64_t fnv_words(const uint64_t *w, uint64_t n) {
    uint64_t h = 1469598103934665603ULL;
    for (uint64_t i = 0; i < n; i++) { h ^= w[i]; h *= 1099511628211ULL; }
    return h;
}
static double now_ns(void) {
    struct timespec t; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}
int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s file [reps]\n", argv[0]); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f) { perror(argv[1]); return 2; }
    fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
    uint8_t *data = malloc((size_t)n ? (size_t)n : 1);
    if (fread(data, 1, (size_t)n, f) != (size_t)n) { perror("read"); return 2; }
    fclose(f);
    int reps = argc > 2 ? atoi(argv[2]) : 31;
    uint64_t *rec = malloc((size_t)n * 8 + 8);
    tape_outcome out;
    uint64_t st = leanllvm_json_tape_flat(data, (uint64_t)n, 1u<<20, 128, 1u<<20,
                                          rec, (uint64_t)n, &out);
    uint64_t acc = 0;
    double t0 = now_ns();
    for (int r = 0; r < reps; r++) {
        st = leanllvm_json_tape_flat(data, (uint64_t)n, 1u<<20, 128, 1u<<20,
                                     rec, (uint64_t)n, &out);
        if (st != TAPE_STATUS_OK) break;
        acc ^= fnv_words(rec, out.count);
    }
    double t1 = now_ns();
    printf("flat status=%llu count=%llu digest=%016llx ns/call=%.1f\n",
           (unsigned long long)st, (unsigned long long)out.count,
           (unsigned long long)acc, (t1 - t0) / reps);
    free(rec); free(data);
    return st == TAPE_STATUS_OK ? 0 : 1;
}
