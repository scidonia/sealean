# 1 "c/pack_nonzero.c"

typedef unsigned char uint8_t;
typedef unsigned long uint64_t;

uint64_t pack_nonzero(uint8_t *src, uint64_t n, uint8_t *dst, uint64_t cap) {
    uint64_t i = 0;
    uint64_t k = 0;
    while (i < n) {
        uint8_t b = src[i];
        if (b != 0) {
            dst[k] = b;
            k = k + 1;
        }
        i = i + 1;
    }
    return k;
}
