typedef unsigned int uint32_t;
typedef unsigned char uint8_t;
typedef unsigned long uint64_t;

uint32_t run(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t x = a[0];
  uint8_t b8 = (uint8_t)(n + x);
  uint64_t w = (uint64_t)b8;
  void *v = (void *)a;
  uint32_t *p = (uint32_t *)v;
  return (uint32_t)w + (p[0] - x);
}
