typedef unsigned int uint32_t;

uint32_t run(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t x = a[0];
  uint32_t y = b[0];
  return n > 1 ? x : y;
}
