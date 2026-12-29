typedef unsigned int uint32_t;

uint32_t run(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t x = 0;
  uint32_t i = 0;
  while (i < n) {
    x = x + a[0];
    i = i + 1;
  }
  return x;
}
