typedef unsigned int uint32_t;

uint32_t run(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t x = a[0];
  return (n < 10 && x != 0) + (n > 10 || x == 0);
}
