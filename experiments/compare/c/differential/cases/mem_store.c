typedef unsigned int uint32_t;

uint32_t run(uint32_t *a, uint32_t *b, uint32_t n) {
  a[0] = a[0] + n;
  return a[0];
}
