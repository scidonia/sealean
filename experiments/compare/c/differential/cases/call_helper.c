typedef unsigned int uint32_t;

uint32_t bump(uint32_t x) {
  return x + 1;
}

uint32_t run(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t r = 0;
  r = bump(n);
  return r;
}
