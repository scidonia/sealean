typedef unsigned int uint32_t;

uint32_t run(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t q[2] = {2, 4};
  uint32_t *p = &q[1];
  return p[0];
}
