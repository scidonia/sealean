typedef unsigned int uint32_t;

uint32_t run(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t q[4];
  uint32_t s = (uint32_t)sizeof(q);
  uint32_t u = (uint32_t)sizeof(uint32_t);
  uint32_t v = (uint32_t)_Alignof(uint32_t);
  return s + u + v - 8;
}
