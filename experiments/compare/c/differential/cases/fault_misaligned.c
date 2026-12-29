typedef unsigned int uint32_t;
typedef unsigned char uint8_t;

uint32_t run(uint32_t *a, uint32_t *b, uint32_t n) {
  uint8_t *q = (uint8_t *)a;
  uint32_t *p = (uint32_t *)&q[1];
  return p[0];
}
