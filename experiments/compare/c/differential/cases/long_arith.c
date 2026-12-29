typedef unsigned int uint32_t;

uint32_t run(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t d = n;
  long l = (long)d;
  long m = l * 3;
  return (uint32_t)m;
}
