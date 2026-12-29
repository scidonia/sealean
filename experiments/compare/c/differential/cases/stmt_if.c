typedef unsigned int uint32_t;

uint32_t run(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t x = 4;
  if (n > 1) {
    uint32_t y = 2;
    x = x + y;
  } else {
    x = x + 10;
  }
  return x;
}
