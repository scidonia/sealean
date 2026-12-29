typedef unsigned int uint32_t;

uint32_t w0(uint32_t *word, uint32_t *sentinel, uint32_t n) {
  uint32_t x = word[0];
  uint32_t y = x + n;
  word[0] = y;
  return y;
}
