typedef unsigned int uint32_t;

uint32_t run(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t x = a[0];
  uint32_t y = b[0];
  uint32_t addv = x + y;
  uint32_t subv = x - y;
  uint32_t mulv = y * n;
  uint32_t divv = x / y;
  uint32_t modv = x % y;
  uint32_t bandv = x & y;
  uint32_t borv = x | y;
  uint32_t bxorv = x ^ y;
  return divv + (modv - divv) + (addv - addv) + (subv - subv) + (mulv - mulv) + (bandv + bxorv - borv + bandv);
}
