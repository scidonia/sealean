typedef unsigned int uint32_t;

void transfer_one(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t i = 0;
  while (i < n) {
    a[0] = a[0] - 1;
    b[0] = b[0] + 1;
    i = i + 1;
  }
  return;
}

void transfer_two(uint32_t *a, uint32_t *b, uint32_t n) {
  uint32_t i = 0;
  while (i + 1 < n) {
    a[0] = a[0] - 2;
    b[0] = b[0] + 2;
    i = i + 2;
  }
  if (i < n) {
    a[0] = a[0] - 1;
    b[0] = b[0] + 1;
    i = i + 1;
  }
  return;
}
