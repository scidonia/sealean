typedef unsigned int uint32_t;

void *memcpy(void *dest, const void *src, unsigned long n);

uint32_t run(uint32_t *a, uint32_t *b, uint32_t n) {
  memcpy(a, b, n);
  return a[0];
}
