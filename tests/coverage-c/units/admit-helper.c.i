# 1 "units/admit-helper.c"
unsigned long *store_upper(struct map_range *m, unsigned long n) {
  if (m == 0) {
    return 0;
  }
  m->upper = n;
  return &m->upper;
}
unsigned long *alloc_range(unsigned long n) { return malloc(n * 24); }
void release(unsigned long *p) { free(p); }
