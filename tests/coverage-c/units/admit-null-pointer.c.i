# 1 "units/admit-null-pointer.c"
unsigned char *pick(int c, unsigned char *p) { return c ? p : 0; }
unsigned char *ret_zero(void) { return 0; }
void store(void) {
  unsigned long *p = 0;
  void *v = (void *)0;
  p = 0;
  free(0);
}
