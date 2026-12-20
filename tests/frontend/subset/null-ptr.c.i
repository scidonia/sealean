# 1 "subset/null-ptr.c"
void f(void) {
  unsigned long *p = 0;
  unsigned char *q = (unsigned char *)0;
  void *v = (void *)0;
  p = 0;
  v = 0;
}
