# 1 "subset/null-cmp.c"
int f(unsigned long *p) {
  int a = p == 0;
  int b = p != (void *)0;
  int c = 0 == p;
  return a + b + c;
}
