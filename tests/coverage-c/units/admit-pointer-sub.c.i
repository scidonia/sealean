# 1 "coverage/pointer-sub.c"
void f(void) {
  unsigned char a[2] = {1, 2};
  unsigned char *p = a;
  p -= 1;
}
