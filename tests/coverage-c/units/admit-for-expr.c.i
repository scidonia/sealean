# 1 "coverage/for-expr.c"
void f(void) {
  int s = 0;
  int i;
  for (i = 0; i < 3; i++) {
    s = s + i;
  }
}
