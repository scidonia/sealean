# 1 "coverage/for-decl.c"
void f(void) {
  int s = 0;
  for (int i = 0; i < 3; i++) {
    s = s + i;
  }
}
