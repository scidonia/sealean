# 1 "coverage/nested-block-decl.c"
void f(void) {
  int y = 0;
  if (y == 0) {
    int a = 1;
    y = a;
  }
  while (y == 1) {
    int b = 2;
    y = b;
  }
  do {
    int c = 3;
    y = c;
  } while (y == 3);
}
