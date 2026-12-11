# 1 "coverage/block-decl.c"
void f(void) {
  int y = 0;
  {
    int x = 5;
    y = x;
  }
}
