# 1 "coverage/combined.c"
void f(void) {
  unsigned char a[2] = {1};
  int i = 'A';
  for (i = 0; i < 2; i++) { a[0] = a[0] + 1; }
  unsigned long n = sizeof(unsigned int);
  _Static_assert(1, "m");
}
