# 1 "units/post-inc-value.c.i"
int old_value(void) {
  int y = 5;
  int x;
  x = y++;
  return x;
}
int new_value(void) {
  int y = 5;
  int x;
  x = y++;
  return y;
}
