# 1 "units/null-pointer-run.c"
unsigned long *p_value(void) {
  unsigned long *p;
  p = 0;
  return p;
}
int p_is_null(void) {
  unsigned long *p = 0;
  return p == 0;
}
int p_not_null(void) {
  unsigned long *p = 0;
  return p != 0;
}
