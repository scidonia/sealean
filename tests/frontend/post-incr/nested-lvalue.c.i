# 1 "post-incr/nested-lvalue.c"
void f(void) { int a[2]; int i; int x; x = a[i++]++; }
