# 1 "structural-diagnostics/dot-member-address-value.c"
void f(void) { int x; int *p; p = &x.y; }
