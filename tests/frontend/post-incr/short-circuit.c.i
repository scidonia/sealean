# 1 "post-incr/short-circuit.c"
void f(void) { int x; int y; x = y && y++; }
