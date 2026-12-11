# 1 "coverage/refuse-static-nonconst.c"
void f(void) { int x; _Static_assert(x, "m"); }
