# 1 "refusal/static-assert-nonconst.c"
void f(void) { int x; _Static_assert(x, "m"); }
