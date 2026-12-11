# 1 "coverage/static-accept.c"
void f(void) { _Static_assert(sizeof(unsigned int) == 4, "m"); }
