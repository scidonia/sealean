# 1 "return-call/nondirect.c"
int f(void) { return f()(); }
