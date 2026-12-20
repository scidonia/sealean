# 1 "return-call/prototype.c"
int g(void);
int f(void) { return g(); }
