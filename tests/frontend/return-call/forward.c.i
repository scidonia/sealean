# 1 "return-call/forward.c"
int f(int x) { return id(x); }
int id(int x) { return x; }
