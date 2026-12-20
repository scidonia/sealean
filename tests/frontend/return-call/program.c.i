# 1 "return-call/program.c"
int id(int x) { return x; }
int f(int x) { return id(x); }
