# 1 "subset/return-call.c"
int id(int x) { return x; }
int f(int x) { return id(x); }
