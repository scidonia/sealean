# 1 "structural-diagnostics/dot-member-call-destination.c"
void g(void) { }
void f(void) { int x; x.y = g(); }
