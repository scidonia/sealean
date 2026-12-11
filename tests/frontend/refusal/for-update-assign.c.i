# 1 "refusal/for-update-assign.c"
void f(void) { int i; for (i = 0; i < 3; i = i + 1) { } }
