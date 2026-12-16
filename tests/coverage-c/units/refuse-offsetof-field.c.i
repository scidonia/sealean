# 1 "coverage/refuse-offsetof-field.c"
void f(void) { offsetof(struct Wal, missing); }
