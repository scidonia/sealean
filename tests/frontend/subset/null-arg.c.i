# 1 "subset/null-arg.c"
unsigned long *id(unsigned long *p) { return p; }
unsigned long *call_zero(void) { return id(0); }
void release_zero(void) { free(0); }
