# 1 "subset/null-cond.c"
unsigned char *pickA(int c, unsigned char *p) { return c ? p : 0; }
unsigned char *pickB(int c, unsigned char *p) { return c ? 0 : p; }
