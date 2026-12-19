# 1 "field-store/pointer-field-inc.c"

typedef unsigned int uint32_t;

void advance(struct passwd *pw) { pw->pw_name++; }
