# 1 "field-store/field-address.c"

typedef unsigned int uint32_t;

uint32_t *uidAddr(struct passwd *pw) { return &pw->pw_uid; }
