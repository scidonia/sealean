# 1 "field-store/field-store.c"

typedef unsigned int uint32_t;

void setUid(struct passwd *pw, uint32_t v) { pw->pw_uid = v; }
