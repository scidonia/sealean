# 1 "refusal/field-address.c"
void f(struct passwd *p) { &p->pw_name; }
