# 1 "refusal/unknown-field.c"
void f(struct passwd *p) { int x; x = p->nonesuch; }
