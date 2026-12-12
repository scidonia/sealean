# 1 "refusal/lib-arg-count.c"
void f(struct passwd *p) { have_sub_uids(p->pw_name, 0); }
