# 1 "refusal/call-in-cond.c"
void f(struct passwd *p, struct map_range *r) { int x; x = (have_sub_uids(p->pw_name, r->lower, r->count) ? 1 : 0); }
