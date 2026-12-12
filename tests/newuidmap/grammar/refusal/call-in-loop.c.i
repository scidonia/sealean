# 1 "refusal/call-in-loop.c"
void f(struct passwd *p, struct map_range *r) { while (have_sub_uids(p->pw_name, r->lower, r->count)) { } }
