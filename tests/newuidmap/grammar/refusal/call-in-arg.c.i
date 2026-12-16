# 1 "refusal/call-in-arg.c"
void f(struct passwd *p, struct map_range *r) { have_sub_uids(have_sub_uids(p->pw_name, r->lower, r->count), 0, 0); }
