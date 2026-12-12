# 1 "refusal/call-in-return.c"
_Bool f(struct passwd *p, struct map_range *r) { return have_sub_uids(p->pw_name, r->lower, r->count); }
