# 1 "units/check.c"
_Bool verify_range(struct passwd *pw, struct map_range *range) {
  if (range->count == 0) {
    return 0;
  }
  have_sub_uids(pw->pw_name, range->lower, range->count);
  if (have_sub_uids(pw->pw_name, range->lower, range->count)) {
    return 1;
  }
  if (range->count == 1 && pw->pw_uid == range->lower) {
    return 1;
  }
  return 0;
}
