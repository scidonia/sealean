# 1 "external/opaque_candidate.c"

typedef unsigned long uint64_t;

void helper(uint64_t x) {
  external_opaque_add(x, 7);
  return;
}

uint64_t bound(uint64_t x) {
  uint64_t y = 0;
  y = external_opaque_add(x, 7);
  return y;
}
