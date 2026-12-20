# 1 "external/panic_helper.c"

void guard(uint64_t x) {
  if (x == 0) {
    external_panic();
  }
  return;
}
