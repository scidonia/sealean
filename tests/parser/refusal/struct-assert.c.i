# 1 "refusal/struct-assert.c"
struct S { _Static_assert(1, "m"); int x; };
