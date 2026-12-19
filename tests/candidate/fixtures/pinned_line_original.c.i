# 1 "candidate/pinned_line_original.c"

typedef unsigned long uint64_t;

uint64_t pinned(uint64_t *tape, uint64_t r, uint64_t s) {
  tape[1] = s == 0 ? r / 16 : 0;
  return tape[1];
}
