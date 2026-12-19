# 1 "candidate/layout_candidate.c"

typedef unsigned long uint64_t;

uint64_t readLen(struct sync_sem_t *sem, uint64_t k) {
  return sem->len + k;
}
