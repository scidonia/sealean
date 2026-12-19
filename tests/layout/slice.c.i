# 1 "layout/slice.c"

typedef unsigned long uint64_t;

uint64_t syncRead(struct sync_sem_t *sem, uint64_t i) {
  return sem->limbs[i] + sem->len + offsetof(struct sync_sem_t, len);
}
