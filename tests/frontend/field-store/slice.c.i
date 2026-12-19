# 1 "field-store/slice.c"

typedef unsigned int uint32_t;

void syncSet(struct sync_sem_t *sem, uint32_t n) { sem->len = n; sem->len += n; sem->len++; }
uint32_t *syncAddr(struct sync_sem_t *sem) { return &sem->len; }
