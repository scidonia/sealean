# 1 "field-store/for-update.c"

typedef unsigned int uint32_t;

void count(struct sync_sem_t *sem, uint32_t i) { for (i = 0; sem->len < 1; sem->len++) { } }
