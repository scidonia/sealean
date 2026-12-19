# 1 "field-store/unknown-field-store.c"

typedef unsigned int uint32_t;

void badStore(struct sync_sem_t *sem, uint32_t v) { sem->missing = v; }
