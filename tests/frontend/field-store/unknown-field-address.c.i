# 1 "field-store/unknown-field-address.c"

typedef unsigned int uint32_t;

uint32_t *badAddr(struct sync_sem_t *sem) { return &sem->missing; }
