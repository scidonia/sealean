# 1 "candidate/explicit_helper.c"

typedef unsigned char uint8_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;

void log_msg(uint8_t *msg) { }

uint32_t *sync_addr(struct sync_sem_t *s) {
  if (s == 0) {
    return 0;
  }
  return &s->len;
}

uint32_t sync_set(struct sync_sem_t *s, uint32_t n) {
  if (s == 0) {
    return 0;
  }
  s->len = n;
  return s->len;
}

void *alloc_zero(uint64_t n) { return malloc(n); }

void *grow(void *p, uint64_t n) { return realloc(p, n); }

void release(void *p) { free(p); }

void notify(void) { log_msg("hi"); }

void sync_release(struct sync_sem_t *s) {
  if (s == 0) {
    return;
  }
  s->len = 0;
  return;
}
