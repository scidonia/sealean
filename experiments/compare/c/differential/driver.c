/*
 * Generic driver for the shared compiler differential corpus.
 *
 * Invocation: driver --row ID --n N --blocks SPEC
 *
 * SPEC is '-' for no blocks, or comma-separated entries id:size:perm:HEX in
 * ascending id order. perm is rw or ro; HEX is uppercase hexadecimal digits,
 * two characters per byte. Read-write blocks are malloc'd and initialized from
 * HEX. The single read-only block is the pinned, naturally aligned
 * `static const uint32_t ro[1] = {7}` and must be exactly 1:4:ro:07000000.
 * Block 1 and block 2 pointers are passed to `run` (NULL when absent).
 *
 * Canonical memory string: the manifest blocks in ascending id order as
 * `b<id>=<UPPERCASE HEX BYTES>`, joined by ',', or '-' when there are no
 * blocks. runner.lean uses the same format.
 *
 * Observation lines on stdout:
 *   ROW <id> KIND=return VALUE=<u32> MEM=<canonical memory>
 *   ROW <id> KIND=signal SIG=<n> ADDR=0x<hex>
 * Exit status: 0 on a normal return, 128+signal on a trapped signal, and 2 on
 * a setup error with no observation line.
 */
#define _POSIX_C_SOURCE 200809L

#include <limits.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef MAX_BLOCKS
#define MAX_BLOCKS 8
#endif

uint32_t run(uint32_t *a, uint32_t *b, uint32_t n);

static const uint32_t ro[1] = {7};

typedef struct {
  unsigned long id;
  size_t size;
  int writable;
  unsigned char *ptr;
} Block;

static Block blocks[MAX_BLOCKS];
static int nblocks = 0;

static sigjmp_buf trap_jmp;
static volatile sig_atomic_t trap_sig = 0;
static volatile unsigned long trap_addr = 0;

static void trap_handler(int sig, siginfo_t *info, void *context) {
  (void)context;
  trap_sig = sig;
  trap_addr = info != NULL ? (unsigned long)(uintptr_t)info->si_addr : 0UL;
  siglongjmp(trap_jmp, 1);
}

static int fail(const char *msg) {
  fprintf(stderr, "driver: %s\n", msg);
  return 2;
}

static int parse_ulong(const char *s, unsigned long *out) {
  if (s == NULL || *s == '\0') {
    return 0;
  }
  unsigned long v = 0;
  for (const char *p = s; *p != '\0'; p++) {
    if (*p < '0' || *p > '9') {
      return 0;
    }
    unsigned long d = (unsigned long)(*p - '0');
    if (v > (ULONG_MAX - d) / 10UL) {
      return 0;
    }
    v = v * 10UL + d;
  }
  *out = v;
  return 1;
}

static int parse_u32(const char *s, uint32_t *out) {
  unsigned long v = 0;
  if (!parse_ulong(s, &v) || v > 4294967295UL) {
    return 0;
  }
  *out = (uint32_t)v;
  return 1;
}

static int hex_value(char c) {
  if (c >= '0' && c <= '9') {
    return c - '0';
  }
  if (c >= 'A' && c <= 'F') {
    return 10 + (c - 'A');
  }
  return -1;
}

static int parse_blocks(const char *spec) {
  if (strcmp(spec, "-") == 0) {
    return 0;
  }
  if (*spec == '\0') {
    return -1;
  }
  size_t len = strlen(spec);
  char *copy = (char *)malloc(len + 1);
  if (copy == NULL) {
    return -1;
  }
  memcpy(copy, spec, len + 1);
  char *p = copy;
  unsigned long last_id = 0;
  int have_last = 0;
  int saw_ro = 0;
  while (*p != '\0') {
    char *comma = strchr(p, ',');
    if (comma != NULL) {
      *comma = '\0';
    }
    if (*p == '\0' || nblocks >= MAX_BLOCKS) {
      free(copy);
      return -1;
    }
    char *c1 = strchr(p, ':');
    char *c2 = c1 != NULL ? strchr(c1 + 1, ':') : NULL;
    char *c3 = c2 != NULL ? strchr(c2 + 1, ':') : NULL;
    if (c1 == NULL || c2 == NULL || c3 == NULL || strchr(c3 + 1, ':') != NULL) {
      free(copy);
      return -1;
    }
    *c1 = '\0';
    *c2 = '\0';
    *c3 = '\0';
    unsigned long id = 0;
    unsigned long size_n = 0;
    if (!parse_ulong(p, &id) || id == 0) {
      free(copy);
      return -1;
    }
    if (!parse_ulong(c1 + 1, &size_n) || size_n == 0 || size_n > 4096) {
      free(copy);
      return -1;
    }
    if (have_last && id <= last_id) {
      free(copy);
      return -1;
    }
    last_id = id;
    have_last = 1;
    char *perm = c2 + 1;
    char *hex = c3 + 1;
    size_t size = (size_t)size_n;
    if (strlen(hex) != 2 * size) {
      free(copy);
      return -1;
    }
    for (size_t i = 0; i < size; i++) {
      if (hex_value(hex[2 * i]) < 0 || hex_value(hex[2 * i + 1]) < 0) {
        free(copy);
        return -1;
      }
    }
    int writable = 0;
    unsigned char *ptr = NULL;
    if (strcmp(perm, "rw") == 0) {
      writable = 1;
      ptr = (unsigned char *)malloc(size);
      if (ptr == NULL) {
        free(copy);
        return -1;
      }
      for (size_t i = 0; i < size; i++) {
        ptr[i] = (unsigned char)((hex_value(hex[2 * i]) << 4) |
                                 hex_value(hex[2 * i + 1]));
      }
    } else if (strcmp(perm, "ro") == 0) {
      writable = 0;
      if (saw_ro || id != 1 || size != 4 || strcmp(hex, "07000000") != 0) {
        free(copy);
        return -1;
      }
      saw_ro = 1;
      const unsigned char *rob = (const unsigned char *)(const void *)ro;
      for (size_t i = 0; i < 4; i++) {
        unsigned char want = (unsigned char)((hex_value(hex[2 * i]) << 4) |
                                             hex_value(hex[2 * i + 1]));
        if (rob[i] != want) {
          free(copy);
          return -1;
        }
      }
      ptr = (unsigned char *)(uintptr_t)ro;
    } else {
      free(copy);
      return -1;
    }
    blocks[nblocks].id = id;
    blocks[nblocks].size = size;
    blocks[nblocks].writable = writable;
    blocks[nblocks].ptr = ptr;
    nblocks++;
    if (comma == NULL) {
      break;
    }
    p = comma + 1;
    if (*p == '\0') {
      free(copy);
      return -1;
    }
  }
  free(copy);
  return 0;
}

static int format_memory(char *out, size_t cap) {
  static const char digits[] = "0123456789ABCDEF";
  if (nblocks == 0) {
    if (cap < 2) {
      return 0;
    }
    out[0] = '-';
    out[1] = '\0';
    return 1;
  }
  size_t pos = 0;
  for (int i = 0; i < nblocks; i++) {
    if (i > 0) {
      if (pos + 1 >= cap) {
        return 0;
      }
      out[pos++] = ',';
    }
    int w = snprintf(out + pos, cap - pos, "b%lu=", blocks[i].id);
    if (w < 0 || (size_t)w >= cap - pos) {
      return 0;
    }
    pos += (size_t)w;
    for (size_t j = 0; j < blocks[i].size; j++) {
      if (pos + 2 >= cap) {
        return 0;
      }
      unsigned char b = blocks[i].ptr[j];
      out[pos++] = digits[(b >> 4) & 15];
      out[pos++] = digits[b & 15];
    }
  }
  out[pos] = '\0';
  return 1;
}

int main(int argc, char **argv) {
  const char *row = NULL;
  uint32_t n = 0;
  int have_n = 0;
  const char *blocks_spec = NULL;
  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--row") == 0 && i + 1 < argc && row == NULL) {
      row = argv[++i];
    } else if (strcmp(argv[i], "--n") == 0 && i + 1 < argc && !have_n) {
      if (!parse_u32(argv[++i], &n)) {
        return fail("bad --n value");
      }
      have_n = 1;
    } else if (strcmp(argv[i], "--blocks") == 0 && i + 1 < argc &&
               blocks_spec == NULL) {
      blocks_spec = argv[++i];
    } else {
      return fail("usage: driver --row ID --n N --blocks SPEC");
    }
  }
  if (row == NULL || *row == '\0' || !have_n || blocks_spec == NULL) {
    return fail("missing --row, --n or --blocks");
  }
  if (parse_blocks(blocks_spec) != 0) {
    return fail("bad block specification");
  }
  uint32_t *a = NULL;
  uint32_t *b = NULL;
  for (int i = 0; i < nblocks; i++) {
    if (blocks[i].id == 1) {
      a = (uint32_t *)(void *)blocks[i].ptr;
    } else if (blocks[i].id == 2) {
      b = (uint32_t *)(void *)blocks[i].ptr;
    }
  }
  struct sigaction sa;
  memset(&sa, 0, sizeof(sa));
  sa.sa_sigaction = trap_handler;
  sa.sa_flags = SA_SIGINFO;
  sigemptyset(&sa.sa_mask);
  int sigs[4] = {SIGSEGV, SIGFPE, SIGBUS, SIGILL};
  for (int i = 0; i < 4; i++) {
    if (sigaction(sigs[i], &sa, NULL) != 0) {
      return fail("signal handler setup failed");
    }
  }
  if (sigsetjmp(trap_jmp, 1) != 0) {
    int sig = (int)trap_sig;
    unsigned long addr = (unsigned long)trap_addr;
    printf("ROW %s KIND=signal SIG=%d ADDR=0x%lx\n", row, sig, addr);
    fflush(stdout);
    return 128 + sig;
  }
  volatile uint32_t result = run(a, b, n);
  char memory[4096];
  if (!format_memory(memory, sizeof(memory))) {
    return fail("canonical memory string too long");
  }
  printf("ROW %s KIND=return VALUE=%u MEM=%s\n", row, (unsigned)result, memory);
  fflush(stdout);
  return 0;
}
