/*
** Native reference checks for the pinned SQLite WAL functions.
**
** c/sqlite/wal_pin.c is included as this translation unit so the pinned
** `static` walChecksumBytes and walDecodeFrame definitions are callable
** without a separate declaration or link step. No expectation is obtained by
** calling those functions: each expected checksum is either a literal
** recorded from Sealean/Sqlite/Wal/Spec.lean or a value produced by the
** independent byte-level fold below, and the fold is checked against those
** literals before it is used for anything.
**
** Every case prints `wal: PASS <name>` or
** `wal: FAIL <name>: <label> expected <value> got <value>`. The final line
** `wal: <N> cases passed` reports success, and the exit status is zero
** exactly when every case passed. A fold check that disagrees with a literal
** stops the run before any pinned function is called, so a fold defect cannot
** be masked by the implementation under test.
*/

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stddef.h>

#ifndef WAL_PIN_C
#define WAL_PIN_C "../../c/sqlite/wal_pin.c"
#endif
#include WAL_PIN_C

#define GUARD_BYTE 0xA5u
#define OUTPUT_SENTINEL 0xA5A5A5A5u
#define OUT_A_SENTINEL 0xA5A5A5A5u
#define OUT_B_SENTINEL 0x5A5A5A5Au

/* ----------------------------------------------------------------------- */
/* Case accounting                                                         */
/* ----------------------------------------------------------------------- */

static int total_cases;
static int failed_cases;

static void fail_u32(const char *name, const char *label, u32 expected,
                     u32 got) {
  printf("wal: FAIL %s: %s expected 0x%08x got 0x%08x\n", name, label,
         (unsigned)expected, (unsigned)got);
}

static int check_u32(const char *name, const char *label, u32 expected,
                     u32 got) {
  if (expected == got) {
    return 0;
  }
  fail_u32(name, label, expected, got);
  return 1;
}

static void record_case(const char *name, int failed) {
  total_cases++;
  if (failed) {
    failed_cases++;
  } else {
    printf("wal: PASS %s\n", name);
  }
}

static void *xmalloc(size_t n) {
  void *p = malloc(n);
  if (p == NULL) {
    printf("wal: FAIL allocation: %zu bytes\n", n);
    exit(1);
  }
  return p;
}

/* Join a prefix, a base name and a suffix into a fixed buffer. The case
   names in this harness are short, so an overflow is a harness defect and is
   reported rather than truncated. */
static void make_case_name(char *dst, size_t cap, const char *prefix,
                           const char *base, const char *suffix) {
  size_t p = strlen(prefix);
  size_t b = strlen(base);
  size_t s = strlen(suffix);

  if (p + b + s + 1 > cap) {
    printf("wal: FAIL case-name: name does not fit its buffer\n");
    exit(1);
  }
  memcpy(dst, prefix, p);
  memcpy(dst + p, base, b);
  memcpy(dst + p + b, suffix, s);
  dst[p + b + s] = '\0';
}

/* ----------------------------------------------------------------------- */
/* Independent byte-level fold                                             */
/*                                                                         */
/* One eight-byte group contributes x and y, decoded in the selected order. */
/* The next pair is a' = a + x + b and b' = b + y + a', modulo 2^32, which  */
/* is exactly the arithmetic of Sealean.Sqlite.Wal.step.                   */
/* ----------------------------------------------------------------------- */

struct spec_pair {
  u32 a;
  u32 b;
};

static u32 spec_le32(const u8 *p) {
  return (u32)p[0] | ((u32)p[1] << 8) | ((u32)p[2] << 16) |
         ((u32)p[3] << 24);
}

static u32 spec_be32(const u8 *p) {
  return ((u32)p[0] << 24) | ((u32)p[1] << 16) | ((u32)p[2] << 8) |
         (u32)p[3];
}

static void put_be32(u8 *p, u32 v) {
  p[0] = (u8)(v >> 24);
  p[1] = (u8)(v >> 16);
  p[2] = (u8)(v >> 8);
  p[3] = (u8)v;
}

static struct spec_pair spec_step(int big, u32 a, u32 b, const u8 *g) {
  u32 x = big ? spec_be32(g) : spec_le32(g);
  u32 y = big ? spec_be32(g + 4) : spec_le32(g + 4);
  struct spec_pair s;

  s.a = a + x + b; /* unsigned arithmetic wraps modulo 2^32 */
  s.b = b + y + s.a;
  return s;
}

static struct spec_pair spec_extend(int big, u32 a, u32 b, const u8 *p,
                                    size_t n) {
  struct spec_pair s;
  size_t i = 0;

  s.a = a;
  s.b = b;
  while (i + 8 <= n) {
    s = spec_step(big, s.a, s.b, p + i);
    i += 8;
  }
  if (i < n) {
    /* A final group shorter than eight bytes reads its missing bytes as
       zero, as the specification's fold does. */
    u8 group[8] = {0, 0, 0, 0, 0, 0, 0, 0};
    memcpy(group, p + i, n - i);
    s = spec_step(big, s.a, s.b, group);
  }
  return s;
}

static void fill_cycling(u8 *p, size_t n) {
  size_t i;

  for (i = 0; i < n; i++) {
    p[i] = (u8)(i % 8);
  }
}

/* ----------------------------------------------------------------------- */
/* Fold validation against the recorded vectors                            */
/* ----------------------------------------------------------------------- */

struct cksum_vector {
  const char *name;
  int big;
  u32 seed_a;
  u32 seed_b;
  size_t len;
  int filled; /* nonzero: 0xff bytes; zero: cycling bytes */
  u32 want_a;
  u32 want_b;
};

static const struct cksum_vector cksum_vectors[] = {
    {"le-8-zero", 0, 0, 0, 8, 0, 0x03020100u, 0x0a080604u},
    {"be-8-zero", 1, 0, 0, 8, 0, 0x00010203u, 0x0406080au},
    {"le-8-wrap", 0, 0xffffffffu, 0xffffffffu, 8, 0, 0x030200feu,
     0x0a080601u},
    {"le-24-wrap-a", 0, 0xffffffffu, 0, 24, 0, 0x34281c0bu, 0x5c483418u},
    {"be-56-wrap-b", 1, 0, 0xffffffffu, 56, 0, 0xa6096b4au, 0xedcba710u},
    {"le-64-ff", 0, 0xffffffffu, 0xffffffffu, 64, 1, 0xfffff387u,
     0xffffebd1u},
    {"le-72-nonzero", 0, 0xdeadbeefu, 0x12345678u, 72, 0, 0x07ea4123u,
     0xfc0266a0u},
    {"le-65536-zero", 0, 0, 0, 65536, 0, 0xa2f4bb84u, 0xff300becu},
    {"be-65536-nonzero", 1, 0x9e3779b9u, 0x7f4a7c15u, 65536, 0,
     0x5bef0101u, 0x7e128ff5u},
};

#define NCKSUM (sizeof cksum_vectors / sizeof cksum_vectors[0])

static void fill_vector_input(u8 *p, const struct cksum_vector *v) {
  if (v->filled) {
    memset(p, 0xff, v->len);
  } else {
    fill_cycling(p, v->len);
  }
}

static void run_fold_vector(const struct cksum_vector *v) {
  char name[64];
  u8 *buf = xmalloc(v->len == 0 ? 1 : v->len);
  struct spec_pair got;
  int failed = 0;

  fill_vector_input(buf, v);
  got = spec_extend(v->big, v->seed_a, v->seed_b, buf, v->len);
  make_case_name(name, sizeof name, "fold-", v->name, "");
  failed |= check_u32(name, "checksum.a", v->want_a, got.a);
  failed |= check_u32(name, "checksum.b", v->want_b, got.b);
  record_case(name, failed);
  free(buf);
}

static void run_fold_witness(const char *name, int big, u32 page_no,
                             u32 db_size, u32 want_a, u32 want_b) {
  u8 header[8];
  u8 page[512];
  struct spec_pair got;
  int failed = 0;

  put_be32(header, page_no);
  put_be32(header + 4, db_size);
  memset(page, 0x5a, sizeof page);
  got = spec_extend(big, 0, 0, header, sizeof header);
  got = spec_extend(big, got.a, got.b, page, sizeof page);
  failed |= check_u32(name, "checksum.a", want_a, got.a);
  failed |= check_u32(name, "checksum.b", want_b, got.b);
  record_case(name, failed);
}

static void run_fold_checks(void) {
  size_t i;

  for (i = 0; i < NCKSUM; i++) {
    run_fold_vector(&cksum_vectors[i]);
  }
  /* The three witness pairs of the decoder's accepted and page-zero frames. */
  run_fold_witness("fold-witness-le-512", 0, 1, 0, 0xf4d26d1au, 0xf492b85cu);
  run_fold_witness("fold-witness-be-512", 1, 1, 0, 0x5d7e37fcu, 0x471dae03u);
  run_fold_witness("fold-witness-page-zero", 0, 0, 0, 0x12d26d1au,
                   0x4d92b85cu);
}

/* ----------------------------------------------------------------------- */
/* Checked calls into the pinned checksum helper                           */
/* ----------------------------------------------------------------------- */

static void run_cksum_vector(const struct cksum_vector *v) {
  char name[64];
  char alias_name[96];
  size_t total = 8 + v->len + 8;
  u8 *buf = xmalloc(total);
  u8 *data = buf + 8;
  u8 *snapshot = xmalloc(total);
  u32 out[4];
  u32 seed[2];
  u32 alias[4];
  int native = v->big ? 0 : 1;
  int failed;

  make_case_name(name, sizeof name, "cksum-", v->name, "");
  make_case_name(alias_name, sizeof alias_name, name, "", "-alias");

  memset(buf, GUARD_BYTE, 8);
  fill_vector_input(data, v);
  memset(data + v->len, GUARD_BYTE, 8);
  memcpy(snapshot, buf, total);

  /* Separate seed storage and a distinct output, with sentinel words on
     either side of the two-word output. */
  seed[0] = v->seed_a;
  seed[1] = v->seed_b;
  out[0] = OUTPUT_SENTINEL;
  out[1] = OUTPUT_SENTINEL;
  out[2] = OUTPUT_SENTINEL;
  out[3] = OUTPUT_SENTINEL;

  walChecksumBytes(native, data, (int)v->len, seed, out + 1);

  failed = 0;
  failed |= check_u32(name, "output.a", v->want_a, out[1]);
  failed |= check_u32(name, "output.b", v->want_b, out[2]);
  failed |= check_u32(name, "output-guard-before", OUTPUT_SENTINEL, out[0]);
  failed |= check_u32(name, "output-guard-after", OUTPUT_SENTINEL, out[3]);
  failed |= check_u32(name, "seed.a", v->seed_a, seed[0]);
  failed |= check_u32(name, "seed.b", v->seed_b, seed[1]);
  failed |= check_u32(name, "input-bytes", 1,
                      memcmp(buf, snapshot, total) == 0);
  record_case(name, failed);

  /* Exact aliasing: the seed pair sits between two sentinel words, and aIn
     and aOut are the same pair. The initial pair must be read before the two
     words are stored back. */
  fill_vector_input(data, v);
  memcpy(snapshot, buf, total);
  alias[0] = OUTPUT_SENTINEL;
  alias[1] = v->seed_a;
  alias[2] = v->seed_b;
  alias[3] = OUTPUT_SENTINEL;

  walChecksumBytes(native, data, (int)v->len, alias + 1, alias + 1);

  failed = 0;
  failed |= check_u32(alias_name, "output.a", v->want_a, alias[1]);
  failed |= check_u32(alias_name, "output.b", v->want_b, alias[2]);
  failed |= check_u32(alias_name, "output-guard-before", OUTPUT_SENTINEL,
                      alias[0]);
  failed |= check_u32(alias_name, "output-guard-after", OUTPUT_SENTINEL,
                      alias[3]);
  failed |= check_u32(alias_name, "input-bytes", 1,
                      memcmp(buf, snapshot, total) == 0);
  record_case(alias_name, failed);

  free(buf);
  free(snapshot);
}

static void run_cksum_null(void) {
  const char *name = "cksum-null-8";
  size_t len = 8;
  size_t total = 8 + len + 8;
  u8 *buf = xmalloc(total);
  u8 *data = buf + 8;
  u8 *snapshot = xmalloc(total);
  u32 out[4];
  int failed;

  memset(buf, GUARD_BYTE, 8);
  fill_cycling(data, len);
  memset(data + len, GUARD_BYTE, 8);
  memcpy(snapshot, buf, total);
  out[0] = OUTPUT_SENTINEL;
  out[1] = OUTPUT_SENTINEL;
  out[2] = OUTPUT_SENTINEL;
  out[3] = OUTPUT_SENTINEL;

  walChecksumBytes(1, data, (int)len, NULL, out + 1);

  failed = 0;
  failed |= check_u32(name, "output.a", 0x03020100u, out[1]);
  failed |= check_u32(name, "output.b", 0x0a080604u, out[2]);
  failed |= check_u32(name, "output-guard-before", OUTPUT_SENTINEL, out[0]);
  failed |= check_u32(name, "output-guard-after", OUTPUT_SENTINEL, out[3]);
  failed |= check_u32(name, "input-bytes", 1,
                      memcmp(buf, snapshot, total) == 0);
  record_case(name, failed);

  free(buf);
  free(snapshot);
}

/* ----------------------------------------------------------------------- */
/* Checked calls into the pinned four-byte helper                          */
/* ----------------------------------------------------------------------- */

static void run_get4_case(const char *name, const u8 *bytes, u32 want) {
  u8 copy[4];
  u32 got;
  int failed = 0;

  memcpy(copy, bytes, 4);
  got = sqlite3Get4byte(bytes);
  failed |= check_u32(name, "value", want, got);
  failed |= check_u32(name, "be32", spec_be32(bytes), got);
  failed |= check_u32(name, "input-bytes", 1, memcmp(bytes, copy, 4) == 0);
  record_case(name, failed);
}

static void run_get4_checks(void) {
  u8 run[8];
  u8 magic[4];
  u8 page[4];
  size_t i;

  for (i = 0; i < 8; i++) {
    run[i] = (u8)(i % 8);
  }
  run_get4_case("get4-0", run + 0, 0x00010203u);
  run_get4_case("get4-1", run + 1, 0x01020304u);
  run_get4_case("get4-3", run + 3, 0x03040506u);
  run_get4_case("get4-4", run + 4, 0x04050607u);

  put_be32(magic, 0x377f0682u);
  put_be32(page, 0x01020304u);
  run_get4_case("get4-magic", magic, 0x377f0682u);
  run_get4_case("get4-page", page, 0x01020304u);
}

/* ----------------------------------------------------------------------- */
/* Checked calls into the pinned frame decoder                             */
/* ----------------------------------------------------------------------- */

struct dec_case {
  const char *name;
  int big;
  u32 page_size; /* byte count handed to the helper; zero tests the guard */
  u32 prev_a;
  u32 prev_b;
  u32 page_no;
  u32 db_size;
  u32 salt1;    /* frame header's copied salt words */
  u32 salt2;
  u32 wal_salt_a; /* the WAL header's salt words, kept as raw bytes */
  u32 wal_salt_b;
  u32 stored_a;
  u32 stored_b;
  int stored_from_fold;
  int want_ret;
  int want_outputs;
  u32 want_page;
  u32 want_trunc;
  u32 final_a;
  u32 final_b;
  int final_from_fold;
  int final_differs; /* the final pair must differ from the initial pair */
};

static const struct dec_case dec_cases[] = {
    {.name = "dec-accept-le-512",
     .page_size = 512,
     .page_no = 1,
     .salt1 = 0x11223344u,
     .salt2 = 0x55667788u,
     .wal_salt_a = 0x11223344u,
     .wal_salt_b = 0x55667788u,
     .stored_a = 0xf4d26d1au,
     .stored_b = 0xf492b85cu,
     .want_ret = 1,
     .want_outputs = 1,
     .want_page = 1,
     .final_a = 0xf4d26d1au,
     .final_b = 0xf492b85cu},
    {.name = "dec-accept-be-512",
     .big = 1,
     .page_size = 512,
     .page_no = 1,
     .salt1 = 0x11223344u,
     .salt2 = 0x55667788u,
     .wal_salt_a = 0x11223344u,
     .wal_salt_b = 0x55667788u,
     .stored_a = 0x5d7e37fcu,
     .stored_b = 0x471dae03u,
     .want_ret = 1,
     .want_outputs = 1,
     .want_page = 1,
     .final_a = 0x5d7e37fcu,
     .final_b = 0x471dae03u},
    {.name = "dec-salt-mismatch",
     .page_size = 512,
     .prev_a = 0xdeadbeefu,
     .prev_b = 0x01234567u,
     .page_no = 1,
     .salt1 = 0x11223344u,
     .salt2 = 0x55667789u,
     .wal_salt_a = 0x11223344u,
     .wal_salt_b = 0x55667788u,
     .final_a = 0xdeadbeefu,
     .final_b = 0x01234567u},
    {.name = "dec-page-zero",
     .page_size = 512,
     .page_no = 0,
     .salt1 = 0x11223344u,
     .salt2 = 0x55667788u,
     .wal_salt_a = 0x11223344u,
     .wal_salt_b = 0x55667788u},
    {.name = "dec-pagesize-zero",
     .page_size = 0,
     .prev_a = 0x9e3779b9u,
     .prev_b = 0x7f4a7c15u,
     .page_no = 1,
     .salt1 = 0x11223344u,
     .salt2 = 0x55667788u,
     .wal_salt_a = 0x11223344u,
     .wal_salt_b = 0x55667788u,
     .final_a = 0x9e3779b9u,
     .final_b = 0x7f4a7c15u},
    {.name = "dec-checksum-word-a",
     .page_size = 512,
     .page_no = 1,
     .salt1 = 0x11223344u,
     .salt2 = 0x55667788u,
     .wal_salt_a = 0x11223344u,
     .wal_salt_b = 0x55667788u,
     .stored_a = 0xf4d26d1bu,
     .stored_b = 0xf492b85cu,
     .final_a = 0xf4d26d1au,
     .final_b = 0xf492b85cu},
    {.name = "dec-checksum-word-b",
     .page_size = 512,
     .page_no = 1,
     .salt1 = 0x11223344u,
     .salt2 = 0x55667788u,
     .wal_salt_a = 0x11223344u,
     .wal_salt_b = 0x55667788u,
     .stored_a = 0xf4d26d1au,
     .stored_b = 0xf492b85du,
     .final_a = 0xf4d26d1au,
     .final_b = 0xf492b85cu},
    {.name = "dec-late-reject",
     .page_size = 512,
     .prev_a = 0x9e3779b9u,
     .prev_b = 0x7f4a7c15u,
     .page_no = 1,
     .salt1 = 0x11223344u,
     .salt2 = 0x55667788u,
     .wal_salt_a = 0x11223344u,
     .wal_salt_b = 0x55667788u,
     .final_from_fold = 1,
     .final_differs = 1},
    {.name = "dec-accept-le-65536",
     .page_size = 65536,
     .page_no = 1,
     .salt1 = 0x11223344u,
     .salt2 = 0x55667788u,
     .wal_salt_a = 0x11223344u,
     .wal_salt_b = 0x55667788u,
     .stored_from_fold = 1,
     .want_ret = 1,
     .want_outputs = 1,
     .want_page = 1,
     .final_from_fold = 1},
    {.name = "dec-accept-be-65536",
     .big = 1,
     .page_size = 65536,
     .page_no = 1,
     .salt1 = 0x11223344u,
     .salt2 = 0x55667788u,
     .wal_salt_a = 0x11223344u,
     .wal_salt_b = 0x55667788u,
     .stored_from_fold = 1,
     .want_ret = 1,
     .want_outputs = 1,
     .want_page = 1,
     .final_from_fold = 1},
};

#define NDEC (sizeof dec_cases / sizeof dec_cases[0])

/* The decoder only writes its rolling pair; every other byte of the context
   must be preserved, including the unrelated fields of the same object. */
static int wal_preserved(const Wal *before, const Wal *after) {
  size_t head = offsetof(Wal, hdr) + offsetof(WalIndexHdr, aFrameCksum);
  size_t tail = head + 2 * sizeof(u32);

  if (memcmp((const u8 *)before, (const u8 *)after, head) != 0) {
    return 0;
  }
  if (memcmp((const u8 *)before + tail, (const u8 *)after + tail,
             sizeof(Wal) - tail) != 0) {
    return 0;
  }
  return 1;
}

static void run_dec_case(const struct dec_case *c) {
  size_t page_bytes = c->page_size ? c->page_size : 32;
  size_t total = 8 + WAL_FRAME_HDRSIZE + page_bytes + 8;
  u8 *buf = xmalloc(total);
  u8 *snapshot = xmalloc(total);
  u8 *frame = buf + 8;
  u8 *data = frame + WAL_FRAME_HDRSIZE;
  u8 wal_salt_bytes[8];
  Wal wal;
  Wal wal_before;
  struct spec_pair cand;
  u32 stored_a = c->stored_a;
  u32 stored_b = c->stored_b;
  u32 final_a = c->final_a;
  u32 final_b = c->final_b;
  u32 pgno = OUT_A_SENTINEL;
  u32 trunc = OUT_B_SENTINEL;
  int ret;
  int failed = 0;

  memset(buf, GUARD_BYTE, total);
  if (c->page_size != 0) {
    memset(data, 0x5a, c->page_size);
  }
  put_be32(frame + 0, c->page_no);
  put_be32(frame + 4, c->db_size);
  put_be32(frame + 8, c->salt1);
  put_be32(frame + 12, c->salt2);

  /* The frame's candidate pair, from the fold already checked against the
     recorded vectors: the first eight header bytes, then the page. */
  cand = spec_extend(c->big, c->prev_a, c->prev_b, frame, 8);
  cand = spec_extend(c->big, cand.a, cand.b, data, c->page_size);
  if (c->stored_from_fold) {
    stored_a = cand.a;
    stored_b = cand.b;
  }
  if (c->final_from_fold) {
    final_a = cand.a;
    final_b = cand.b;
  }
  put_be32(frame + 16, stored_a);
  put_be32(frame + 20, stored_b);
  memcpy(snapshot, buf, total);

  memset(&wal, 0, sizeof wal);
  wal.szPage = c->page_size;
  wal.hdr.bigEndCksum = (u8)(c->big ? 1 : 0);
  wal.hdr.aFrameCksum[0] = c->prev_a;
  wal.hdr.aFrameCksum[1] = c->prev_b;
  /* aSalt holds the WAL header's eight salt bytes verbatim. They are encoded
     big-endian, as the header stores them, and copied as raw bytes; storing a
     word through the decoder helper would reverse them on this host. */
  put_be32(wal_salt_bytes + 0, c->wal_salt_a);
  put_be32(wal_salt_bytes + 4, c->wal_salt_b);
  memcpy(wal.hdr.aSalt, wal_salt_bytes, 8);
  memcpy(&wal_before, &wal, sizeof wal);

  ret = walDecodeFrame(&wal, &pgno, &trunc, data, frame);

  failed |= check_u32(c->name, "ret", (u32)c->want_ret, (u32)ret);
  if (c->want_outputs) {
    failed |= check_u32(c->name, "pgno", c->want_page, pgno);
    failed |= check_u32(c->name, "trunc", c->want_trunc, trunc);
  } else {
    failed |= check_u32(c->name, "pgno", OUT_A_SENTINEL, pgno);
    failed |= check_u32(c->name, "trunc", OUT_B_SENTINEL, trunc);
  }
  failed |= check_u32(c->name, "final.a", final_a, wal.hdr.aFrameCksum[0]);
  failed |= check_u32(c->name, "final.b", final_b, wal.hdr.aFrameCksum[1]);
  if (c->final_differs) {
    int differs = wal.hdr.aFrameCksum[0] != c->prev_a ||
                  wal.hdr.aFrameCksum[1] != c->prev_b;
    failed |= check_u32(c->name, "final-differs", 1, (u32)differs);
  }
  failed |= check_u32(c->name, "frame-page-bytes", 1,
                      memcmp(buf, snapshot, total) == 0);
  failed |= check_u32(c->name, "wal-preserved", 1,
                      (u32)wal_preserved(&wal_before, &wal));
  record_case(c->name, failed);

  free(buf);
  free(snapshot);
}

/* ----------------------------------------------------------------------- */

int main(void) {
  size_t i;

  /* The fold is validated first. A disagreement here is a harness defect
     and stops the run before any pinned function is called. */
  run_fold_checks();
  if (failed_cases != 0) {
    printf("wal: %d of %d cases failed\n", failed_cases, total_cases);
    return 1;
  }

  for (i = 0; i < NCKSUM; i++) {
    run_cksum_vector(&cksum_vectors[i]);
  }
  run_cksum_null();

  run_get4_checks();

  for (i = 0; i < NDEC; i++) {
    run_dec_case(&dec_cases[i]);
  }

  if (failed_cases != 0) {
    printf("wal: %d of %d cases failed\n", failed_cases, total_cases);
    return 1;
  }
  printf("wal: %d cases passed\n", total_cases);
  return 0;
}
