# 0 "repo/c/json_parser.c"
# 0 "<built-in>"
# 0 "<command-line>"
# 1 "./prefix/lib/cerberus-lib/runtime/libc/include/builtins.h" 1
// Some gcc builtins we support
[[ cerb::hidden ]] int __builtin_ffs (int x);
[[ cerb::hidden ]] int __builtin_ffsl (long x);
[[ cerb::hidden ]] int __builtin_ffsll (long long x);
[[ cerb::hidden ]] int __builtin_ctz (unsigned int x);
[[ cerb::hidden ]] int __builtin_ctzl (unsigned long x);
[[ cerb::hidden ]] int __builtin_ctzll (unsigned long long x);
[[ cerb::hidden ]] __cerbty_uint16_t __builtin_bswap16 (__cerbty_uint16_t x);
[[ cerb::hidden ]] __cerbty_uint32_t __builtin_bswap32 (__cerbty_uint32_t x);
[[ cerb::hidden ]] __cerbty_uint64_t __builtin_bswap64 (__cerbty_uint64_t x);
[[ cerb::hidden ]] void __builtin_unreachable(void);

// an optimisation hint that we can erase. FORK FIX 2026-11-20 (contract D19, tray 84): (EXP) is parenthesised; upstream's ((long)EXP) cast only the argument's first operand. ONE comment line: this header is force-included, and a line added here shifts every lexing line of every translation unit.
# 0 "<command-line>" 2
# 1 "repo/c/json_parser.c"
# 1 "repo/c/json_parser.h" 1



# 1 "prefix/lib/cerberus-lib/runtime/libc/include/stdint.h" 1



// TODO: temporarily fixing the implemetation of stdint.h




typedef signed char int8_t;
typedef signed short int16_t;
typedef signed int int32_t;
typedef signed long long int64_t;

typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;

typedef int8_t int_least8_t;
typedef int16_t int_least16_t;
typedef int32_t int_least32_t;
typedef int64_t int_least64_t;
typedef uint8_t uint_least8_t;
typedef uint16_t uint_least16_t;
typedef uint32_t uint_least32_t;
typedef uint64_t uint_least64_t;

typedef int8_t int_fast8_t;
typedef int16_t int_fast16_t;
typedef int32_t int_fast32_t;
typedef int64_t int_fast64_t;
typedef uint8_t uint_fast8_t;
typedef uint16_t uint_fast16_t;
typedef uint32_t uint_fast32_t;
typedef uint64_t uint_fast64_t;

typedef __cerbty_intptr_t intptr_t;
typedef __cerbty_uintptr_t uintptr_t;
typedef __cerbty_intmax_t intmax_t;
typedef __cerbty_uintmax_t uintmax_t;

# 1 "prefix/lib/cerberus-lib/runtime/libc/include/limits.h" 1
# 25 "prefix/lib/cerberus-lib/runtime/libc/include/limits.h"
// POSIX
# 43 "prefix/lib/cerberus-lib/runtime/libc/include/stdint.h" 2
# 59 "prefix/lib/cerberus-lib/runtime/libc/include/stdint.h"
// Limits of minimum-width integer types
# 5 "repo/c/json_parser.h" 2
# 13 "repo/c/json_parser.h"
/* ABI revision 2: cap counts 64-bit tape words, at least the two header
   words (cap >= 2), and tape is 8-byte aligned. The whole tape region
   [tape, tape + 8*cap) is disjoint from the input [data, data + n),
   including both header words. tape[0] is the status code; on success
   tape[1] is the committed record count, and on refusal tape[1] is the
   refusal offset (zero here). The caller decodes exactly tape[1] records
   from tape + 2. The input is n < 2^30 bytes and nesting is limited to
   depth 8 (JSON_MAX_DEPTH). The caller owns the tape; the entry writes
   only its two header words and at most cap - 2 record words. */
uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap);
# 2 "repo/c/json_parser.c" 2

static uint64_t scan_string(const uint8_t *p, uint64_t start, uint64_t n) {
  uint64_t i = start + 1;
  uint64_t bad = 0;
  while (i < n && bad == 0) {
    if (p[i] == 34) { bad = 2; i = i + 1; }
    else if (p[i] == 92) {
      if (i + 1 < n) {
        if (p[i+1] == 34 || p[i+1] == 92 || p[i+1] == 47 || p[i+1] == 98 ||
            p[i+1] == 102 || p[i+1] == 110 || p[i+1] == 114 || p[i+1] == 116) { i = i + 2; }
        else if (p[i+1] == 117) {
          if (i + 5 < n &&
              ((48 <= p[i+2] && p[i+2] <= 57) || (65 <= p[i+2] && p[i+2] <= 70) || (97 <= p[i+2] && p[i+2] <= 102)) &&
              ((48 <= p[i+3] && p[i+3] <= 57) || (65 <= p[i+3] && p[i+3] <= 70) || (97 <= p[i+3] && p[i+3] <= 102)) &&
              ((48 <= p[i+4] && p[i+4] <= 57) || (65 <= p[i+4] && p[i+4] <= 70) || (97 <= p[i+4] && p[i+4] <= 102)) &&
              ((48 <= p[i+5] && p[i+5] <= 57) || (65 <= p[i+5] && p[i+5] <= 70) || (97 <= p[i+5] && p[i+5] <= 102))) { i = i + 6; }
          else { bad = 1; i = 0; }
        }
        else { bad = 1; i = 0; }
      }
      else { bad = 1; i = 0; }
    }
    else if (p[i] < 32) { bad = 1; i = 0; }
    else if (p[i] < 128) { i = i + 1; }
    else if (p[i] < 194) { bad = 1; i = 0; }
    else if (p[i] < 224) {
      if (i + 1 < n && 128 <= p[i+1] && p[i+1] <= 191) { i = i + 2; }
      else { bad = 1; i = 0; }
    }
    else if (p[i] < 240) {
      if (i + 2 < n && 128 <= p[i+1] && p[i+1] <= 191 && 128 <= p[i+2] && p[i+2] <= 191 &&
          (p[i] != 224 || 160 <= p[i+1]) && (p[i] != 237 || p[i+1] <= 159)) { i = i + 3; }
      else { bad = 1; i = 0; }
    }
    else if (p[i] < 245) {
      if (i + 3 < n && 128 <= p[i+1] && p[i+1] <= 191 && 128 <= p[i+2] && p[i+2] <= 191 &&
          128 <= p[i+3] && p[i+3] <= 191 &&
          (p[i] != 240 || 144 <= p[i+1]) && (p[i] != 244 || p[i+1] <= 143)) { i = i + 4; }
      else { bad = 1; i = 0; }
    }
    else { bad = 1; i = 0; }
  }
  if (bad == 2) { return i; }
  return 0;
}

static uint64_t literal(const uint8_t *p, uint64_t i, uint64_t n) {
  uint64_t r = 0;
  if (i < n && p[i] == 110 && i + 4 <= n && p[i+1] == 117 && p[i+2] == 108 && p[i+3] == 108) { r = i + 4; }
  else if (i < n && p[i] == 116 && i + 4 <= n && p[i+1] == 114 && p[i+2] == 117 && p[i+3] == 101) { r = i + 4; }
  else if (i < n && p[i] == 102 && i + 5 <= n && p[i+1] == 97 && p[i+2] == 108 && p[i+3] == 115 && p[i+4] == 101) { r = i + 5; }
  return r;
}

static uint64_t scan_number(const uint8_t *data, uint64_t n, uint64_t i) {
  while (i < n && 48 <= data[i] && data[i] <= 57) { i = i + 1; }
  return i;
}

static uint64_t rfc_number(const uint8_t *data, uint64_t i, uint64_t n) {
  uint64_t s = i;
  uint64_t d = 0;
  uint64_t e = 0;
  if (s < n && data[s] == 45) { s = s + 1; }
  if (!(s < n && 48 <= data[s] && data[s] <= 57)) { return 0; }
  d = scan_number(data, n, s);
  if (d == 0) { return 0; }
  if (data[s] == 48 && d > s + 1) { return 0; }
  e = d;
  if (e < n && data[e] == 46) {
    if (!(e + 1 < n && 48 <= data[e+1] && data[e+1] <= 57)) { return 0; }
    d = scan_number(data, n, e + 1);
    if (d == 0) { return 0; }
    e = d;
  }
  if (e < n && (data[e] == 101 || data[e] == 69)) {
    e = e + 1;
    if (e < n && (data[e] == 43 || data[e] == 45)) { e = e + 1; }
    if (!(e < n && 48 <= data[e] && data[e] <= 57)) { return 0; }
    d = scan_number(data, n, e);
    if (d == 0) { return 0; }
    e = d;
  }
  if (e < n && data[e] != 34 && data[e] != 44 && data[e] != 58 && data[e] != 91 && data[e] != 93 &&
      data[e] != 123 && data[e] != 125 && data[e] != 32 && data[e] != 9 && data[e] != 10 && data[e] != 13) { return 0; }
  return e;
}

static uint64_t scan_token(const uint8_t *p, uint64_t i, uint64_t n) {
  uint64_t r = 0;
  if (i < n && p[i] == 91) { r = (i + 1) * 16; }
  else if (i < n && p[i] == 93) { r = (i + 1) * 16 + 1; }
  else if (i < n && p[i] == 123) { r = (i + 1) * 16 + 2; }
  else if (i < n && p[i] == 125) { r = (i + 1) * 16 + 3; }
  else if (i < n && p[i] == 44) { r = (i + 1) * 16 + 4; }
  else if (i < n && p[i] == 58) { r = (i + 1) * 16 + 5; }
  else if (i < n && p[i] == 34) {
    r = scan_string(p, i, n);
    if (r != 0) { r = r * 16 + 10; }
  }
  else if (i < n && (p[i] == 110 || p[i] == 116 || p[i] == 102)) {
    r = literal(p, i, n);
    if (r != 0 && (r == n || p[r] == 34 || p[r] == 44 || p[r] == 58 ||
        p[r] == 91 || p[r] == 93 || p[r] == 123 || p[r] == 125 ||
        p[r] == 32 || p[r] == 9 || p[r] == 10 || p[r] == 13)) {
      r = r * 16 + 6 + (p[i] != 110) * (1 + (p[i] == 102));
    } else { r = 0; }
  }
  else if (i < n && (p[i] == 45 || (48 <= p[i] && p[i] <= 57))) {
    r = rfc_number(p, i, n);
    if (r != 0) { r = r * 16 + 9; }
  }
  return r;
}

static uint64_t grammar_step(uint64_t st, uint64_t tag) {
  uint64_t r = 0;
  if (st == 0) {
    if (6 <= tag && tag <= 10) { r = 1 + 4 * 1; }
    else if (tag == 0) { r = 2 + 4 * 1 + 64 * 2; }
    else if (tag == 2) { r = 2 + 4 * 1 + 64 * 5; }
  } else if (st == 2) {
    if (6 <= tag && tag <= 10) { r = 1 + 4 * 4; }
    else if (tag == 0) { r = 2 + 4 * 4 + 64 * 2; }
    else if (tag == 2) { r = 2 + 4 * 4 + 64 * 5; }
    else if (tag == 1) { r = 3; }
  } else if (st == 3) {
    if (6 <= tag && tag <= 10) { r = 1 + 4 * 4; }
    else if (tag == 0) { r = 2 + 4 * 4 + 64 * 2; }
    else if (tag == 2) { r = 2 + 4 * 4 + 64 * 5; }
  } else if (st == 4) {
    if (tag == 4) { r = 1 + 4 * 3; }
    else if (tag == 1) { r = 3; }
  } else if (st == 5) {
    if (tag == 10) { r = 1 + 4 * 7; }
    else if (tag == 3) { r = 3; }
  } else if (st == 6) {
    if (tag == 10) { r = 1 + 4 * 7; }
  } else if (st == 7) {
    if (tag == 5) { r = 1 + 4 * 8; }
  } else if (st == 8) {
    if (6 <= tag && tag <= 10) { r = 1 + 4 * 9; }
    else if (tag == 0) { r = 2 + 4 * 9 + 64 * 2; }
    else if (tag == 2) { r = 2 + 4 * 9 + 64 * 5; }
  } else if (st == 9) {
    if (tag == 4) { r = 1 + 4 * 6; }
    else if (tag == 3) { r = 3; }
  }
  return r;
}

static uint64_t json_lex(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap) {
  uint64_t i = 0;
  uint64_t k = 0;
  uint64_t r = 0;
  while (i < n) {
    while (i < n && (data[i] == 32 || data[i] == 9 || data[i] == 10 || data[i] == 13)) { i = i + 1; }
    if (i < n) {
      r = scan_token(data, i, n);
      if (r == 0) { return k * 16 + 1; }
      if (k + 2 >= cap) { return k * 16 + 4; }
      tape[2 + k] = r % 16 + i * 16 + (r / 16) * 17179869184;
      k = k + 1;
      i = r / 16;
    }
  }
  return k * 16;
}

static uint64_t json_machine(const uint64_t *tape, uint64_t count) {
  uint64_t k = 0;
  uint64_t stk = 0;
  uint64_t sp = 1;
  uint64_t w = 0;
  while (k < count) {
    w = grammar_step(stk % 16, tape[2 + k] % 16);
    if (w == 0) { return 1; }
    if (w % 4 == 1) { stk = stk - stk % 16 + (w / 4) % 16; }
    else if (w % 4 == 2) {
      if (sp < 9) { stk = (stk - stk % 16 + (w / 4) % 16) * 16 + (w / 64) % 16; sp = sp + 1; }
      else { return 3; }
    } else { stk = stk / 16; sp = sp - 1; }
    k = k + 1;
  }
  if (sp == 1 && stk % 16 == 1) { return 0; }
  return 1;
}

/* ABI revision 2. cap counts 64-bit words, at least the two header words
   (cap >= 2), and tape is 8-byte aligned. The whole tape region
   [tape, tape + 8*cap) is disjoint from
   the input [data, data + n), both header words included: either they are
   distinct objects (the usual case) or, when they are the same object, their
   byte ranges do not intersect. The caller must not alias the input with any
   header or record word, because the entry writes both header words after
   lexing and those writes would otherwise change bytes a committed token span
   still refers to.

   Word 0 is the status code. On success word 1 is the number of committed
   record words that follow at tape + 2; on refusal word 1 is the refusal
   offset, which this policy always stores as zero. A caller decodes exactly
   word 1 record words from tape + 2, with no separate count argument. */
uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap) {
  uint64_t r = 0;
  uint64_t s = 0;
  r = json_lex(data, n, tape, cap);
  s = r % 16;
  if (s == 0) { s = json_machine(tape, r / 16); }
  tape[0] = s;
  tape[1] = s == 0 ? r / 16 : 0;
  return s;
}
