/* ABI smoke harness for the shipped C JSON parser.
 *
 * Built against the pinned c/json_parser.c and c/json_parser.h, it calls the
 * exported json_parse entry and checks ten fixed cases: the returned status,
 * both header words, the committed record prefix, input preservation, and
 * sentinels in the four words before the tape and the four words after its
 * last admitted word. Expected values are written as decimal literals rather
 * than derived from the parser's packing expression, so a change to that
 * expression cannot agree with its own expectation.
 *
 * Exit status: 0 when every assertion passes, 1 otherwise.
 */

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "json_parser.h"

#define SENTINEL UINT64_C(0xA5A5A5A5A5A5A5A5)
#define GUARD_WORDS 4u
#define MAX_INPUT 19u
#define MAX_CAP 22u
#define TAPE_WORDS (GUARD_WORDS + MAX_CAP + GUARD_WORDS)

struct abi_case {
  const char *name;
  const uint8_t *input;
  size_t len;
  uint64_t cap;
  uint64_t status;
  uint64_t word0;
  uint64_t word1;
  size_t nrec;
  const uint64_t *rec;
};

static const uint8_t input_valid_null[] = "null";
static const uint8_t input_valid_array[] = "[1,2]";
static const uint8_t input_valid_object[] = "{\"a\":true}";
static const uint8_t input_valid_depth8[] = "[[[[[[[[0]]]]]]]]";
static const uint8_t input_exact_capacity[] = "[1]";
static const uint8_t input_insufficient_capacity[] = "[1,2]";
static const uint8_t input_malformed_syntax[] = "[1,]";
static const uint8_t input_invalid_utf8[] = {0x22u, 0xFFu, 0x22u};
static const uint8_t input_empty[] = "";
static const uint8_t input_depth9[] = "[[[[[[[[[0]]]]]]]]]";

static const uint64_t rec_valid_null[] = {
    UINT64_C(68719476742), /* null: kind 6, start 0, stop 4 */
};

static const uint64_t rec_valid_array[] = {
    UINT64_C(17179869184), /* [ : kind 0, start 0, stop 1 */
    UINT64_C(34359738393), /* 1 : kind 9, start 1, stop 2 */
    UINT64_C(51539607588), /* , : kind 4, start 2, stop 3 */
    UINT64_C(68719476793), /* 2 : kind 9, start 3, stop 4 */
    UINT64_C(85899345985), /* ] : kind 1, start 4, stop 5 */
};

static const uint64_t rec_valid_object[] = {
    UINT64_C(17179869186),  /* {    : kind 2, start 0, stop 1 */
    UINT64_C(68719476762),  /* "a"  : kind 10, start 1, stop 4 */
    UINT64_C(85899345989),  /* :    : kind 5, start 4, stop 5 */
    UINT64_C(154618822743), /* true : kind 7, start 5, stop 9 */
    UINT64_C(171798691987), /* }    : kind 3, start 9, stop 10 */
};

static const uint64_t rec_valid_depth8[] = {
    UINT64_C(17179869184),  /* [ : kind 0, start 0, stop 1 */
    UINT64_C(34359738384),  /* [ : kind 0, start 1, stop 2 */
    UINT64_C(51539607584),  /* [ : kind 0, start 2, stop 3 */
    UINT64_C(68719476784),  /* [ : kind 0, start 3, stop 4 */
    UINT64_C(85899345984),  /* [ : kind 0, start 4, stop 5 */
    UINT64_C(103079215184), /* [ : kind 0, start 5, stop 6 */
    UINT64_C(120259084384), /* [ : kind 0, start 6, stop 7 */
    UINT64_C(137438953584), /* [ : kind 0, start 7, stop 8 */
    UINT64_C(154618822793), /* 0 : kind 9, start 8, stop 9 */
    UINT64_C(171798691985), /* ] : kind 1, start 9, stop 10 */
    UINT64_C(188978561185), /* ] : kind 1, start 10, stop 11 */
    UINT64_C(206158430385), /* ] : kind 1, start 11, stop 12 */
    UINT64_C(223338299585), /* ] : kind 1, start 12, stop 13 */
    UINT64_C(240518168785), /* ] : kind 1, start 13, stop 14 */
    UINT64_C(257698037985), /* ] : kind 1, start 14, stop 15 */
    UINT64_C(274877907185), /* ] : kind 1, start 15, stop 16 */
    UINT64_C(292057776385), /* ] : kind 1, start 16, stop 17 */
};

static const uint64_t rec_exact_capacity[] = {
    UINT64_C(17179869184), /* [ : kind 0, start 0, stop 1 */
    UINT64_C(34359738393), /* 1 : kind 9, start 1, stop 2 */
    UINT64_C(51539607585), /* ] : kind 1, start 2, stop 3 */
};

static const struct abi_case cases[] = {
    {"valid-null", input_valid_null, 4, UINT64_C(4), UINT64_C(0),
     UINT64_C(0), UINT64_C(1), 1, rec_valid_null},
    {"valid-array", input_valid_array, 5, UINT64_C(8), UINT64_C(0),
     UINT64_C(0), UINT64_C(5), 5, rec_valid_array},
    {"valid-object", input_valid_object, 10, UINT64_C(8), UINT64_C(0),
     UINT64_C(0), UINT64_C(5), 5, rec_valid_object},
    {"valid-depth-8", input_valid_depth8, 17, UINT64_C(20), UINT64_C(0),
     UINT64_C(0), UINT64_C(17), 17, rec_valid_depth8},
    {"exact-capacity", input_exact_capacity, 3, UINT64_C(5), UINT64_C(0),
     UINT64_C(0), UINT64_C(3), 3, rec_exact_capacity},
    {"insufficient-capacity", input_insufficient_capacity, 5, UINT64_C(4),
     UINT64_C(4), UINT64_C(4), UINT64_C(0), 0, NULL},
    {"malformed-syntax", input_malformed_syntax, 4, UINT64_C(6),
     UINT64_C(1), UINT64_C(1), UINT64_C(0), 0, NULL},
    {"invalid-utf8", input_invalid_utf8, 3, UINT64_C(4), UINT64_C(1),
     UINT64_C(1), UINT64_C(0), 0, NULL},
    {"empty-input", input_empty, 0, UINT64_C(2), UINT64_C(1), UINT64_C(1),
     UINT64_C(0), 0, NULL},
    {"depth-9", input_depth9, 19, UINT64_C(22), UINT64_C(3), UINT64_C(3),
     UINT64_C(0), 0, NULL},
};

static void fail_num(const char *name, const char *label, uint64_t expected,
                     uint64_t got) {
  printf("abi: FAIL %s: %s expected %" PRIu64 " got %" PRIu64 "\n", name,
         label, expected, got);
}

static void fail_plain(const char *name, const char *label) {
  printf("abi: FAIL %s: %s\n", name, label);
}

int main(void) {
  int failed = 0;
  uint64_t buf[TAPE_WORDS];
  uint64_t *tape = buf + GUARD_WORDS;
  uint8_t input[MAX_INPUT];
  uint8_t copy[MAX_INPUT];
  size_t ci;

  for (ci = 0; ci < sizeof cases / sizeof cases[0]; ci++) {
    const struct abi_case *c = &cases[ci];
    int case_failed = 0;
    size_t i;
    uint64_t got;

    for (i = 0; i < TAPE_WORDS; i++) {
      buf[i] = SENTINEL;
    }
    memcpy(input, c->input, c->len);
    memcpy(copy, input, c->len);

    got = json_parse(input, (uint64_t)c->len, tape, c->cap);

    if (got != c->status) {
      fail_num(c->name, "status", c->status, got);
      case_failed = 1;
    }
    if (tape[0] != c->word0) {
      fail_num(c->name, "header[0]", c->word0, tape[0]);
      case_failed = 1;
    }
    if (tape[1] != c->word1) {
      fail_num(c->name, "header[1]", c->word1, tape[1]);
      case_failed = 1;
    }
    if (memcmp(input, copy, c->len) != 0) {
      fail_plain(c->name, "input-preserved");
      case_failed = 1;
    }

    {
      int guard_bad = 0;
      for (i = 0; i < GUARD_WORDS; i++) {
        if (buf[i] != SENTINEL) {
          guard_bad = 1;
        }
      }
      if (guard_bad) {
        fail_plain(c->name, "guard-before");
        case_failed = 1;
      }
    }
    {
      int guard_bad = 0;
      for (i = 0; i < GUARD_WORDS; i++) {
        if (tape[c->cap + i] != SENTINEL) {
          guard_bad = 1;
        }
      }
      if (guard_bad) {
        fail_plain(c->name, "guard-after");
        case_failed = 1;
      }
    }

    /* Only the success case commits records; a refusal may have written
       record words that the ABI does not commit, so they are not checked. */
    if (c->status == 0) {
      if (c->nrec > (size_t)(c->cap - 2)) {
        fail_num(c->name, "record-count", c->cap - 2, (uint64_t)c->nrec);
        case_failed = 1;
      }
      for (i = 0; i < c->nrec; i++) {
        if (tape[2 + i] != c->rec[i]) {
          printf("abi: FAIL %s: record[%zu] expected %" PRIu64
                 " got %" PRIu64 "\n",
                 c->name, i, c->rec[i], tape[2 + i]);
          case_failed = 1;
        }
      }
      {
        int tail_bad = 0;
        for (i = 2 + c->nrec; i < (size_t)c->cap; i++) {
          if (tape[i] != SENTINEL) {
            tail_bad = 1;
          }
        }
        if (tail_bad) {
          fail_plain(c->name, "tail-uncommitted");
          case_failed = 1;
        }
      }
    }

    if (case_failed) {
      failed = 1;
    } else {
      printf("abi: PASS %s\n", c->name);
    }
  }

  return failed;
}
