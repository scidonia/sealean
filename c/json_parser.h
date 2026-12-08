#ifndef SEALEAN_C_JSON_PARSER_H
#define SEALEAN_C_JSON_PARSER_H

#include <stdint.h>

#define JSON_MAX_DEPTH ((uint64_t)8)
#define JSON_STATUS_OK ((uint64_t)0)
#define JSON_STATUS_INVALID ((uint64_t)1)
#define JSON_STATUS_INPUT_TOO_LONG ((uint64_t)2)
#define JSON_STATUS_DEPTH_EXCEEDED ((uint64_t)3)
#define JSON_STATUS_OUT_OF_CAPACITY ((uint64_t)4)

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

#endif
