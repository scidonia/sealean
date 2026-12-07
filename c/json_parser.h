#ifndef SEALEAN_C_JSON_PARSER_H
#define SEALEAN_C_JSON_PARSER_H

#include <stdint.h>

#define JSON_MAX_DEPTH ((uint64_t)8)
#define JSON_MAX_TOKENS ((uint64_t)8)
#define JSON_STATUS_OK ((uint64_t)0)
#define JSON_STATUS_INVALID ((uint64_t)1)
#define JSON_STATUS_INPUT_TOO_LONG ((uint64_t)2)
#define JSON_STATUS_DEPTH_EXCEEDED ((uint64_t)3)
#define JSON_STATUS_OUT_OF_CAPACITY ((uint64_t)4)

/* ABI revision 1: the whole tape region [tape, tape + cap) is disjoint from
   the input [data, data + n), including both header words. tape[0] is the
   status code; on success tape[1] is the committed record count, and on
   refusal tape[1] is the refusal offset (zero here). The caller decodes
   exactly tape[1] records from tape + 2. */
uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap);

#endif
