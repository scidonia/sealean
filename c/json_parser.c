#include "json_parser.h"

uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap) {
  uint64_t i = 0;
  if (n > JSON_MAX_INPUT) { tape[0] = 2; tape[1] = 0; return 2; }
  while (i < n && (data[i] == 32 || data[i] == 9 || data[i] == 10 || data[i] == 13)) { i = i + 1; }
  if (i + 4 <= n && data[i] == 110 && data[i+1] == 117 && data[i+2] == 108 && data[i+3] == 108) {
    if (cap < 3) { tape[0] = 4; tape[1] = 0; return 4; }
    tape[0] = 0; tape[1] = 0; tape[2] = 6 + i * 16 + (i + 4) * 17179869184; return 0;
  }
  tape[0] = 1; tape[1] = 0; return 1;
}
