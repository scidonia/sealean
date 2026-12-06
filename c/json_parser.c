#include "json_parser.h"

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
  uint64_t value = 0;
  uint64_t over = 0;
  while (i < n && 48 <= data[i] && data[i] <= 57) {
    over = over || value > 1844674407370955161 || (value == 1844674407370955161 && ((uint64_t)data[i] - 48) > 5);
    value = value * 10 + ((uint64_t)data[i] - 48);
    i = i + 1;
  }
  return i * (1 - over);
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

uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap) {
  uint64_t i = 0;
  uint64_t j = 0;
  uint64_t kind = 0;
  if (n > JSON_MAX_INPUT) { tape[0] = 2; tape[1] = 0; return 2; }
  while (i < n && (data[i] == 32 || data[i] == 9 || data[i] == 10 || data[i] == 13)) { i = i + 1; }
  if (i + 4 <= n && data[i] == 110 && data[i+1] == 117 && data[i+2] == 108 && data[i+3] == 108) {
    if (cap < 3) { tape[0] = 4; tape[1] = 0; return 4; }
    tape[0] = 0; tape[1] = 0; tape[2] = 6 + i * 16 + (i + 4) * 17179869184; return 0;
  }
  if (i < n && data[i] == 34) {
    j = scan_string(data, i, n);
    if (j != 0) {
      if (cap < 3) { tape[0] = 4; tape[1] = 0; return 4; }
      tape[0] = 0; tape[1] = 0; tape[2] = 10 + i * 16 + j * 17179869184; return 0;
    }
  }
  if (i < n && (data[i] == 45 || (48 <= data[i] && data[i] <= 57))) {
    j = rfc_number(data, i, n);
    if (j != 0) {
      if (cap < 3) { tape[0] = 4; tape[1] = 0; return 4; }
      tape[0] = 0; tape[1] = 0; tape[2] = 9 + i * 16 + j * 17179869184; return 0;
    }
  }
  if (i < n && (data[i] == 116 || data[i] == 102)) {
    j = literal(data, i, n);
    if (j != 0) {
      kind = 7;
      if (data[i] == 102) { kind = 8; }
      if (cap < 3) { tape[0] = 4; tape[1] = 0; return 4; }
      tape[0] = 0; tape[1] = 0; tape[2] = kind + i * 16 + j * 17179869184; return 0;
    }
  }
  tape[0] = 1; tape[1] = 0; return 1;
}
