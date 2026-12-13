# 1 "admitted/admitted.c"

typedef unsigned char uint8_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;
typedef signed int int32_t;
typedef signed long long int64_t;

void sink(uint64_t n) { }

uint64_t id(uint64_t n) { return n; }

uint64_t f(uint64_t *a, uint64_t n) {
  uint64_t x;
  uint64_t *p = &a[1];
  uint32_t u = 255;
  int32_t i = -1;
  uint8_t b = 0;
  long l = 2;
  x = 0;
  x += u;
  x = a[i];
  a[i] = n;
  x = (uint64_t) i;
  x = +n;
  x = -l;
  x = !b;
  x = n << 1;
  x = n >> 1;
  x = n * l;
  x = n / 2;
  x = n % 3;
  x = n + 1;
  x = n - 1;
  x = n & u;
  x = n ^ u;
  x = n | u;
  x = n && b;
  x = n || b;
  x = n < 3;
  x = n > 3;
  x = n <= 3;
  x = n >= 3;
  x = n == 3;
  x = n != 3;
  x = n ? 1 : 2;
  if (n > 0) { x = 1; } else { x = 2; }
  while (i < 10) { i = i + 1; }
  do { i = i - 1; } while (i > 0);
  x = id(n);
  sink(n);
  return x;
}

uint64_t chars(uint64_t n) {
  uint64_t x = 0;
  x = x + 'A';
  x = x + '\n';
  x = x + '\0';
  x = x + '\\';
  x = x + '\'';
  x = x + '+';
  x = x + '0';
  return x;
}
