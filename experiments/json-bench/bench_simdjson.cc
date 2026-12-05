#define _POSIX_C_SOURCE 200809L
#include "simdjson.h"
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <string>
#include <string_view>
#include <vector>
#include <ctime>
using namespace simdjson;
static inline void mix(uint64_t &h, const void *p, size_t n) {
    const unsigned char *b = (const unsigned char *)p;
    for (size_t i = 0; i < n; i++) { h ^= b[i]; h *= 1099511628211ULL; }
}
static void walk(dom::element e, uint64_t &h) {
    switch (e.type()) {
    case dom::element_type::ARRAY:
        for (dom::element x : e.get_array()) walk(x, h);
        break;
    case dom::element_type::OBJECT:
        for (auto f : e.get_object()) {
            std::string_view k = f.key;
            mix(h, k.data(), k.size());
            walk(f.value, h);
        }
        break;
    case dom::element_type::STRING: {
        std::string_view s = e.get_string();
        mix(h, s.data(), s.size());
        break;
    }
    case dom::element_type::INT64: { int64_t v = e.get_int64(); mix(h, &v, sizeof v); break; }
    case dom::element_type::UINT64: { uint64_t v = e.get_uint64(); mix(h, &v, sizeof v); break; }
    case dom::element_type::DOUBLE: { double v = e.get_double(); mix(h, &v, sizeof v); break; }
    case dom::element_type::BOOL: { bool v = e.get_bool(); mix(h, &v, sizeof v); break; }
    default: { uint8_t z = 0; mix(h, &z, 1); break; }
    }
}
static double now_ns(void) { timespec t; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec; }
int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s file [reps]\n", argv[0]); return 2; }
    int reps = argc > 2 ? atoi(argv[2]) : 31;
    padded_string json = padded_string::load(argv[1]);
    dom::parser parser;
    uint64_t acc = 0;
    { dom::element e = parser.parse(json); walk(e, acc); }
    double t0 = now_ns();
    for (int r = 0; r < reps; r++) {
        uint64_t h = 1469598103934665603ULL;
        dom::element e = parser.parse(json);
        walk(e, h);
        acc ^= h;
    }
    double t1 = now_ns();
    printf("simdjson digest=%016llx ns/call=%.1f\n",
           (unsigned long long)acc, (t1 - t0) / reps);
    return 0;
}
