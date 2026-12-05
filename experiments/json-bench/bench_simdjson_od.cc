#define _POSIX_C_SOURCE 200809L
#include "simdjson.h"
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <string_view>
#include <ctime>
using namespace simdjson;
static inline void mix(uint64_t &h, const void *p, size_t n) {
    const unsigned char *b = (const unsigned char *)p;
    for (size_t i = 0; i < n; i++) { h ^= b[i]; h *= 1099511628211ULL; }
}
static void walk(ondemand::value v, uint64_t &h) {
    switch (v.type()) {
    case ondemand::json_type::array: {
        ondemand::array a = v.get_array();
        for (auto e : a) walk(e.value(), h);
        break;
    }
    case ondemand::json_type::object: {
        ondemand::object o = v.get_object();
        for (auto f : o) {
            std::string_view k = f.unescaped_key();
            mix(h, k.data(), k.size());
            walk(f.value(), h);
        }
        break;
    }
    case ondemand::json_type::string: {
        std::string_view s = v.get_string();
        mix(h, s.data(), s.size());
        break;
    }
    case ondemand::json_type::number: {
        std::string_view s = v.raw_json_token();
        mix(h, s.data(), s.size());
        break;
    }
    case ondemand::json_type::boolean: { bool b = v.get_bool(); mix(h, &b, sizeof b); break; }
    case ondemand::json_type::null: { uint8_t z = 0; mix(h, &z, 1); break; }
    default: { uint8_t z = 0; mix(h, &z, 1); break; }
    }
}
static double now_ns(void) { timespec t; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec; }
int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s file [reps]\n", argv[0]); return 2; }
    int reps = argc > 2 ? atoi(argv[2]) : 31;
    padded_string json = padded_string::load(argv[1]);
    ondemand::parser parser;
    uint64_t acc = 0;
    { auto doc = parser.iterate(json); walk(doc.get_value(), acc); }
    double t0 = now_ns();
    for (int r = 0; r < reps; r++) {
        uint64_t h = 1469598103934665603ULL;
        auto doc = parser.iterate(json);
        walk(doc.get_value(), h);
        acc ^= h;
    }
    double t1 = now_ns();
    printf("simdjson-od digest=%016llx ns/call=%.1f\n",
           (unsigned long long)acc, (t1 - t0) / reps);
    return 0;
}
