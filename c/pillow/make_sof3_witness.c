/*
 * Emit, classify and verify the 1200x1100 8-bit grayscale lossless-Huffman
 * JPEG used as the SOF3 witness.
 *
 * The stream is ITU-T T.81 Annex H lossless mode, predictor 1 (Ra), with one
 * component and one DC Huffman table. The sample rows repeat the 16-byte
 * pattern "AAAABBBBCCCCDDDD", truncated to 1200 bytes; lossless coding
 * reproduces them exactly.
 *
 * Usage:
 *   make_sof3_witness --emit PATH      write the witness bytes to PATH
 *   make_sof3_witness --describe PATH  print the stream's SOF/SOS parameters
 *   make_sof3_witness --verify PATH    exit 0 iff PATH is the witness, silently
 *
 * Output is a function of the constants below only: no clock, locale,
 * random source or formatted input reaches the bytes.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define WIDTH 1200
#define HEIGHT 1100

/* Attacker-chosen sample bytes, repeated and truncated to one row. */
static const char SAMPLE_PATTERN[] = "AAAABBBBCCCCDDDD";
#define SAMPLE_PATTERN_LEN 16

#define HUFF_CODE_LEN 5
#define HUFF_SYMBOLS 17

struct buffer {
    unsigned char *data;
    size_t len;
    size_t cap;
};

static void *xmalloc(size_t n)
{
    void *p = malloc(n == 0 ? 1 : n);
    if (p == NULL) {
        fprintf(stderr, "make_sof3_witness: out of memory\n");
        exit(1);
    }
    return p;
}

static void buf_reserve(struct buffer *b, size_t extra)
{
    size_t cap;
    unsigned char *p;

    if (b->len + extra <= b->cap) {
        return;
    }
    cap = b->cap == 0 ? 65536 : b->cap;
    while (cap < b->len + extra) {
        cap *= 2;
    }
    p = realloc(b->data, cap);
    if (p == NULL) {
        fprintf(stderr, "make_sof3_witness: out of memory\n");
        exit(1);
    }
    b->data = p;
    b->cap = cap;
}

static void buf_put(struct buffer *b, unsigned char v)
{
    buf_reserve(b, 1);
    b->data[b->len++] = v;
}

static void buf_append(struct buffer *b, const unsigned char *p, size_t n)
{
    buf_reserve(b, n);
    memcpy(b->data + b->len, p, n);
    b->len += n;
}

static void buf_free(struct buffer *b)
{
    free(b->data);
    b->data = NULL;
    b->len = 0;
    b->cap = 0;
}

/* MSB-first bit writer: pad the final byte with ones and stuff 0x00 after
 * every emitted 0xFF, as T.81 B.1.1.5 requires for entropy-coded segments. */
struct bit_writer {
    struct buffer *out;
    unsigned acc;
    int n;
};

static void bw_put(struct bit_writer *bw, unsigned value, int nbits)
{
    int i;

    for (i = nbits - 1; i >= 0; i--) {
        unsigned char byte;

        bw->acc = (bw->acc << 1) | ((value >> i) & 1u);
        bw->n++;
        if (bw->n == 8) {
            byte = (unsigned char)(bw->acc & 0xFFu);
            buf_put(bw->out, byte);
            if (byte == 0xFFu) {
                buf_put(bw->out, 0x00);
            }
            bw->acc = 0;
            bw->n = 0;
        }
    }
}

static void bw_flush(struct bit_writer *bw)
{
    while (bw->n != 0) {
        bw_put(bw, 1, 1);
    }
}

static unsigned magnitude_category(int d)
{
    unsigned a = d < 0 ? (unsigned)(-(long)d) : (unsigned)d;
    unsigned c = 0;

    while (a != 0) {
        c++;
        a >>= 1;
    }
    return c;
}

static void fill_row(unsigned char *row)
{
    int x;

    for (x = 0; x < WIDTH; x++) {
        row[x] = (unsigned char)SAMPLE_PATTERN[x % SAMPLE_PATTERN_LEN];
    }
}

/* Predictor 1: the first sample of the image starts from 2^(P-1), the first
 * sample of every later row from the sample above it (Rb), and every other
 * sample from its left neighbour (Ra). Each difference is emitted as its
 * Annex H category followed by the category's extra bits. */
static void emit_entropy(struct bit_writer *bw)
{
    unsigned char *row = xmalloc((size_t)WIDTH);
    unsigned char *prev = xmalloc((size_t)WIDTH);
    int x;
    int y;

    fill_row(row);
    fill_row(prev);

    for (y = 0; y < HEIGHT; y++) {
        for (x = 0; x < WIDTH; x++) {
            int s = row[x];
            int pred;
            int d;
            unsigned ssss;

            if (y == 0 && x == 0) {
                pred = 1 << 7;
            } else if (x == 0) {
                pred = prev[0];
            } else {
                pred = row[x - 1];
            }
            d = (int)(int16_t)(uint16_t)(s - pred);
            ssss = magnitude_category(d);
            bw_put(bw, ssss, HUFF_CODE_LEN);
            if (ssss != 0) {
                unsigned mask = (1u << ssss) - 1u;
                unsigned v = d > 0 ? (unsigned)d
                                   : (unsigned)(d + (1 << ssss) - 1);

                bw_put(bw, v & mask, (int)ssss);
            }
        }
        memcpy(prev, row, (size_t)WIDTH);
    }
    free(row);
    free(prev);
}

static void put_segment(struct buffer *out, unsigned char marker,
                        const unsigned char *payload, size_t n)
{
    size_t len = n + 2;

    buf_put(out, 0xFF);
    buf_put(out, marker);
    buf_put(out, (unsigned char)((len >> 8) & 0xFF));
    buf_put(out, (unsigned char)(len & 0xFF));
    buf_append(out, payload, n);
}

static void build_witness(struct buffer *out)
{
    unsigned char dht[1 + 16 + HUFF_SYMBOLS];
    unsigned char sof[9];
    unsigned char sos[6];
    struct bit_writer bw;
    unsigned sym;

    memset(dht, 0, sizeof(dht));
    dht[0] = 0x00;                     /* class 0, table 0 */
    dht[1 + (HUFF_CODE_LEN - 1)] = HUFF_SYMBOLS;
    for (sym = 0; sym < HUFF_SYMBOLS; sym++) {
        dht[1 + 16 + sym] = (unsigned char)sym;
    }

    sof[0] = 8;                        /* precision */
    sof[1] = (unsigned char)((HEIGHT >> 8) & 0xFF);
    sof[2] = (unsigned char)(HEIGHT & 0xFF);
    sof[3] = (unsigned char)((WIDTH >> 8) & 0xFF);
    sof[4] = (unsigned char)(WIDTH & 0xFF);
    sof[5] = 1;                        /* components */
    sof[6] = 1;                        /* component identifier */
    sof[7] = 0x11;                     /* h = v = 1 */
    sof[8] = 0;                        /* quantisation table 0 */

    sos[0] = 1;                        /* components in scan */
    sos[1] = 1;                        /* component identifier */
    sos[2] = 0x00;                     /* DC table 0, AC table 0 */
    sos[3] = 1;                        /* Ss: predictor 1 */
    sos[4] = 0;                        /* Se */
    sos[5] = 0;                        /* Ah = Al = 0 */

    buf_put(out, 0xFF);
    buf_put(out, 0xD8);                /* SOI */
    put_segment(out, 0xC4, dht, sizeof(dht));
    put_segment(out, 0xC3, sof, sizeof(sof));
    put_segment(out, 0xDA, sos, sizeof(sos));

    bw.out = out;
    bw.acc = 0;
    bw.n = 0;
    emit_entropy(&bw);
    bw_flush(&bw);

    buf_put(out, 0xFF);
    buf_put(out, 0xD9);                /* EOI */
}

static int read_file(const char *path, struct buffer *b)
{
    FILE *f;
    unsigned char chunk[65536];
    size_t n;

    f = fopen(path, "rb");
    if (f == NULL) {
        fprintf(stderr, "make_sof3_witness: cannot open %s\n", path);
        return -1;
    }
    while ((n = fread(chunk, 1, sizeof(chunk), f)) > 0) {
        buf_append(b, chunk, n);
    }
    if (ferror(f)) {
        fprintf(stderr, "make_sof3_witness: cannot read %s\n", path);
        fclose(f);
        return -1;
    }
    fclose(f);
    return 0;
}

static int write_file(const char *path, const struct buffer *b)
{
    FILE *f;

    f = fopen(path, "wb");
    if (f == NULL) {
        fprintf(stderr, "make_sof3_witness: cannot create %s\n", path);
        return -1;
    }
    if (b->len != 0 && fwrite(b->data, 1, b->len, f) != b->len) {
        fprintf(stderr, "make_sof3_witness: cannot write %s\n", path);
        fclose(f);
        return -1;
    }
    if (fclose(f) != 0) {
        fprintf(stderr, "make_sof3_witness: cannot close %s\n", path);
        return -1;
    }
    return 0;
}

struct described {
    int sof_marker;
    unsigned precision;
    unsigned width;
    unsigned height;
    unsigned components;
    unsigned ss;
    unsigned se;
    int have_sof;
    int have_sos;
};

static const char *sof_name(int marker)
{
    switch (marker) {
    case 0xC0: return "SOF0";
    case 0xC1: return "SOF1";
    case 0xC2: return "SOF2";
    case 0xC3: return "SOF3";
    case 0xC5: return "SOF5";
    case 0xC6: return "SOF6";
    case 0xC7: return "SOF7";
    case 0xC9: return "SOF9";
    case 0xCA: return "SOF10";
    case 0xCB: return "SOF11";
    case 0xCD: return "SOF13";
    case 0xCE: return "SOF14";
    case 0xCF: return "SOF15";
    default: return NULL;
    }
}

/* Walk the marker segments up to the first scan. The scan's entropy-coded
 * data carries no parameters this classifier needs. */
static int describe_bytes(const struct buffer *b, struct described *d)
{
    size_t pos = 0;
    size_t len = b->len;

    memset(d, 0, sizeof(*d));
    if (len < 4 || b->data[0] != 0xFF || b->data[1] != 0xD8) {
        fprintf(stderr, "make_sof3_witness: not a JPEG stream\n");
        return -1;
    }
    pos = 2;
    while (pos + 1 < len) {
        unsigned marker;
        size_t seglen;
        const unsigned char *payload;
        size_t plen;
        const char *name;

        if (b->data[pos] != 0xFF) {
            fprintf(stderr, "make_sof3_witness: unexpected byte at offset %zu\n", pos);
            return -1;
        }
        while (pos < len && b->data[pos] == 0xFF) {
            pos++;
        }
        if (pos >= len) {
            break;
        }
        marker = b->data[pos++];
        if (marker == 0xD9) {
            break;
        }
        if (marker == 0x01 || (marker >= 0xD0 && marker <= 0xD7)) {
            continue;
        }
        if (pos + 2 > len) {
            fprintf(stderr, "make_sof3_witness: truncated segment\n");
            return -1;
        }
        seglen = ((size_t)b->data[pos] << 8) | (size_t)b->data[pos + 1];
        pos += 2;
        if (seglen < 2 || pos + seglen - 2 > len) {
            fprintf(stderr, "make_sof3_witness: invalid segment length\n");
            return -1;
        }
        payload = b->data + pos;
        plen = seglen - 2;

        if (marker == 0xDA) {
            unsigned ns;

            if (plen < 1) {
                fprintf(stderr, "make_sof3_witness: truncated SOS\n");
                return -1;
            }
            ns = payload[0];
            if (ns == 0 || plen < 1 + 2 * (size_t)ns + 3) {
                fprintf(stderr, "make_sof3_witness: invalid SOS\n");
                return -1;
            }
            d->ss = payload[1 + 2 * ns];
            d->se = payload[2 + 2 * ns];
            d->have_sos = 1;
            break;
        }
        name = sof_name((int)marker);
        if (name != NULL) {
            if (plen < 6) {
                fprintf(stderr, "make_sof3_witness: truncated SOF\n");
                return -1;
            }
            d->sof_marker = (int)marker;
            d->precision = payload[0];
            d->height = ((unsigned)payload[1] << 8) | payload[2];
            d->width = ((unsigned)payload[3] << 8) | payload[4];
            d->components = payload[5];
            d->have_sof = 1;
        }
        pos += plen;
    }
    if (!d->have_sof || !d->have_sos) {
        fprintf(stderr, "make_sof3_witness: no SOF or SOS segment\n");
        return -1;
    }
    return 0;
}

static int cmd_emit(const char *path)
{
    struct buffer out = {NULL, 0, 0};
    int rc;

    build_witness(&out);
    rc = write_file(path, &out);
    buf_free(&out);
    return rc == 0 ? 0 : 1;
}

static int cmd_verify(const char *path)
{
    struct buffer expected = {NULL, 0, 0};
    struct buffer actual = {NULL, 0, 0};
    int rc;

    build_witness(&expected);
    rc = read_file(path, &actual);
    if (rc != 0) {
        buf_free(&expected);
        buf_free(&actual);
        return 1;
    }
    rc = (actual.len == expected.len &&
          memcmp(actual.data, expected.data, expected.len) == 0) ? 0 : 1;
    buf_free(&expected);
    buf_free(&actual);
    return rc;
}

static int cmd_describe(const char *path)
{
    struct buffer data = {NULL, 0, 0};
    struct described d;
    int rc;

    rc = read_file(path, &data);
    if (rc != 0) {
        buf_free(&data);
        return 1;
    }
    rc = describe_bytes(&data, &d);
    buf_free(&data);
    if (rc != 0) {
        return 1;
    }
    printf("%s P=%u %ux%u components=%u Ss=%u Se=%u\n",
           sof_name(d.sof_marker), d.precision, d.width, d.height,
           d.components, d.ss, d.se);
    return 0;
}

static void usage(void)
{
    fprintf(stderr,
            "usage: make_sof3_witness --emit PATH\n"
            "       make_sof3_witness --describe PATH\n"
            "       make_sof3_witness --verify PATH\n");
}

int main(int argc, char **argv)
{
    if (argc != 3) {
        usage();
        return 2;
    }
    if (strcmp(argv[1], "--emit") == 0) {
        return cmd_emit(argv[2]);
    }
    if (strcmp(argv[1], "--describe") == 0) {
        return cmd_describe(argv[2]);
    }
    if (strcmp(argv[1], "--verify") == 0) {
        return cmd_verify(argv[2]);
    }
    usage();
    return 2;
}
