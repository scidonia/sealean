/*
 * Reference-vs-C differential harness for the newuidmap conversion rows.
 *
 * Reads the shared row table (`rows.tsv`), decodes each row's hex bytes into a
 * NUL-terminated string, and runs the pinned chain through exactly
 *
 *     a2i(unsigned long, &v, s, NULL, 0, lo, hi)
 *
 * whose expansion is the `strtou_noneg`/`strtou_` path in the pinned tree. The
 * conversion itself is never reimplemented here; `differential.sh` compiles
 * this file against the pinned headers and the three `extern inline` helper
 * translation units.
 *
 * Output is one line per row, matching `Rows.lean`:
 *
 *     <hex bytes of the input>\t<value>\t<status>
 *
 * where `hex` is two lowercase hexadecimal digits per byte (or `-` when the
 * input is empty) and `status` is `ok`, `range`, `canceled` or `notsup`.
 *
 * A row is rejected deterministically (diagnostic on stderr, exit status 2)
 * when a field is overlong, the hex field is empty/odd/non-hex, a decoded byte
 * is NUL (not representable in the C string the harness builds), or a bound is
 * not a decimal `unsigned long`. The table is read in the "C" locale; the
 * harness never calls `setlocale`.
 */

#include "config.h"

#include <errno.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>

#include "atoi/a2i.h"

#define MAX_LINE   (1 << 16)
#define MAX_BYTES  4096
#define MAX_HEX    (2 * MAX_BYTES)
#define MAX_FIELD  20

static void
die(const char *what, const char *row)
{
	fprintf(stderr, "harness: %s: %s\n", what, row);
	exit(2);
}

static int
hexval(int c)
{
	if (c >= '0' && c <= '9')
		return c - '0';
	if (c >= 'a' && c <= 'f')
		return c - 'a' + 10;
	if (c >= 'A' && c <= 'F')
		return c - 'A' + 10;
	return -1;
}

static unsigned long
parse_bound(const char *s, const char *row)
{
	unsigned long  v;

	if (*s == '\0')
		die("empty bound", row);
	v = 0;
	for (; *s != '\0'; s++) {
		unsigned  d;

		if (*s < '0' || *s > '9')
			die("malformed decimal bound", row);
		d = (unsigned) (*s - '0');
		if (v > (ULONG_MAX - d) / 10)
			die("decimal bound overflows unsigned long", row);
		v = v * 10 + d;
	}
	return v;
}

int
main(int argc, char **argv)
{
	FILE   *f;
	char   *line;
	size_t  cap;
	ssize_t len;
	char    buf[MAX_BYTES + 1];

	if (argc != 2) {
		fprintf(stderr, "usage: harness <rows.tsv>\n");
		return 2;
	}
	f = fopen(argv[1], "r");
	if (f == NULL) {
		perror("harness: fopen");
		return 2;
	}
	line = NULL;
	cap = 0;
	while ((len = getline(&line, &cap, f)) != -1) {
		char  *fields[3];
		int    nf;
		char  *p;
		size_t hexlen, nbytes, i;

		while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r'))
			line[--len] = '\0';
		if (len == 0)
			continue;
		if (len > MAX_LINE)
			die("line too long", line);
		if (line[0] == '#')
			continue;
		{
			int  blank;

			blank = 1;
			for (p = line; *p != '\0'; p++) {
				if (*p != ' ' && *p != '\t' && *p != '\r') {
					blank = 0;
					break;
				}
			}
			if (blank)
				continue;
		}

		nf = 0;
		fields[nf++] = line;
		for (p = line; *p != '\0'; p++) {
			if (*p != '\t')
				continue;
			if (nf == 3)
				die("more than three fields", line);
			*p = '\0';
			fields[nf++] = p + 1;
		}
		if (nf != 3)
			die("expected three fields", line);

		if (strlen(fields[1]) > MAX_FIELD ||
		    strlen(fields[2]) > MAX_FIELD)
			die("bound field too long", line);

		hexlen = strlen(fields[0]);
		if (strcmp(fields[0], "-") == 0) {
			nbytes = 0;
		} else {
			if (hexlen == 0)
				die("empty hex field", line);
			if (hexlen > MAX_HEX)
				die("hex field too long", line);
			if (hexlen % 2 != 0)
				die("odd-length hex field", line);
			nbytes = hexlen / 2;
			for (i = 0; i < nbytes; i++) {
				int       hi, lo;
				unsigned  byte;

				hi = hexval((unsigned char) fields[0][2 * i]);
				lo = hexval((unsigned char) fields[0][2 * i + 1]);
				if (hi < 0 || lo < 0)
					die("non-hex digit", line);
				byte = (unsigned) (hi * 16 + lo);
				if (byte == 0)
					die("NUL byte is not representable", line);
				buf[i] = (char) byte;
			}
		}
		buf[nbytes] = '\0';

		{
			unsigned long  lo, hi, v;
			int            ret;
			const char    *status;

			lo = parse_bound(fields[1], line);
			hi = parse_bound(fields[2], line);

			v = 0;
			errno = 0;
#ifdef CONV_NO_NEG_BYPASS
			/* Self-check mutant: bypass the `strtou_noneg`
			 * negative intercept and call the unsigned helper
			 * directly, setting errno and the int return exactly as
			 * the `a2i` macro does. */
			{
				char  *end;
				int    status_code;

				end = NULL;
				status_code = 0;
				v = (unsigned long) strtou_(buf, &end, 0,
				    (uintmax_t) lo, (uintmax_t) hi,
				    &status_code);
				if (status_code != 0)
					errno = status_code;
				ret = (status_code != 0) ? -1 : 0;
			}
#else
			ret = a2i(unsigned long, &v, buf, NULL, 0, lo, hi);
#endif
			if (ret == 0) {
				status = "ok";
			} else if (errno == ERANGE) {
				status = "range";
			} else if (errno == ECANCELED) {
				status = "canceled";
			} else if (errno == ENOTSUP) {
				status = "notsup";
			} else {
				fprintf(stderr,
				    "harness: unmapped errno %d\n", errno);
				return 2;
			}

			if (nbytes == 0) {
				fputc('-', stdout);
			} else {
				for (i = 0; i < nbytes; i++)
					printf("%02x",
					    (unsigned) (unsigned char) buf[i]);
			}
			printf("\t%lu\t%s\n", v, status);
		}
	}
	free(line);
	fclose(f);
	return 0;
}
