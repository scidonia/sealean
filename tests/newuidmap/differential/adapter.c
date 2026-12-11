/*
 * SPDX-License-Identifier: BSD-3-Clause
 *
 * Unprivileged observation adapter for the newuidmap conversion and
 * formatting fixtures.  It is compiled against a supplied shadow-utils tree
 * and calls that tree's own conversion and formatting code instead of a copy
 * of it.
 *
 * What the supplied tree's provenance covers, and what it does not:
 *   - lib/atoi/strtoi/strtoi.c, strtou.c and strtou_noneg.c, with the shadow
 *     headers they include, are members of the pin closure, so the manifest
 *     and the pin check verify their bytes.
 *   - The "%lu %lu %lu\n" format, the buffer extent and the three a2i call
 *     sites are checked against lib/idmapping.c at run time by the harness.
 *   - lib/string/sprintf/seprintf.c and stprintf.c are not closure members;
 *     only their headers are in the manifest.  The formatting rows therefore
 *     describe the supplied tree's seprintf behaviour, not a digest-pinned
 *     implementation, and a different supplied tree can change them.
 *
 * Transcription anchors in lib/idmapping.c:
 *   :56-80   the upper/lower/count a2i calls and their bounds
 *   :85-93   the ULONG_DIGITS derivation
 *   :192-207 the bufsize extent and the seprintf loop
 *   :216-222 the length handed to write_full (pos - buf)
 *
 * Invocations:
 *   adapter profile      profile<TAB><bits of unsigned long>
 *   adapter conv FILE    conv<TAB>case<TAB>status<TAB>upper<TAB>lower<TAB>
 *                        count<TAB>field
 *   adapter fmt FILE     fmt<TAB>case<TAB>hex<TAB>bufsize
 *
 * The adapter never writes a mapping, opens procfs, needs privilege or
 * reaches the network.
 */

#include "config.h"

#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "atoi/a2i.h"
#include "idmapping.h"
#include "sizeof.h"
#include "string/sprintf/seprintf.h"

#define ULONG_DIGITS (((WIDTHOF(unsigned long) + 9) / 10) * 3)

#define TAB '\t'

struct fmt_row {
	char *id;
	unsigned long upper;
	unsigned long lower;
	unsigned long count;
};

/*
 * Split LINE in place on tabs.  At most MAX fields are stored; more fields
 * than that is a malformed row and returns -1.
 */
static int
split_tabs(char *line, char *fields[], int max)
{
	char *p = line;

	for (int n = 0; ; n++) {
		char *tab;

		if (n == max)
			return -1;
		fields[n] = p;
		tab = strchr(p, '\t');
		if (tab == NULL)
			return n + 1;
		*tab = '\0';
		p = tab + 1;
	}
}

static void
strip_newline(char *line)
{
	size_t len = strlen(line);

	while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r'))
		line[--len] = '\0';
}

static int
cmd_conv(const char *path)
{
	FILE *f;
	char *line = NULL;
	size_t cap = 0;
	ssize_t len;
	int first = 1;

	f = fopen(path, "r");
	if (f == NULL) {
		fprintf(stderr, "adapter: cannot read %s: %s\n", path,
		    strerror(errno));
		return EXIT_FAILURE;
	}

	while ((len = getline(&line, &cap, f)) != -1) {
		char *fields[4];
		struct map_range m = {0};
		const char *field = NULL;
		int n;

		strip_newline(line);
		n = split_tabs(line, fields, 4);
		if (first) {
			first = 0;
			if (n == 4 && strcmp(fields[0], "case") == 0)
				continue;
		}
		if (n != 4) {
			fprintf(stderr, "adapter: %s: malformed row: %s\n",
			    path, line);
			free(line);
			fclose(f);
			return EXIT_FAILURE;
		}

		/* Mirrors get_map_ranges: upper, then lower, then count. */
		if (a2i(unsigned long, &m.upper, fields[1], NULL, 0, 0,
		    UINT_MAX - 1) == -1) {
			field = "upper";
		} else if (a2i(unsigned long, &m.lower, fields[2], NULL, 0, 0,
		    UINT_MAX - 1) == -1) {
			field = "lower";
		} else if (a2i(unsigned long, &m.count, fields[3], NULL, 0, 1,
		    UINT_MAX - MAX(m.lower, m.upper)) == -1) {
			field = "count";
		}

		if (field != NULL) {
			printf("conv\t%s\terr\t-\t-\t-\t%s\n", fields[0], field);
		} else {
			printf("conv\t%s\tok\t%lu\t%lu\t%lu\t-\n", fields[0],
			    m.upper, m.lower, m.count);
		}
	}

	free(line);
	fclose(f);
	return EXIT_SUCCESS;
}

static void
free_rows(struct fmt_row *rows, size_t count)
{
	for (size_t i = 0; i < count; i++)
		free(rows[i].id);
	free(rows);
}

static int
parse_ulong(const char *s, unsigned long *out)
{
	char *end;
	unsigned long v;

	if (s[0] == '\0')
		return -1;
	errno = 0;
	v = strtoul(s, &end, 10);
	if (errno == ERANGE)
		return -1;
	if (end == s || *end != '\0')
		return -1;
	*out = v;
	return 0;
}

static int
cmd_fmt(const char *path)
{
	FILE *f;
	char *line = NULL;
	size_t cap = 0;
	ssize_t len;
	int first = 1;
	struct fmt_row *rows = NULL;
	size_t count = 0, alloc = 0;

	f = fopen(path, "r");
	if (f == NULL) {
		fprintf(stderr, "adapter: cannot read %s: %s\n", path,
		    strerror(errno));
		return EXIT_FAILURE;
	}

	while ((len = getline(&line, &cap, f)) != -1) {
		char *fields[4];
		struct fmt_row row;
		int n;

		strip_newline(line);
		n = split_tabs(line, fields, 4);
		if (first) {
			first = 0;
			if (n == 4 && strcmp(fields[0], "case") == 0)
				continue;
		}
		if (n != 4 || fields[0][0] == '\0') {
			fprintf(stderr, "adapter: %s: malformed row: %s\n",
			    path, line);
			goto bad;
		}
		if (parse_ulong(fields[1], &row.upper) == -1 ||
		    parse_ulong(fields[2], &row.lower) == -1 ||
		    parse_ulong(fields[3], &row.count) == -1) {
			fprintf(stderr, "adapter: %s: case %s: value does not "
			    "parse as unsigned long\n", path, fields[0]);
			goto bad;
		}
		row.id = strdup(fields[0]);
		if (row.id == NULL)
			goto bad;
		if (count == alloc) {
			struct fmt_row *grown;
			size_t next = alloc == 0 ? 8 : alloc * 2;

			grown = realloc(rows, next * sizeof(*rows));
			if (grown == NULL) {
				free(row.id);
				goto bad;
			}
			rows = grown;
			alloc = next;
		}
		rows[count++] = row;
	}

	for (size_t i = 0; i < count; ) {
		size_t j = i + 1;
		size_t bufsize;
		char *buf, *pos;
		const char *end;

		while (j < count && strcmp(rows[j].id, rows[i].id) == 0)
			j++;

		bufsize = (ULONG_DIGITS + 1) * 3 * (j - i) + 1;
		buf = malloc(bufsize);
		if (buf == NULL)
			goto bad;
		pos = buf;
		end = buf + bufsize;
		for (size_t k = i; k < j; k++) {
			pos = seprintf(pos, end, "%lu %lu %lu\n",
			    rows[k].upper, rows[k].lower, rows[k].count);
			if (pos == NULL || pos == end) {
				fprintf(stderr, "adapter: seprintf failed\n");
				free(buf);
				goto bad;
			}
		}
		printf("fmt\t%s\t", rows[i].id);
		for (char *p = buf; p < pos; p++)
			printf("%02x", (unsigned char)*p);
		printf("\t%zu\n", bufsize);
		free(buf);
		i = j;
	}

	free(line);
	fclose(f);
	free_rows(rows, count);
	return EXIT_SUCCESS;

bad:
	free(line);
	fclose(f);
	free_rows(rows, count);
	return EXIT_FAILURE;
}

int
main(int argc, char **argv)
{
	if (argc == 2 && strcmp(argv[1], "profile") == 0) {
		printf("profile\t%zu\n", (size_t)WIDTHOF(unsigned long));
		return EXIT_SUCCESS;
	}
	if (argc == 3 && strcmp(argv[1], "conv") == 0)
		return cmd_conv(argv[2]);
	if (argc == 3 && strcmp(argv[1], "fmt") == 0)
		return cmd_fmt(argv[2]);

	fprintf(stderr, "usage: adapter profile | adapter conv FILE | "
	    "adapter fmt FILE\n");
	return 2;
}
