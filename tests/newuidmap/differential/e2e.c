/*
 * End-to-end observation driver for the newuidmap differential harness.
 *
 * Per case it calls the supplied tree's own get_map_ranges, computes the
 * buffer extent and formats it exactly as write_mapping does, and hands the
 * bytes to the supplied tree's own write_full; the bytes it reports are read
 * back from the pipe recipient, so they are the bytes that crossed
 * write_full.
 *
 * Transcription anchors in lib/idmapping.c:
 *   :56-80   the upper/lower/count a2i calls and their bounds
 *   :85-93   the ULONG_DIGITS derivation
 *   :192-207 the bufsize extent and the seprintf loop
 *   :216-222 the length handed to write_full (pos - buf)
 *
 * Invocations:
 *   e2e profile      profile<TAB><bits of unsigned long>
 *   e2e request FILE e2e<TAB>request<TAB>case<TAB>ok<TAB>hex<TAB>length<TAB>extent
 *                    e2e<TAB>request<TAB>case<TAB>rejected<TAB>-<TAB>-<TAB>-
 *
 * The driver never calls write_mapping: there is no procfs access, no
 * capability transition, no privilege and no network. samedev_openat is a
 * link-only extern that aborts; it is never reached. log_get_progname and
 * log_get_logfd answer the diagnostics get_map_ranges and the exit-if-null
 * allocation helper emit before they fail.
 */

#include "config.h"

#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "alloc/malloc.h"
#include "idmapping.h"
#include "sizeof.h"
#include "string/sprintf/seprintf.h"

#define ULONG_DIGITS (((WIDTHOF(unsigned long) + 9) / 10) * 3)

struct case_row {
	char *id;
	char *arg[3];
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

static void
free_rows(struct case_row *rows, size_t count)
{
	for (size_t i = 0; i < count; i++) {
		free(rows[i].id);
		free(rows[i].arg[0]);
		free(rows[i].arg[1]);
		free(rows[i].arg[2]);
	}
	free(rows);
}

static int
cmd_request(const char *path)
{
	FILE *f;
	char *line = NULL;
	size_t cap = 0;
	ssize_t len;
	int first = 1;
	struct case_row *rows = NULL;
	size_t count = 0, alloc = 0, i;

	f = fopen(path, "r");
	if (f == NULL) {
		fprintf(stderr, "e2e: cannot read %s: %s\n", path,
		    strerror(errno));
		return 2;
	}

	while ((len = getline(&line, &cap, f)) != -1) {
		char *fields[4];
		struct case_row row;
		int n;

		strip_newline(line);
		n = split_tabs(line, fields, 4);
		if (first) {
			first = 0;
			if (n == 4 && strcmp(fields[0], "case") == 0)
				continue;
		}
		if (n != 4 || fields[0][0] == '\0') {
			fprintf(stderr, "e2e: %s: malformed row: %s\n",
			    path, line);
			goto bad;
		}

		row.id = strdup(fields[0]);
		row.arg[0] = strdup(fields[1]);
		row.arg[1] = strdup(fields[2]);
		row.arg[2] = strdup(fields[3]);
		if (row.id == NULL || row.arg[0] == NULL ||
		    row.arg[1] == NULL || row.arg[2] == NULL) {
			free(row.id);
			free(row.arg[0]);
			free(row.arg[1]);
			free(row.arg[2]);
			goto bad;
		}

		if (count == alloc) {
			struct case_row *grown;
			size_t next = alloc == 0 ? 8 : alloc * 2;

			grown = realloc(rows, next * sizeof(*rows));
			if (grown == NULL) {
				free(row.id);
				free(row.arg[0]);
				free(row.arg[1]);
				free(row.arg[2]);
				goto bad;
			}
			rows = grown;
			alloc = next;
		}
		rows[count++] = row;
	}

	free(line);
	fclose(f);
	line = NULL;

	for (i = 0; i < count; ) {
		size_t j = i + 1;
		size_t ranges, k, bufsize, length, got;
		struct map_range *mappings;
		char **argv;
		char *buf, *pos, *end, *received;
		int fds[2];

		while (j < count && strcmp(rows[j].id, rows[i].id) == 0)
			j++;
		ranges = j - i;

		argv = malloc(3 * ranges * sizeof(*argv));
		if (argv == NULL)
			goto bad;
		for (k = 0; k < ranges; k++) {
			argv[3 * k + 0] = rows[i + k].arg[0];
			argv[3 * k + 1] = rows[i + k].arg[1];
			argv[3 * k + 2] = rows[i + k].arg[2];
		}

		mappings = get_map_ranges((int)ranges, (int)(3 * ranges),
		    argv);
		if (mappings == NULL) {
			printf("e2e\trequest\t%s\trejected\t-\t-\t-\n",
			    rows[i].id);
			free(argv);
			i = j;
			continue;
		}

		bufsize = (ULONG_DIGITS + 1) * 3 * ranges + 1;
		buf = xmalloc_T(bufsize, char);
		pos = buf;
		end = buf + bufsize;
		for (k = 0; k < ranges; k++) {
			pos = seprintf(pos, end, "%lu %lu %lu\n",
			    mappings[k].upper, mappings[k].lower,
			    mappings[k].count);
		}
		if (pos == NULL || pos == end) {
			fprintf(stderr, "e2e: seprintf failed\n");
			free(mappings);
			free(buf);
			free(argv);
			goto bad;
		}
		length = (size_t)(pos - buf);

		if (pipe(fds) == -1) {
			fprintf(stderr, "e2e: cannot create the pipe: %s\n",
			    strerror(errno));
			exit(2);
		}
		if (write_full(fds[1], buf, length) == -1) {
			fprintf(stderr, "e2e: write_full failed: %s\n",
			    strerror(errno));
			exit(2);
		}
		if (close(fds[1]) != 0) {
			fprintf(stderr, "e2e: cannot close the pipe: %s\n",
			    strerror(errno));
			exit(2);
		}

		received = malloc(length + 1);
		if (received == NULL) {
			fprintf(stderr, "e2e: cannot allocate the receive "
			    "buffer\n");
			exit(2);
		}
		got = 0;
		for (;;) {
			ssize_t r = read(fds[0], received + got,
			    length + 1 - got);

			if (r == -1) {
				if (errno == EINTR)
					continue;
				fprintf(stderr, "e2e: cannot read the pipe: "
				    "%s\n", strerror(errno));
				exit(2);
			}
			if (r == 0)
				break;
			got += (size_t)r;
			if (got > length) {
				fprintf(stderr, "e2e: the pipe recipient "
				    "received more bytes than write_full was "
				    "given\n");
				exit(2);
			}
		}
		if (close(fds[0]) != 0) {
			fprintf(stderr, "e2e: cannot close the pipe: %s\n",
			    strerror(errno));
			exit(2);
		}
		if (got != length) {
			fprintf(stderr, "e2e: the pipe recipient received "
			    "%zu of %zu bytes\n", got, length);
			exit(2);
		}

		printf("e2e\trequest\t%s\tok\t", rows[i].id);
		for (k = 0; k < length; k++)
			printf("%02x", (unsigned char)received[k]);
		printf("\t%zu\t%zu\n", length, bufsize);

		free(received);
		free(buf);
		free(mappings);
		free(argv);
		i = j;
	}

	free_rows(rows, count);
	return 0;

bad:
	free(line);
	fclose(f);
	free_rows(rows, count);
	return 2;
}

/*
 * Link-only externs for the pinned units.  write_mapping is never called, so
 * samedev_openat cannot be reached; the logging hooks answer the diagnostics
 * get_map_ranges and the allocation helper print before they fail.
 */
const char *
log_get_progname(void)
{
	return "e2e";
}

FILE *
log_get_logfd(void)
{
	return stderr;
}

int
samedev_openat(int dirfd, const char *path, int flags)
{
	(void)dirfd;
	(void)path;
	(void)flags;
	abort();
}

int
main(int argc, char **argv)
{
	if (argc == 2 && strcmp(argv[1], "profile") == 0) {
		printf("profile\t%zu\n", (size_t)WIDTHOF(unsigned long));
		return 0;
	}
	if (argc == 3 && strcmp(argv[1], "request") == 0)
		return cmd_request(argv[2]);

	fprintf(stderr, "usage: e2e profile | e2e request FILE\n");
	return 2;
}
