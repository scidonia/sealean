/*
 * End-to-end observation driver for the newuidmap differential harness.
 *
 * Per case it calls the supplied tree's own get_map_ranges, computes the
 * buffer extent and formats it exactly as write_mapping does, and hands the
 * bytes to the supplied tree's own write_full; the request action reads them
 * back from a pipe recipient, so they are the bytes that crossed write_full.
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
 *   e2e alloc FILE CASE
 *                    e2e<TAB>alloc<TAB>case<TAB>extent
 *                    e2e<TAB>alloc<TAB>case<TAB>rejected
 *   e2e write FILE CASE
 *                    e2e<TAB>write<TAB>case<TAB>res<TAB>hex<TAB>length<TAB>extent<TAB>fd
 *                    e2e<TAB>write<TAB>case<TAB>rejected<TAB>-<TAB>-<TAB>-<TAB>-
 *
 * The driver never calls write_mapping: there is no procfs access, no
 * capability transition, no privilege and no network. samedev_openat is a
 * link-only extern that aborts; it is never reached. log_get_progname and
 * log_get_logfd answer the diagnostics get_map_ranges and the exit-if-null
 * allocation helper emit before they fail.
 *
 * The alloc action observes the allocation failure. The harness links the
 * driver with -Wl,--wrap=reallocarray; the action prints the extent and flushes,
 * raises the injection flag, and calls xmalloc_T at that extent. The wrapper
 * then returns NULL, the pinned exit_if_null_ writes its line to stderr and
 * exits 13, and nothing but the extent line reaches stdout. Every other action
 * leaves the flag clear, so their allocations reach the real reallocarray.
 *
 * The write action observes the write error. It builds the buffer, opens
 * /dev/null with O_RDONLY and hands that non-negative, never-writable
 * descriptor to the pinned write_full, whose write(2) then fails and which
 * returns -1; the descriptor is reported so the observation names the call.
 */

#include "config.h"

#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "alloc/malloc.h"
#include "idmapping.h"
#include "sizeof.h"
#include "string/sprintf/seprintf.h"

#define ULONG_DIGITS (((WIDTHOF(unsigned long) + 9) / 10) * 3)

/* Set by the alloc action just before the extent-sized xmalloc_T. */
static int e2e_fail_alloc;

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

/*
 * Read PATH into ROWS, one row of four tab-separated fields per case line.
 * A header row whose first field is "case" is skipped, the way the tracked
 * fixtures carry one.  Returns 0 or -1 after reporting a setup error.
 */
static int
load_cases(const char *path, struct case_row **out_rows, size_t *out_count)
{
	FILE *f;
	char *line = NULL;
	size_t cap = 0;
	ssize_t len;
	int first = 1;
	struct case_row *rows = NULL;
	size_t count = 0, alloc = 0;

	*out_rows = NULL;
	*out_count = 0;

	f = fopen(path, "r");
	if (f == NULL) {
		fprintf(stderr, "e2e: cannot read %s: %s\n", path,
		    strerror(errno));
		return -1;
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
	*out_rows = rows;
	*out_count = count;
	return 0;

bad:
	free(line);
	fclose(f);
	free_rows(rows, count);
	return -1;
}

/*
 * Locate a case's contiguous group.  Returns 0 or -1 when no row names ID.
 */
static int
find_case(struct case_row *rows, size_t count, const char *id,
    size_t *start, size_t *ranges)
{
	size_t i;

	for (i = 0; i < count; ) {
		size_t j = i + 1;

		while (j < count && strcmp(rows[j].id, rows[i].id) == 0)
			j++;
		if (strcmp(rows[i].id, id) == 0) {
			*start = i;
			*ranges = j - i;
			return 0;
		}
		i = j;
	}
	return -1;
}

/*
 * Run the supplied tree's own get_map_ranges for RANGES rows starting at
 * START.  A NULL return is the pinned parser's rejection.
 */
static struct map_range *
case_mappings(struct case_row *rows, size_t start, size_t ranges)
{
	struct map_range *mappings;
	char **argv;
	size_t k;

	argv = malloc(3 * ranges * sizeof(*argv));
	if (argv == NULL) {
		fprintf(stderr, "e2e: cannot allocate the argument vector\n");
		exit(2);
	}
	for (k = 0; k < ranges; k++) {
		argv[3 * k + 0] = rows[start + k].arg[0];
		argv[3 * k + 1] = rows[start + k].arg[1];
		argv[3 * k + 2] = rows[start + k].arg[2];
	}

	mappings = get_map_ranges((int)ranges, (int)(3 * ranges), argv);
	free(argv);
	return mappings;
}

static size_t
case_bufsize(size_t ranges)
{
	return (ULONG_DIGITS + 1) * 3 * ranges + 1;
}

/*
 * Format the mapping lines exactly as write_mapping does.  The buffer must be
 * the extent-sized allocation case_bufsize names.
 *
 * E2E_MUT_SWAP_COLUMNS is a mutation-control switch: when it is defined the
 * formatter passes the columns in the other order.  A normal build leaves it
 * undefined, and the format string and extent expression stay unique.
 */
static size_t
format_mappings(char *buf, size_t bufsize, const struct map_range *mappings,
    size_t ranges)
{
	char *pos = buf, *end = buf + bufsize;
	size_t k;

	for (k = 0; k < ranges; k++) {
		pos = seprintf(pos, end, "%lu %lu %lu\n",
#ifdef E2E_MUT_SWAP_COLUMNS
		    mappings[k].lower, mappings[k].upper,
#else
		    mappings[k].upper, mappings[k].lower,
#endif
		    mappings[k].count);
	}
	if (pos == NULL || pos == end) {
		fprintf(stderr, "e2e: seprintf failed\n");
		exit(2);
	}
	return (size_t)(pos - buf);
}

static int
cmd_request(const char *path)
{
	struct case_row *rows;
	size_t count, i;

	if (load_cases(path, &rows, &count) != 0)
		return 2;

	for (i = 0; i < count; ) {
		size_t j = i + 1;
		size_t ranges, bufsize, length, got, k;
		struct map_range *mappings;
		char *buf, *received;
		int fds[2];

		while (j < count && strcmp(rows[j].id, rows[i].id) == 0)
			j++;
		ranges = j - i;

		mappings = case_mappings(rows, i, ranges);
		if (mappings == NULL) {
			printf("e2e\trequest\t%s\trejected\t-\t-\t-\n",
			    rows[i].id);
			i = j;
			continue;
		}

		bufsize = case_bufsize(ranges);
		buf = xmalloc_T(bufsize, char);
		length = format_mappings(buf, bufsize, mappings, ranges);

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
		i = j;
	}

	free_rows(rows, count);
	return 0;
}

static int
cmd_alloc(const char *path, const char *id)
{
	struct case_row *rows;
	size_t count, start, ranges, bufsize;
	struct map_range *mappings;
	char *buf;

	if (load_cases(path, &rows, &count) != 0)
		return 2;
	if (find_case(rows, count, id, &start, &ranges) != 0) {
		fprintf(stderr, "e2e: %s: no case named %s\n", path, id);
		free_rows(rows, count);
		return 2;
	}

	mappings = case_mappings(rows, start, ranges);
	if (mappings == NULL) {
		printf("e2e\talloc\t%s\trejected\n", id);
		free_rows(rows, count);
		return 0;
	}

	bufsize = case_bufsize(ranges);
	free(mappings);
	free_rows(rows, count);

	printf("e2e\talloc\t%s\t%zu\n", id, bufsize);
	fflush(stdout);

	e2e_fail_alloc = 1;
	buf = xmalloc_T(bufsize, char);
	free(buf);
	return 0;
}

static int
cmd_write(const char *path, const char *id)
{
	struct case_row *rows;
	size_t count, start, ranges, bufsize, length, k;
	struct map_range *mappings;
	char *buf;
	int fd, res;

	if (load_cases(path, &rows, &count) != 0)
		return 2;
	if (find_case(rows, count, id, &start, &ranges) != 0) {
		fprintf(stderr, "e2e: %s: no case named %s\n", path, id);
		free_rows(rows, count);
		return 2;
	}

	mappings = case_mappings(rows, start, ranges);
	if (mappings == NULL) {
		printf("e2e\twrite\t%s\trejected\t-\t-\t-\t-\n", id);
		free_rows(rows, count);
		return 0;
	}

	bufsize = case_bufsize(ranges);
	buf = xmalloc_T(bufsize, char);
	length = format_mappings(buf, bufsize, mappings, ranges);

	fd = open("/dev/null", O_RDONLY);
	if (fd < 0) {
		fprintf(stderr, "e2e: cannot open /dev/null: %s\n",
		    strerror(errno));
		free(buf);
		free(mappings);
		free_rows(rows, count);
		return 2;
	}

	res = write_full(fd, buf, length);
	if (close(fd) != 0) {
		fprintf(stderr, "e2e: cannot close /dev/null: %s\n",
		    strerror(errno));
		free(buf);
		free(mappings);
		free_rows(rows, count);
		return 2;
	}

	printf("e2e\twrite\t%s\t%d\t", id, res);
	for (k = 0; k < length; k++)
		printf("%02x", (unsigned char)buf[k]);
	printf("\t%zu\t%zu\t%d\n", length, bufsize, fd);

	free(buf);
	free(mappings);
	free_rows(rows, count);
	return 0;
}

/*
 * Allocation-failure injection.  The harness links the driver with
 * -Wl,--wrap=reallocarray, so every reallocarray reference in the linked units
 * reaches this wrapper.  While the flag e2e_fail_alloc is clear the call is the
 * real one; the alloc action raises it immediately before the extent-sized
 * xmalloc_T, whose NULL then reaches the pinned exit_if_null_ and exits 13.
 */
extern void *__real_reallocarray(void *ptr, size_t nmemb, size_t size);

void *
__wrap_reallocarray(void *ptr, size_t nmemb, size_t size)
{
	if (e2e_fail_alloc)
		return NULL;
	return __real_reallocarray(ptr, nmemb, size);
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
	if (argc == 4 && strcmp(argv[1], "alloc") == 0)
		return cmd_alloc(argv[2], argv[3]);
	if (argc == 4 && strcmp(argv[1], "write") == 0)
		return cmd_write(argv[2], argv[3]);

	fprintf(stderr, "usage: e2e profile | e2e request FILE | "
	    "e2e alloc FILE CASE | e2e write FILE CASE\n");
	return 2;
}
