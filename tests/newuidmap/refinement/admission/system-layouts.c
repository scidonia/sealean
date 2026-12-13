/*
 * The eight system records the pinned closure reads, as observations of the
 * recorded toolchain.
 *
 * The link closure uses system-header records by value and by member:
 * `struct passwd`, `struct stat`, `struct timespec`, `struct utimbuf`, `struct option`,
 * `struct open_how` and the two Linux capability records. Their layout is not
 * part of the frozen `c/newuidmap/admission/layouts.tsv` table (that table
 * covers the nine project records); it is the C library's and the kernel
 * header's own. This probe is the derivation recorded beside
 * `system-layouts.tsv`. `struct timespec` is a row because the closure reaches
 * it through `struct stat`'s time macros: `st_atime`, `st_mtime` and
 * `st_ctime` expand to `st_atim.tv_sec`, `st_mtim.tv_sec` and
 * `st_ctim.tv_sec`.
 *
 * Method (the same preprocessing the admission inventory uses):
 *
 *   gcc -I<build>/lib -I<source>/lib -I<build> -I<source> -I<crypt>/include \
 *     -g -O2 -E system-layouts.c -o system-layouts.i
 *   sed -E 's/\b_Float32x\b/double/g; ...' system-layouts.i > system-layouts.fixed.i
 *   clang -x c -std=gnu2x -fsyntax-only \
 *     -Xclang -fdump-record-layouts-complete system-layouts.fixed.i
 *
 * The layout block each type prints is transcribed, in field order, into
 * `system-layouts.tsv`. The probe is not part of `lake build`; it is a
 * derivation, and a changed C library is different evidence.
 */
#include <pwd.h>
#include <sys/stat.h>
#include <utime.h>
#include <getopt.h>
#include <linux/openat2.h>
#include <linux/capability.h>

struct admission_system_layout_probe {
  struct passwd passwd_;
  struct stat stat_;
  struct timespec timespec_;
  struct utimbuf utimbuf_;
  struct option option_;
  struct open_how open_how_;
  struct __user_cap_header_struct cap_header_;
  struct __user_cap_data_struct cap_data_;
};
