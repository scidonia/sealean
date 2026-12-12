#!/usr/bin/env bash
#
# Realise the declared shadow-utils configuration profile as a real build and
# record the profile and the newuidmap link closure.
#
# Usage: bash c/newuidmap/admission/build.sh --source DIR --build DIR [--out DIR]
#
#   --source DIR   shadow-utils tree at the pinned commit 038dee1d
#   --build DIR    scratch build directory (created; the source is copied in,
#                  so the supplied tree is never bootstrapped in place)
#   --out DIR      where profile.tsv and closure.tsv are written; default is
#                  the build directory
#
# The script bootstraps the copy, configures it with the fixed profile line,
# builds libshadow and relinks newuidmap under a linker map, then writes:
#
#   profile.tsv   kind, key, value, source
#   closure.tsv   kind, subject, path, origin, note
#
# Absolute source, build and libxcrypt paths are normalised to ${source},
# ${build} and ${crypt} in every recorded command.  The caller supplies the
# toolchain on PATH (gcc, autoconf, automake, libtool, gettext, pkg-config,
# make, m4, binutils, clang for inventory.sh).  When the C library has no
# crypt(), point CPATH/LIBRARY_PATH at a libxcrypt prefix; the prefix is
# recorded as ${crypt}.
#
# Exit status: 0 when the build and both tables were produced, 1 when a build
# step failed, 2 on a usage or setup error.

set -uo pipefail
export LC_ALL=C
export TZ=UTC

PROG=admission/build.sh
PROFILE_DEFINES='
ENABLE_SUBIDS SHADOWGRP USE_SYSLOG ENABLE_NLS ENABLE_LASTLOG ENABLE_LOGIND
USE_NSCD USE_SSSD WITH_SELINUX WITH_AUDIT WITH_TCB USE_PAM WITH_BTRFS
WITH_ACL WITH_LIBBSD SKEY USE_BCRYPT USE_YESCRYPT WITH_SU HAVE_SEPRINTF
HAVE_STPECPY SU_ACCESS HAVE_VENDORDIR GROUP_NAME_MAX_LENGTH SHELL
PASSWD_PROGRAM FAILLOG_FILE MAIL_SPOOL_DIR MAIL_SPOOL_FILE
'

usage() {
  cat <<'EOF'
usage: bash c/newuidmap/admission/build.sh --source DIR --build DIR [--out DIR]

  --source DIR   shadow-utils source tree at the pinned commit
  --build DIR    scratch build directory
  --out DIR      table output directory (default: the build directory)

Writes profile.tsv and closure.tsv.  Requires gcc, autoconf, automake,
libtool, gettext, pkg-config, make, m4 and binutils on PATH.
EOF
}

die_usage() { printf '%s: %s\n' "$PROG" "$1" >&2; usage >&2; exit 2; }
die() { printf '%s: %s\n' "$PROG" "$1" >&2; exit 1; }

SOURCE= BUILD= OUT=
while [ $# -gt 0 ]; do
  case "$1" in
    --help|-h) usage; exit 0 ;;
    --source) [ $# -ge 2 ] || die_usage "missing value for --source"; SOURCE=$2; shift 2 ;;
    --build)  [ $# -ge 2 ] || die_usage "missing value for --build"; BUILD=$2; shift 2 ;;
    --out)    [ $# -ge 2 ] || die_usage "missing value for --out"; OUT=$2; shift 2 ;;
    --) shift; [ $# -eq 0 ] || die_usage "unexpected argument: $1" ;;
    -*) die_usage "unknown option: $1" ;;
    *) die_usage "unexpected argument: $1" ;;
  esac
done
[ -n "$SOURCE" ] || die_usage "--source DIR is required"
[ -n "$BUILD" ] || die_usage "--build DIR is required"
[ -d "$SOURCE" ] || die_usage "source directory not found: $SOURCE"
SOURCE=$(CDPATH= cd -- "$SOURCE" && pwd -P) || die_usage "cannot resolve --source"
mkdir -p -- "$BUILD" || die "cannot create --build: $BUILD"
BUILD=$(CDPATH= cd -- "$BUILD" && pwd -P) || die_usage "cannot resolve --build"
OUT=${OUT:-$BUILD}
mkdir -p -- "$OUT" || die "cannot create --out: $OUT"
OUT=$(CDPATH= cd -- "$OUT" && pwd -P) || die_usage "cannot resolve --out"

# Every external command the build needs; the autotools are needed only when
# the source copy has not been bootstrapped yet.
for t in gcc make; do
  command -v "$t" >/dev/null 2>&1 || die "required tool not on PATH: $t"
done

# libtoolize needs GNU m4 by name, and aclocal needs the libtool, autopoint and
# pkg-config macro directories that a nix shell does not put on ACLOCAL_PATH.
export M4=${M4:-$(command -v m4)}
ACLOCAL_PATH=""
for t in libtool autopoint aclocal pkg-config gettext; do
  p=$(command -v "$t" 2>/dev/null) || continue
  pref=$(dirname "$(dirname "$p")")
  [ -d "$pref/share/aclocal" ] && ACLOCAL_PATH="$ACLOCAL_PATH:$pref/share/aclocal"
done
export ACLOCAL_PATH=${ACLOCAL_PATH#:}

# The profile line, frozen.  Every project feature the pin page declares is
# forced rather than left to configure's probe, so config.h's project rows are
# host-independent.  libeconf is forced off because it changes getdef code and
# would change the link closure between hosts.
CONFIGURE_ARGS=(
  --prefix=/usr
  --without-audit --without-libpam --without-selinux --without-tcb
  --without-btrfs --without-acl --without-libbsd --without-skey
  --without-bcrypt --without-yescrypt --without-nscd --without-sssd
  --disable-nls --disable-lastlog --disable-man --disable-logind
  --enable-subordinate-ids --enable-shadowgrp --enable-syslog
)

# 1. Bootstrap a copy, never the supplied tree: autoreconf writes into it.
BOOT=$BUILD/source-copy
if [ ! -x "$BOOT/configure" ]; then
  for t in autoconf automake libtool libtoolize autopoint aclocal pkg-config m4; do
    command -v "$t" >/dev/null 2>&1 || die "required tool not on PATH: $t"
  done
  rm -rf -- "$BOOT"
  cp -a -- "$SOURCE" "$BOOT" || die "cannot copy the source into $BOOT"
  ( cd "$BOOT" && autoreconf -fi >"$BUILD/autoreconf.log" 2>&1 ) \
    || die "autoreconf failed; see $BUILD/autoreconf.log"
fi
[ -x "$BOOT/configure" ] || die "no configure script after bootstrap"

# 2. Configure out of tree.
if [ ! -f "$BUILD/config.status" ]; then
  ( cd "$BUILD" && ac_cv_lib_econf_econf_readDirs=no \
      "$BOOT/configure" "${CONFIGURE_ARGS[@]}" >"$BUILD/configure.log" 2>&1 ) \
    || die "configure failed; see $BUILD/configure.log"
fi
[ -f "$BUILD/config.h" ] || die "configure produced no config.h"

# 3. Build the library and the one program under a linker map.
if [ ! -f "$BUILD/lib/.libs/libshadow.a" ]; then
  ( cd "$BUILD" && make -C lib libshadow.la >"$BUILD/make-lib.log" 2>&1 ) \
    || die "make libshadow.la failed; see $BUILD/make-lib.log"
fi
if [ ! -f "$BUILD/src/newuidmap.o" ]; then
  ( cd "$BUILD/src" && make newuidmap >"$BUILD/make-newuidmap.log" 2>&1 ) \
    || die "make newuidmap failed; see $BUILD/make-newuidmap.log"
fi
( cd "$BUILD/src" && gcc -g -O2 -Wl,-Map="$BUILD/newuidmap.map" \
    -o "$BUILD/newuidmap" newuidmap.o ../lib/.libs/libshadow.a -ldl \
    >"$BUILD/relink.log" 2>&1 ) || die "relink with a linker map failed"
[ -s "$BUILD/newuidmap.map" ] || die "no linker map produced"

CRYPT_PREFIX=
# The libxcrypt prefix, when the caller supplied one, is the first -I directory
# outside the source and build trees.
for f in ${CPPFLAGS:-}; do
  case "$f" in
    -I*) CRYPT_PREFIX=${f#-I}; break ;;
  esac
done
REPORT_CRYPT=${CRYPT_PREFIX:-none}
normcmd() { printf '%s' "$1" | sed -e "s|$SOURCE|\${source}|g" \
  -e "s|$BUILD|\${build}|g" -e "s|$BOOT|\${source}|g" \
  -e "s|$REPORT_CRYPT|\${crypt}|g"; }

define_source() {
  case "$1" in
    ENABLE_SUBIDS) echo configure.ac:295 ;;
    SHADOWGRP) echo configure.ac:265 ;;
    USE_SYSLOG) echo configure.ac:211 ;;
    HAVE_SEPRINTF) echo configure.ac:44-50 ;;
    ENABLE_NLS) echo configure.ac:581 ;;
    ENABLE_LASTLOG) echo configure.ac:315 ;;
    ENABLE_LOGIND) echo configure.ac:324 ;;
    USE_NSCD) echo configure.ac:225 ;;
    USE_SSSD) echo configure.ac:231 ;;
    WITH_SELINUX) echo configure.ac:456 ;;
    WITH_AUDIT) echo configure.ac:407 ;;
    WITH_TCB) echo configure.ac:481 ;;
    USE_PAM) echo configure.ac:537 ;;
    WITH_BTRFS) echo configure.ac:425 ;;
    WITH_ACL) echo configure.ac:375 ;;
    WITH_LIBBSD) echo configure.ac:355 ;;
    WITH_SU) echo configure.ac:235 ;;
    SU_ACCESS) echo configure.ac:543 ;;
    HAVE_STPECPY) echo configure.ac:44-50 ;;
    HAVE_VENDORDIR) echo configure.ac:260 ;;
    GROUP_NAME_MAX_LENGTH) echo configure.ac:207 ;;
    SHELL) echo configure.ac:578 ;;
    PASSWD_PROGRAM) echo configure.ac:100 ;;
    FAILLOG_FILE) echo configure.ac:97 ;;
    MAIL_SPOOL_DIR) echo configure.ac:76 ;;
    MAIL_SPOOL_FILE) echo configure.ac:87 ;;
    SKEY) echo configure.ac:567 ;;
    USE_BCRYPT) echo configure.ac:215 ;;
    USE_YESCRYPT) echo configure.ac:220 ;;
    *) echo configure.ac ;;
  esac
}

# 4. profile.tsv: declared project rows, the compiler branches the profile
#    selects, the toolchain, the frozen commands and the config.h digest.
{
  printf 'kind\tkey\tvalue\tsource\n'
  for k in $PROFILE_DEFINES; do
    line=$(grep -m1 -E "^(#define $k |/\* #undef $k \*/)" "$BUILD/config.h" || true)
    case "$line" in
      "#define $k "*) v=${line#"#define $k "}; v=${v%%$'\r'} ;;
      "/* #undef $k */"*) v=undef ;;
      *) v=absent ;;
    esac
    case "$k" in
      *[!A-Za-z0-9_]*|'') continue ;;
    esac
    printf 'declare\t%s\t%s\t%s\n' "$k" "$v" "$(define_source "$k")"
  done
  printf 'declare\t__GNUC__\t%s\tconfigure.ac:2\n' "$(gcc -dumpfullversion -dumpversion | head -1)"
  printf 'declare\tcompiler-branch typeof\tselected\tlib/typetraits.h:14-24\n'
  printf 'declare\tcompiler-branch malloc-attr\tselected\tlib/attr.h:43-47\n'
  printf 'tool\tgcc\t%s\tobserved\n' "$(gcc --version | head -1)"
  command -v clang >/dev/null 2>&1 && printf 'tool\tclang\t%s\tobserved\n' "$(clang --version | head -1)"
  command -v ld >/dev/null 2>&1 && printf 'tool\tld\t%s\tobserved\n' "$(ld --version | head -1)"
  command -v autoconf >/dev/null 2>&1 && printf 'tool\tautoconf\t%s\tobserved\n' "$(autoconf --version | head -1)"
  command -v automake >/dev/null 2>&1 && printf 'tool\tautomake\t%s\tobserved\n' "$(automake --version | head -1)"
  command -v libtool >/dev/null 2>&1 && printf 'tool\tlibtool\t%s\tobserved\n' "$(libtool --version | head -1)"
  command -v autopoint >/dev/null 2>&1 && printf 'tool\tgettext\t%s\tobserved\n' "$(autopoint --version | head -1 | sed 's|^/nix/store/[^ ]*/||')"
  if [ "$REPORT_CRYPT" = none ]; then printf 'tool\tcrypt-prefix\tsystem\tcaller\n'; else printf 'tool\tcrypt-prefix\tlibxcrypt\tcaller\n'; fi
  printf 'command\tbootstrap\t%s\tsource copy\n' \
    "$(normcmd 'cp -a ${source} ${build}/source-copy && cd ${build}/source-copy && autoreconf -fi')"
  printf 'command\tconfigure\t%s\tprofile line\n' \
    "$(normcmd "cd \${build} && ac_cv_lib_econf_econf_readDirs=no source-copy/configure ${CONFIGURE_ARGS[*]}")"
  printf 'command\tmake-lib\t%s\tlibrary\n' "$(normcmd 'cd ${build} && make -C lib libshadow.la')"
  printf 'command\tmake-newuidmap\t%s\tprogram object\n' "$(normcmd 'cd ${build}/src && make newuidmap')"
  printf 'command\trelink-map\t%s\tlink map\n' \
    "$(normcmd 'cd ${build}/src && gcc -g -O2 -Wl,-Map=${build}/newuidmap.map -o ${build}/newuidmap newuidmap.o ../lib/.libs/libshadow.a -ldl')"
  printf 'digest\tconfig.h\t%s\trecorded-host\n' "$(sha256sum "$BUILD/config.h" | cut -d' ' -f1)"
} >"$OUT/profile.tsv" || die "cannot write $OUT/profile.tsv"


# 5. closure.tsv: the archive members the linker actually pulled, the program
#    object, the runtime libraries, and the source units the profile keeps out
#    of the archive or out of the link.
{
  printf 'kind\tsubject\tpath\torigin\tnote\n'
  printf 'tu\tnewuidmap\t%s\tprogram\n' 'src/newuidmap.c'
  awk '/^Archive member included/{f=1;next} /^Merging object attributes/{f=0} f' "$BUILD/newuidmap.map" |
    sed -n 's|^\.\./lib/\.libs/libshadow\.a(\(libshadow_la-[^)]*\.o\))$|\1|p' |
    while read -r member; do
      base=${member#libshadow_la-}; base=${base%.o}
      path=$(find "$SOURCE/lib" -name "$base.c" -type f | head -1)
      [ -n "$path" ] || { echo "unmapped archive member: $member" >&2; exit 1; }
      printf 'tu\t%s\t%s\tlibshadow.a\n' "$base" "${path#"$SOURCE"/}"
    done
  printf 'library\tlibshadow.a\t%s\tstatic\tall libshadow objects\n' 'lib/.libs/libshadow.a'
  readelf -d "$BUILD/newuidmap" 2>/dev/null |
    sed -n 's|.*(NEEDED).*Shared library: \[\(.*\)\]$|\1|p' |
    while read -r lib; do printf 'library\t%s\t%s\tshared\tDT_NEEDED\n' "$lib" "$lib"; done
  printf 'library\tld-linux-x86-64.so.2\t/system\tloader\tLP64 ELF interpreter\n'
  printf 'unit\tlibsubid/api.c\tlibsubid/api.c\tnot-linked\tin the pin closure, not in newuidmap_LDADD (src/Makefile.am:92)\n'
  printf 'unit\ttcbfuncs.c\tlib/tcbfuncs.c\texcluded\tWITH_TCB off (lib/Makefile.am:299)\n'
  printf 'unit\tbtrfs.c\tlib/btrfs.c\texcluded\tWITH_BTRFS off (lib/Makefile.am:303)\n'
  printf 'unit\tlog.c\tlib/log.c\texcluded\tENABLE_LASTLOG off (lib/Makefile.am:307)\n'
  printf 'unit\tlogind.c\tlib/logind.c\texcluded\tENABLE_LOGIND off (lib/Makefile.am:311)\n'
  printf 'unit\tnscd.c\tlib/nscd.c\tcompiled-not-pulled\tUSE_NSCD off; empty unit (lib/Makefile.am:146)\n'
  printf 'unit\tsssd.c\tlib/sssd.c\tcompiled-not-pulled\tUSE_SSSD off; empty unit (lib/Makefile.am:219)\n'
  printf 'unit\tutmp.c\tlib/utmp.c\tcompiled-not-pulled\tENABLE_LOGIND off selects it (lib/Makefile.am:314)\n'
  printf 'unit\tfreezero.c\tlib/freezero.c\tcompiled-not-pulled\tWITH_LIBBSD=0 (lib/Makefile.am:317)\n'
  printf 'unit\treadpassphrase.c\tlib/readpassphrase.c\tcompiled-not-pulled\tWITH_LIBBSD=0 (lib/Makefile.am:317)\n'
  printf 'unit\tselinux.c\tlib/selinux.c\tcompiled-not-pulled\tWITH_SELINUX off; unreferenced (lib/Makefile.am:177)\n'
  printf 'unit\tsemanage.c\tlib/semanage.c\tcompiled-not-pulled\tWITH_SELINUX off; unreferenced (lib/Makefile.am:178)\n'
  printf 'unit\taudit_help.c\tlib/audit_help.c\tcompiled-not-pulled\tWITH_AUDIT off; empty bodies (lib/Makefile.am:51)\n'
  printf 'unit\tpam_pass.c\tlib/pam_pass.c\tcompiled-not-pulled\tUSE_PAM off; unreferenced (lib/Makefile.am:150)\n'
  printf 'unit\tpam_pass_non_interactive.c\tlib/pam_pass_non_interactive.c\tcompiled-not-pulled\tUSE_PAM off; unreferenced (lib/Makefile.am:151)\n'
} >"$OUT/closure.tsv" || die "cannot write $OUT/closure.tsv"

printf 'build.sh: profile %s rows, closure %s data rows\n' \
  "$(($(wc -l <"$OUT/profile.tsv") - 1))" "$(($(wc -l <"$OUT/closure.tsv") - 1))"
