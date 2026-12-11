#!/usr/bin/env bash
#
# Run the same corpus rows through the pinned C projections, a native
# ASan/UBSan build of the same generated C, and the SeaLean concrete semantics,
# and compare the parsed observations.
#
# One corpus row produces one generated C file. That file is compiled twice:
# by the Cerberus driver for the pinned projection, and by a stock compiler
# with AddressSanitizer and UndefinedBehaviorSanitizer for the native control.
# The row's bytes are also emitted into one generated Lean file per unit, which
# drives Sealean.Sqlite.Wal.Spec or Sealean.Sqlite.Btree.Safety over the same
# literals. The harness compares parsed fields, not whole lines.
#
# Every observed divergence must have one row in tests/oracle/units/triage.tsv,
# and every registry row must name an observed divergence. With --negative the
# pinned btree projection is copied under --work, its cell-size guard is
# widened by eight bytes, and the run must report the resulting lookahead
# divergence; the tracked projection is never modified.
#
# The harness is a development check, not part of lake build, and it fetches
# nothing. Exit status: 0 when every row passed, 1 when a row failed, 2 on a
# usage error, a missing oracle/runtime/compiler/lake, a malformed corpus, or a
# pinned-projection digest mismatch.

set -uo pipefail

export LC_ALL=C
export TZ=UTC

PROG=oracle_differential.sh
script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P) || exit 2
root=$(cd -- "$script_dir/.." && pwd -P) || exit 2
cd "$root" || exit 2

WAL_PIN=c/sqlite/wal_pin.c
WAL_PIN_SHA=d88749bc80a3b0f9760b336ee48cfc10fa3b0e6e12951542041d76c2ba2dded1
BTREE_PIN=c/sqlite-btree/btree_pin.c
BTREE_PIN_SHA=212c22468ad34f5ff8e4bdb730073651f42c64c010a2ecdcb7635a1488edd11e
TRIAGE=tests/oracle/units/triage.tsv
CORPUS=tests/oracle/units/corpus
MUTATION_SITE='if( pc+sz>usableSize ){'
MUTATION_BYTES='if( pc+sz>usableSize+8 ){'

ORACLE=
RUNTIME=
CC=cc
LAKE=lake
CORPUS_DIR=
WORK=
cleanup_work=0
NEGATIVE=0
passed=0
failed=0
error_detail=

usage() {
  cat <<'EOF'
usage: bash tools/oracle_differential.sh --oracle EXE --runtime DIR [options]

  --oracle EXE    Cerberus driver built by tools/cerberus_oracle/build.sh
  --runtime DIR   runtime directory of the same build (WORK/src/runtime)
  --cc CMD        C compiler for the native control (default: cc)
  --lake CMD      lake command for the generated Lean rows (default: lake)
  --corpus DIR    corpus directory (default: tests/oracle/units/corpus)
  --work DIR      keep generated C, Lean and logs in DIR (default: a
                  temporary directory removed on exit)
  --negative      run against a copy of the btree projection whose cell-size
                  guard is widened by eight bytes; require the harness to
                  report the resulting lookahead divergence without touching
                  the tracked projection
  --help          print this usage

The oracle, runtime, compiler and lake command must exist; a missing one is a
setup error, never a skipped row. Exit status: 0 when every row passed, 1 when
a row failed, 2 on a usage or setup error, a malformed corpus, or a
pinned-projection digest mismatch.
EOF
}

die_usage() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  usage >&2
  exit 2
}

die_setup() {
  printf '%s: %s\n' "$PROG" "$1" >&2
  exit 2
}

die_corpus() {
  printf '%s: malformed corpus: %s\n' "$PROG" "$1" >&2
  exit 2
}

pass_row() {
  printf 'PASS %s\n' "$1"
  passed=$((passed + 1))
}

fail_row() {
  printf 'FAIL %s: %s\n' "$1" "$2"
  failed=$((failed + 1))
}

summarize() {
  printf '%d passed, %d failed\n' "$passed" "$failed"
  if [ "$failed" -eq 0 ]; then
    exit 0
  fi
  exit 1
}

cleanup() {
  if [ "$cleanup_work" -eq 1 ] && [ -n "$WORK" ]; then
    rm -rf -- "$WORK"
  fi
}
trap cleanup EXIT

# --- arguments ------------------------------------------------------------

while [ "$#" -gt 0 ]; do
  case "$1" in
    --oracle)
      [ "$#" -ge 2 ] || die_usage "missing value for --oracle"
      ORACLE=$2
      shift 2
      ;;
    --runtime)
      [ "$#" -ge 2 ] || die_usage "missing value for --runtime"
      RUNTIME=$2
      shift 2
      ;;
    --cc)
      [ "$#" -ge 2 ] || die_usage "missing value for --cc"
      CC=$2
      shift 2
      ;;
    --lake)
      [ "$#" -ge 2 ] || die_usage "missing value for --lake"
      LAKE=$2
      shift 2
      ;;
    --corpus)
      [ "$#" -ge 2 ] || die_usage "missing value for --corpus"
      CORPUS_DIR=$2
      shift 2
      ;;
    --work)
      [ "$#" -ge 2 ] || die_usage "missing value for --work"
      WORK=$2
      shift 2
      ;;
    --negative)
      NEGATIVE=1
      shift
      ;;
    --help)
      usage
      exit 0
      ;;
    *)
      die_usage "unknown argument: $1"
      ;;
  esac
done

[ -n "$ORACLE" ] || die_usage "missing --oracle"
[ -n "$RUNTIME" ] || die_usage "missing --runtime"

[ -f "$ORACLE" ] || die_setup "oracle not found: $ORACLE"
[ -x "$ORACLE" ] || die_setup "oracle is not executable: $ORACLE"
[ -d "$RUNTIME" ] || die_setup "runtime directory not found: $RUNTIME"
command -v "$CC" >/dev/null 2>&1 || die_setup "compiler not found: $CC"
command -v "$LAKE" >/dev/null 2>&1 || die_setup "lake command not found: $LAKE"

if [ -z "$CORPUS_DIR" ]; then
  CORPUS_DIR=$root/$CORPUS
fi
[ -d "$CORPUS_DIR" ] || die_setup "corpus directory not found: $CORPUS_DIR"

ORACLE=$(readlink -f -- "$ORACLE") || die_setup "cannot resolve $ORACLE"
RUNTIME=$(readlink -f -- "$RUNTIME") || die_setup "cannot resolve $RUNTIME"

# --- work directory and oracle prefix -------------------------------------

if [ -z "$WORK" ]; then
  WORK=$(mktemp -d "${TMPDIR:-/tmp}/oracle-differential.XXXXXX") || die_setup "cannot create a work directory"
  cleanup_work=1
else
  mkdir -p -- "$WORK" || die_setup "cannot create work directory: $WORK"
fi
WORK=$(readlink -f -- "$WORK") || die_setup "cannot resolve $WORK"
PREFIX=$WORK/prefix

mkdir -p -- "$PREFIX/lib/cerberus-lib" "$WORK/lean" || die_setup "cannot populate $WORK"
ln -sfn -- "$RUNTIME" "$PREFIX/lib/cerberus-lib/runtime" || die_setup "cannot link $RUNTIME into $PREFIX"

# --- projections ----------------------------------------------------------

check_projection() {
  local path=$1 want=$2 label=$3 got
  [ -f "$path" ] || die_setup "projection not found: $path"
  got=$(sha256sum -- "$path" | cut -d' ' -f1)
  if [ "$got" != "$want" ]; then
    printf 'FAIL projection %s: sha256 %s, expected %s\n' "$label" "$got" "$want"
    exit 2
  fi
  pass_row "projection $label"
}

check_projection "$WAL_PIN" "$WAL_PIN_SHA" wal_pin
check_projection "$BTREE_PIN" "$BTREE_PIN_SHA" btree_pin

# --- corpus validation ----------------------------------------------------

is_hex() {
  local s=$1
  [[ $s =~ ^[0-9a-f]+$ ]] && [ $(( ${#s} % 2 )) -eq 0 ]
}

is_dec() {
  [[ $1 =~ ^[0-9]+$ ]]
}

CK_LINES=()
WD_LINES=()
BT_LINES=()

load_corpus() {
  local file header line n=0
  local seen f1 f2 f3 f4 f5 f6 f7 f8 extra
  local magic pagesize_field
  local -A seen

  # wal_checksum.tsv
  file=$CORPUS_DIR/wal_checksum.tsv
  [ -f "$file" ] || die_corpus "missing $file"
  header=$(head -n 1 -- "$file") || die_corpus "cannot read $file"
  [ "$header" = "$(printf 'case\tbig\tseedA\tseedB\tlen\tpayload_hex')" ] || die_corpus "wal_checksum.tsv header"
  seen=(); n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -gt 1 ] || continue
    [ -n "$line" ] || die_corpus "wal_checksum.tsv: blank row"
    IFS=$'\t' read -r f1 f2 f3 f4 f5 f6 extra <<< "$line"
    [ -z "$extra" ] || die_corpus "wal_checksum.tsv: too many fields"
    [ -n "$f1" ] && [ -n "$f2" ] && [ -n "$f3" ] && [ -n "$f4" ] && [ -n "$f5" ] && [ -n "$f6" ] \
      || die_corpus "wal_checksum.tsv: empty field"
    [[ $f1 =~ ^[a-z0-9-]+$ ]] || die_corpus "wal_checksum.tsv: case name $f1"
    [ -z "${seen[$f1]+x}" ] || die_corpus "wal_checksum.tsv: duplicate case $f1"
    seen[$f1]=1
    [ "$f2" = 0 ] || [ "$f2" = 1 ] || die_corpus "wal_checksum.tsv: big $f2"
    is_dec "$f3" && is_dec "$f4" || die_corpus "wal_checksum.tsv: seed $f3/$f4"
    [ "$f3" -le 4294967295 ] && [ "$f4" -le 4294967295 ] || die_corpus "wal_checksum.tsv: seed range $f3/$f4"
    is_dec "$f5" || die_corpus "wal_checksum.tsv: len $f5"
    [ "$f5" -ge 8 ] && [ "$f5" -le 65536 ] && [ $(( f5 % 8 )) -eq 0 ] || die_corpus "wal_checksum.tsv: len $f5"
    is_hex "$f6" || die_corpus "wal_checksum.tsv: payload $f1"
    [ "${#f6}" -eq $(( f5 * 2 )) ] || die_corpus "wal_checksum.tsv: payload length $f1"
    [ $(( ${#f6} % 8 )) -eq 0 ] || die_corpus "wal_checksum.tsv: payload is not whole eight-byte groups $f1"
    CK_LINES+=("$line")
  done < "$file"
  [ "$n" -gt 1 ] || die_corpus "wal_checksum.tsv: no rows"

  # wal_decoder.tsv
  file=$CORPUS_DIR/wal_decoder.tsv
  [ -f "$file" ] || die_corpus "missing $file"
  header=$(head -n 1 -- "$file") || die_corpus "cannot read $file"
  [ "$header" = "$(printf 'case\tbig\tpageSize\tseedA\tseedB\twal_hex\tframe_hex\tpage_hex')" ] || die_corpus "wal_decoder.tsv header"
  seen=(); n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -gt 1 ] || continue
    [ -n "$line" ] || die_corpus "wal_decoder.tsv: blank row"
    IFS=$'\t' read -r f1 f2 f3 f4 f5 f6 f7 f8 extra <<< "$line"
    [ -z "$extra" ] || die_corpus "wal_decoder.tsv: too many fields"
    [ -n "$f1" ] && [ -n "$f2" ] && [ -n "$f3" ] && [ -n "$f4" ] && [ -n "$f5" ] && [ -n "$f6" ] && [ -n "$f7" ] && [ -n "$f8" ] \
      || die_corpus "wal_decoder.tsv: empty field"
    [[ $f1 =~ ^[a-z0-9-]+$ ]] || die_corpus "wal_decoder.tsv: case name $f1"
    [ -z "${seen[$f1]+x}" ] || die_corpus "wal_decoder.tsv: duplicate case $f1"
    seen[$f1]=1
    [ "$f2" = 0 ] || [ "$f2" = 1 ] || die_corpus "wal_decoder.tsv: big $f2"
    is_dec "$f3" && { [ "$f3" -eq 512 ] || [ "$f3" -eq 0 ]; } || die_corpus "wal_decoder.tsv: pageSize $f3"
    is_dec "$f4" && is_dec "$f5" || die_corpus "wal_decoder.tsv: seed $f4/$f5"
    [ "$f4" -le 4294967295 ] && [ "$f5" -le 4294967295 ] || die_corpus "wal_decoder.tsv: seed range $f4/$f5"
    is_hex "$f6" && [ "${#f6}" -eq 48 ] || die_corpus "wal_decoder.tsv: wal header $f1"
    is_hex "$f7" && [ "${#f7}" -eq 48 ] || die_corpus "wal_decoder.tsv: frame header $f1"
    is_hex "$f8" && [ "${#f8}" -eq 1024 ] || die_corpus "wal_decoder.tsv: page $f1"
    magic=$(( 16#${f6:0:8} ))
    pagesize_field=$(( 16#${f6:16:8} ))
    if [ "$f2" -eq 0 ]; then
      [ "$magic" -eq $(( 16#377f0682 )) ] || die_corpus "wal_decoder.tsv: little-endian row magic $f1"
    else
      [ "$magic" -eq $(( 16#377f0683 )) ] || die_corpus "wal_decoder.tsv: big-endian row magic $f1"
    fi
    [ "$pagesize_field" -eq "$f3" ] || die_corpus "wal_decoder.tsv: WAL header page size $f1"
    WD_LINES+=("$line")
  done < "$file"
  [ "$n" -gt 1 ] || die_corpus "wal_decoder.tsv: no rows"

  # btree_decoder.tsv
  file=$CORPUS_DIR/btree_decoder.tsv
  [ -f "$file" ] || die_corpus "missing $file"
  header=$(head -n 1 -- "$file") || die_corpus "cannot read $file"
  [ "$header" = "$(printf 'case\tpageSize\tusable\tslack\talloc\tpage_hex')" ] || die_corpus "btree_decoder.tsv header"
  seen=(); n=0
  while IFS= read -r line || [ -n "$line" ]; do
    n=$((n + 1))
    [ "$n" -gt 1 ] || continue
    [ -n "$line" ] || die_corpus "btree_decoder.tsv: blank row"
    IFS=$'\t' read -r f1 f2 f3 f4 f5 f6 extra <<< "$line"
    [ -z "$extra" ] || die_corpus "btree_decoder.tsv: too many fields"
    [ -n "$f1" ] && [ -n "$f2" ] && [ -n "$f3" ] && [ -n "$f4" ] && [ -n "$f5" ] && [ -n "$f6" ] \
      || die_corpus "btree_decoder.tsv: empty field"
    [[ $f1 =~ ^[a-z0-9-]+$ ]] || die_corpus "btree_decoder.tsv: case name $f1"
    [ -z "${seen[$f1]+x}" ] || die_corpus "btree_decoder.tsv: duplicate case $f1"
    seen[$f1]=1
    is_dec "$f2" && [ "$f2" -eq 512 ] || die_corpus "btree_decoder.tsv: pageSize $f2"
    is_dec "$f3" && [ "$f3" -eq 512 ] || die_corpus "btree_decoder.tsv: usable $f3"
    is_dec "$f4" || die_corpus "btree_decoder.tsv: slack $f4"
    case "$f5" in
      pager) [ "$f4" -eq 144 ] || die_corpus "btree_decoder.tsv: pager slack $f1" ;;
      exact) [ "$f4" -eq 0 ] || die_corpus "btree_decoder.tsv: exact slack $f1" ;;
      *) die_corpus "btree_decoder.tsv: alloc $f5" ;;
    esac
    is_hex "$f6" && [ "${#f6}" -eq $(( (512 + f4) * 2 )) ] || die_corpus "btree_decoder.tsv: page $f1"
    BT_LINES+=("$line")
  done < "$file"
  [ "$n" -gt 1 ] || die_corpus "btree_decoder.tsv: no rows"

  pass_row "corpus"
}

# --- triage registry ------------------------------------------------------

declare -A REG
REG_KEYS=()
load_triage() {
  local file=$root/$TRIAGE header line unit case cls reason native extra key
  [ -f "$file" ] || die_setup "triage registry not found: $file"
  header=$(head -n 1 -- "$file") || die_setup "cannot read $file"
  [ "$header" = "$(printf 'unit\tcase\tclassification\treason\tnative_control')" ] || die_setup "triage registry header"
  tail -n +2 -- "$file" | LC_ALL=C sort -c 2>/dev/null || die_setup "triage registry rows are not sorted"
  while IFS= read -r line; do
    [ -n "$line" ] || die_setup "triage registry: blank row"
    IFS=$'\t' read -r unit case cls reason native extra <<< "$line"
    [ -z "$extra" ] || die_setup "triage registry: too many fields"
    [ -n "$unit" ] && [ -n "$case" ] && [ -n "$cls" ] && [ -n "$reason" ] && [ -n "$native" ] \
      || die_setup "triage registry: empty field"
    case "$cls" in
      'C bug'|'model/reader gap'|'oracle bug') ;;
      *) die_setup "triage registry: classification $cls" ;;
    esac
    case "$unit" in
      wal_checksum|wal_decoder|btree_decoder) ;;
      *) die_setup "triage registry: unit $unit" ;;
    esac
    [[ $case =~ ^[a-z0-9-]+$ ]] || die_setup "triage registry: case $case"
    key=$unit/$case
    [ -z "${REG[$key]+x}" ] || die_setup "triage registry: duplicate $unit $case"
    REG[$key]=$cls
    REG_KEYS+=("$key")
  done < <(tail -n +2 -- "$file")
}

# --- row parsing ----------------------------------------------------------

row_get() {
  local row=$1 key=$2
  printf '%s\n' "$row" | tr ' ' '\n' | sed -n "s/^${key}=//p"
}

# Assert that a defined row carries exactly the keys its engine is contracted
# to print. A missing or extra compared key is a harness defect, not a
# divergence: the rule's matrix fixes each engine's key set.
check_keys() {
  local row=$1 label=$2 actual expected
  shift 2
  actual=$(printf '%s\n' "$row" | tr ' ' '\n' |
    sed -n 's/^\([A-Za-z][A-Za-z0-9]*\)=.*/\1/p' | LC_ALL=C sort | tr '\n' ' ')
  expected=$(printf '%s\n' "$@" | LC_ALL=C sort | tr '\n' ' ')
  if [ "$actual" != "$expected" ]; then
    die_setup "$label row key set [$actual], expected [$expected]"
  fi
}

model_row() {
  local case_key=$1
  printf '%s' "${MODEL[$case_key]:-}"
}

# --- generation -----------------------------------------------------------

# Pack a lowercase hex byte string into little-endian unsigned int constants.
# The printed constants are decoded back to bytes and compared with the input,
# so a packing defect fails as a generator row rather than as a divergence.
WC_WORDS=()
WC_ROUNDTRIP=
word_constants() {
  local hex=$1 i v vhex
  [ $(( ${#hex} % 8 )) -eq 0 ] || die_setup "generator: byte string is not a whole number of four-byte words"
  WC_WORDS=()
  WC_ROUNDTRIP=
  for (( i = 0; i < ${#hex}; i += 8 )); do
    printf -v v '0x%02x%02x%02x%02x' \
      "$(( 16#${hex:i+6:2} ))" "$(( 16#${hex:i+4:2} ))" \
      "$(( 16#${hex:i+2:2} ))" "$(( 16#${hex:i:2} ))"
    WC_WORDS+=("$v")
    vhex=${v#0x}
    WC_ROUNDTRIP+=${vhex:6:2}${vhex:4:2}${vhex:2:2}${vhex:0:2}
  done
}

emit_words() {
  local name=$1 hex=$2 i
  word_constants "$hex"
  if [ "$WC_ROUNDTRIP" != "$hex" ]; then
    printf 'FAIL generator word packing for %s: %s\n' "$name" "$hex" >&2
    exit 2
  fi
  printf 'static unsigned int %s[] = {\n' "$name"
  for (( i = 0; i < ${#WC_WORDS[@]}; i++ )); do
    printf '  %s,\n' "${WC_WORDS[$i]}"
  done
  printf '};\n'
}

lean_bytes() {
  local hex=$1 out='[' i
  for (( i = 0; i < ${#hex}; i += 2 )); do
    [ "$i" -eq 0 ] || out+=','
    out+="0x${hex:i:2}"
  done
  out+=']'
  printf '%s' "$out"
}

gen_checksum_c() {
  local case=$1 big=$2 sa=$3 sb=$4 len=$5 hex=$6 native
  if [ "$big" -eq 0 ]; then native=1; else native=0; fi
  cat <<EOF
#include <stdio.h>
#define testcase(X)
#include "wal_pin.c"
EOF
  emit_words payload "$hex"
  cat <<EOF
int main(void){
  unsigned int seed[2];
  unsigned int out[2];
  seed[0] = ${sa}u;
  seed[1] = ${sb}u;
  walChecksumBytes(${native}, (unsigned char *)payload, ${len}, seed, out);
  printf("checksum ${case} a=%u b=%u\n", out[0], out[1]);
  return 0;
}
EOF
}

gen_decoder_c() {
  local case=$1 big=$2 pagesize=$3 sa=$4 sb=$5 wal=$6 frame=$7 page=$8 native
  if [ "$big" -eq 0 ]; then native=1; else native=0; fi
  cat <<EOF
#include <stdio.h>
#define testcase(X)
#include "wal_pin.c"
EOF
  emit_words wal_words "$wal"
  emit_words frame_words "$frame"
  emit_words page_words "$page"
  cat <<EOF
int main(void){
  Wal w;
  u32 piPage = 0;
  u32 pnTrunc = 0;
  u32 cand[2];
  int ok;
  int i;
  u8 *sp;
  sp = (u8 *)&w.hdr.aSalt;
  for(i = 0; i < 8; i++) sp[i] = ((u8 *)wal_words)[16 + i];
  w.szPage = ${pagesize}u;
  w.hdr.bigEndCksum = ${big}u;
  w.hdr.aFrameCksum[0] = ${sa}u;
  w.hdr.aFrameCksum[1] = ${sb}u;
  ok = walDecodeFrame(&w, &piPage, &pnTrunc, (u8 *)page_words, (u8 *)frame_words);
  cand[0] = ${sa}u;
  cand[1] = ${sb}u;
  walChecksumBytes(${native}, (u8 *)frame_words, 8, cand, cand);
  walChecksumBytes(${native}, (u8 *)page_words, 512, cand, cand);
  if( ok ){
    printf("frame ${case} ok=1 page=%u dbsize=%u cks=%u,%u ctx=%u,%u\n",
           piPage, pnTrunc, cand[0], cand[1], w.hdr.aFrameCksum[0], w.hdr.aFrameCksum[1]);
  }else{
    printf("frame ${case} ok=0 page=- dbsize=- cks=%u,%u ctx=%u,%u\n",
           cand[0], cand[1], w.hdr.aFrameCksum[0], w.hdr.aFrameCksum[1]);
  }
  return 0;
}
EOF
}

gen_btree_c() {
  local case=$1 slack=$2 alloc=$3 hex=$4 bytes
  bytes=$(( 512 + slack ))
  cat <<EOF
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define testcase(X)
#define SQLITE_BYTEORDER 1234
#define GCC_VERSION 0
struct sqlite3 { unsigned flags; };
#include "btree_pin.c"
int sqlite3CorruptError(int lineno){ (void)lineno; return SQLITE_CORRUPT; }
void sqlite3VdbeSerialGet(const unsigned char *a, u32 st, Mem *pMem){ (void)a; (void)st; (void)pMem; }
void sqlite3VdbeMemSetNull(Mem *pMem){ (void)pMem; }
EOF
  emit_words page_words "$hex"
  cat <<EOF
static const char *kindName(int k){
  if( k == 0 ) return "intKeyLeaf";
  if( k == 1 ) return "intKeyInterior";
  if( k == 2 ) return "indexLeaf";
  return "indexInterior";
}
static BtShared bt;
static struct sqlite3 db;
static MemPage mps;

int main(void){
  MemPage *mp;
  u8 *page;
  int rc;
  int i;
  int kind;
#ifdef __cerb__
  page = (u8 *)page_words;
#else
  page = (u8 *)malloc(${bytes});
  memcpy(page, page_words, ${bytes});
#endif
  bt.pageSize = 512;
  bt.usableSize = 512;
  bt.maxLeaf = 477;
  bt.minLeaf = 39;
  bt.maxLocal = 102;
  bt.minLocal = 39;
  bt.max1bytePayload = 102;
  bt.db = &db;
  db.flags = SQLITE_CellSizeCk;
  mp = &mps;
  mp->pBt = &bt;
  mp->aData = page;
  mp->pgno = 2;
  mp->hdrOffset = 0;
  mp->isInit = 0;
  rc = btreeInitPage(mp);
  if( rc == SQLITE_OK ){
    if( mp->leaf && mp->intKeyLeaf ) kind = 0;
    else if( !mp->leaf && mp->intKey ) kind = 1;
    else if( mp->leaf && !mp->intKeyLeaf ) kind = 2;
    else kind = 3;
    printf("decode ${case} ok=1 kind=%s nCell=%u cells=", kindName(kind), (unsigned)mp->nCell);
    for(i = 0; i < mp->nCell; i++){
      unsigned ptr = get2byteAligned(&page[mp->cellOffset + 2 * i]);
      unsigned sz = mp->xCellSize(mp, &page[ptr]);
      if( i ) printf(";");
      printf("%u:%u", ptr, sz);
    }
    printf("\n");
  }else{
    printf("decode ${case} ok=0\n");
  }
  return 0;
}
EOF
}

# --- engine runs ----------------------------------------------------------

declare -A MODEL

ORACLE_KIND=
ORACLE_ROW=
ORACLE_UB=
NATIVE_KIND=
NATIVE_ROW=
NATIVE_UB=

run_oracle() {
  local dir=$1 extra=$2 cpp
  cpp="$CC -std=c11 -E -CC -Wno-builtin-macro-redefined -nostdinc -undef -DNDEBUG -D__cerb__ -D__attribute__(x)= -I ."
  [ -n "$extra" ] && cpp="$cpp $extra"
  cpp="$cpp -I $root/c/sqlite -I $root/c/sqlite-btree"
  ( cd "$dir" && "$ORACLE" -r "$PREFIX" --nolibc --exec --batch --cpp "$cpp" case.c ) \
    > "$dir/oracle.raw" 2> "$dir/oracle.err"
  local raw
  raw=$(cat "$dir/oracle.raw")
  case "$raw" in
    Defined*)
      local esc
      esc=$(printf '%s\n' "$raw" | sed -n 's/.*stdout: "\(.*\)", stderr: ".*/\1/p')
      [ -n "$esc" ] || die_setup "oracle output has no stdout for $dir (see $dir/oracle.err)"
      ORACLE_ROW=${esc//\\n/$'\n'}
      ORACLE_ROW=${ORACLE_ROW%$'\n'}
      ORACLE_KIND=defined
      ;;
    Undefined*)
      ORACLE_UB=$(printf '%s\n' "$raw" | sed -n 's/.*ub: "\([^"]*\)".*/\1/p')
      [ -n "$ORACLE_UB" ] || die_setup "oracle Undefined has no ub token for $dir"
      ORACLE_KIND=ub
      ;;
    *)
      die_setup "oracle output outside the known shapes for $dir: $raw"
      ;;
  esac
}

run_native() {
  local dir=$1 inc=$2 status
  "$CC" -std=c11 -Wall -Wextra -Werror -Wno-unused-function -O1 -g \
    -fsanitize=address,undefined -fno-omit-frame-pointer -DNDEBUG \
    -I "$inc" "$dir/case.c" -o "$dir/case.bin" \
    > "$dir/cc.out" 2> "$dir/cc.err" || die_setup "native compile failed for $dir (see $dir/cc.err)"
  if ASAN_OPTIONS=detect_leaks=0:abort_on_error=0:symbolize=1 \
     UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1 \
     "$dir/case.bin" > "$dir/native.raw" 2> "$dir/native.err"; then
    status=0
  else
    status=$?
  fi
  if [ "$status" -eq 0 ]; then
    NATIVE_KIND=defined
    NATIVE_ROW=$(cat "$dir/native.raw")
    NATIVE_ROW=${NATIVE_ROW%$'\n'}
  else
    NATIVE_KIND=ub
    if grep -Eq 'AddressSanitizer|runtime error:' "$dir/native.err"; then
      NATIVE_UB=sanitizer
    else
      NATIVE_UB=abort
    fi
  fi
}

# --- comparison -----------------------------------------------------------

declare -A OBSERVED
declare -A NEG_OBSERVED
NEG_FOUND=0
OBSERVED_KEYS=()

record_observed() {
  local key=$1
  OBSERVED[$key]=1
  NEG_OBSERVED[$key]=1
}

report_case() {
  local unit=$1 case=$2 diverged=$3 detail=$4 key
  key=$unit/$case
  if [ "$diverged" -eq 0 ]; then
    pass_row "$unit $case"
    return
  fi
  record_observed "$key"
  if [ "$NEGATIVE" -eq 1 ] && [ "$key" = "btree_decoder/lookahead" ]; then
    printf 'DIVERGE %s %s: %s\n' "$unit" "$case" "$detail"
    NEG_FOUND=1
    return
  fi
  if [ -n "${REG[$key]+x}" ]; then
    pass_row "$unit $case"
    printf 'registered %s %s %s: %s\n' "$unit" "$case" "${REG[$key]}" "$detail"
    return
  fi
  fail_row "$unit $case" "unregistered divergence: $detail"
}

cells_equal() {
  local a=$1 b=$2 i
  local -a A B
  if [ "$a" = "$b" ]; then
    return 0
  fi
  IFS=';' read -r -a A <<< "$a"
  IFS=';' read -r -a B <<< "$b"
  [ "${#A[@]}" -eq "${#B[@]}" ] || return 1
  for (( i = 0; i < ${#A[@]}; i++ )); do
    [ "${A[$i]}" = "${B[$i]}" ] || return 1
  done
  return 0
}

compare_checksum() {
  local case=$1 oa ob na nb ma mb detail
  local m
  m=$(model_row "$case")
  [ -n "$m" ] || die_setup "model row missing for checksum $case"
  if [ "$ORACLE_KIND" = ub ] || [ "$NATIVE_KIND" = ub ]; then
    detail="model $(printf '%s' "$m" | sed 's/^checksum [^ ]* //'); oracle="
    if [ "$ORACLE_KIND" = ub ]; then detail+="ub=$ORACLE_UB"; else detail+="a=$(row_get "$ORACLE_ROW" a) b=$(row_get "$ORACLE_ROW" b)"; fi
    detail+="; native="
    if [ "$NATIVE_KIND" = ub ]; then detail+="ub=$NATIVE_UB"; else detail+="a=$(row_get "$NATIVE_ROW" a) b=$(row_get "$NATIVE_ROW" b)"; fi
    report_case wal_checksum "$case" 1 "$detail"
    return
  fi
  oa=$(row_get "$ORACLE_ROW" a); ob=$(row_get "$ORACLE_ROW" b)
  na=$(row_get "$NATIVE_ROW" a); nb=$(row_get "$NATIVE_ROW" b)
  ma=$(row_get "$m" a); mb=$(row_get "$m" b)
  check_keys "$ORACLE_ROW" "oracle checksum $case" a b
  check_keys "$NATIVE_ROW" "native checksum $case" a b
  check_keys "$m" "model checksum $case" a b
  if [ "$oa" = "$na" ] && [ "$oa" = "$ma" ] && [ "$ob" = "$nb" ] && [ "$ob" = "$mb" ]; then
    report_case wal_checksum "$case" 0 ""
  else
    detail="a: model=$ma oracle=$oa native=$na; b: model=$mb oracle=$ob native=$nb"
    report_case wal_checksum "$case" 1 "$detail"
  fi
}

compare_decoder() {
  local case=$1 m o_ok n_ok m_ok detail cks
  m=$(model_row "$case")
  [ -n "$m" ] || die_setup "model row missing for frame $case"
  if [ "$ORACLE_KIND" = ub ] || [ "$NATIVE_KIND" = ub ]; then
    detail="model $(printf '%s' "$m" | sed 's/^frame [^ ]* //'); oracle="
    if [ "$ORACLE_KIND" = ub ]; then detail+="ub=$ORACLE_UB"; else detail+="ok=$(row_get "$ORACLE_ROW" ok)"; fi
    detail+="; native="
    if [ "$NATIVE_KIND" = ub ]; then detail+="ub=$NATIVE_UB"; else detail+="ok=$(row_get "$NATIVE_ROW" ok)"; fi
    report_case wal_decoder "$case" 1 "$detail"
    return
  fi
  check_keys "$ORACLE_ROW" "oracle frame $case" ok page dbsize cks ctx
  check_keys "$NATIVE_ROW" "native frame $case" ok page dbsize cks ctx
  check_keys "$m" "model frame $case" ok page dbsize cks
  o_ok=$(row_get "$ORACLE_ROW" ok)
  n_ok=$(row_get "$NATIVE_ROW" ok)
  m_ok=$(row_get "$m" ok)
  if [ "$o_ok" != "$n_ok" ] || [ "$o_ok" != "$m_ok" ]; then
    detail="ok: model=$m_ok oracle=$o_ok native=$n_ok"
    report_case wal_decoder "$case" 1 "$detail"
    return
  fi
  cks="$(row_get "$ORACLE_ROW" cks)"
  if [ "$o_ok" = 1 ]; then
    if [ "$(row_get "$ORACLE_ROW" page)" != "$(row_get "$NATIVE_ROW" page)" ] ||
       [ "$(row_get "$ORACLE_ROW" page)" != "$(row_get "$m" page)" ] ||
       [ "$(row_get "$ORACLE_ROW" dbsize)" != "$(row_get "$NATIVE_ROW" dbsize)" ] ||
       [ "$(row_get "$ORACLE_ROW" dbsize)" != "$(row_get "$m" dbsize)" ] ||
       [ "$cks" != "$(row_get "$NATIVE_ROW" cks)" ] ||
       [ "$cks" != "$(row_get "$m" cks)" ]; then
      detail="page/dbsize/cks: model=$(row_get "$m" page),$(row_get "$m" dbsize),$(row_get "$m" cks) oracle=$(row_get "$ORACLE_ROW" page),$(row_get "$ORACLE_ROW" dbsize),$cks native=$(row_get "$NATIVE_ROW" page),$(row_get "$NATIVE_ROW" dbsize),$(row_get "$NATIVE_ROW" cks)"
      report_case wal_decoder "$case" 1 "$detail"
      return
    fi
  else
    if [ "$cks" != "$(row_get "$NATIVE_ROW" cks)" ] || [ "$cks" != "$(row_get "$m" cks)" ]; then
      detail="cks: model=$(row_get "$m" cks) oracle=$cks native=$(row_get "$NATIVE_ROW" cks)"
      report_case wal_decoder "$case" 1 "$detail"
      return
    fi
    if [ "$(row_get "$ORACLE_ROW" page)" != "$(row_get "$m" page)" ] ||
       [ "$(row_get "$NATIVE_ROW" page)" != "$(row_get "$m" page)" ]; then
      detail="page: model=$(row_get "$m" page) oracle=$(row_get "$ORACLE_ROW" page) native=$(row_get "$NATIVE_ROW" page)"
      report_case wal_decoder "$case" 1 "$detail"
      return
    fi
  fi
  report_case wal_decoder "$case" 0 ""
}

compare_btree() {
  local case=$1 m o_ok n_ok m_ok detail
  m=$(model_row "$case")
  [ -n "$m" ] || die_setup "model row missing for decode $case"
  if [ "$ORACLE_KIND" = ub ] || [ "$NATIVE_KIND" = ub ]; then
    detail="model $(printf '%s' "$m" | sed 's/^decode [^ ]* //'); oracle="
    if [ "$ORACLE_KIND" = ub ]; then detail+="ub=$ORACLE_UB"; else detail+="ok=$(row_get "$ORACLE_ROW" ok)"; fi
    detail+="; native="
    if [ "$NATIVE_KIND" = ub ]; then detail+="ub=$NATIVE_UB"; else detail+="ok=$(row_get "$NATIVE_ROW" ok)"; fi
    report_case btree_decoder "$case" 1 "$detail"
    return
  fi
  o_ok=$(row_get "$ORACLE_ROW" ok)
  n_ok=$(row_get "$NATIVE_ROW" ok)
  m_ok=$(row_get "$m" ok)
  if [ "$o_ok" = 1 ]; then
    check_keys "$ORACLE_ROW" "oracle decode $case" ok kind nCell cells
  else
    check_keys "$ORACLE_ROW" "oracle decode $case" ok
  fi
  if [ "$n_ok" = 1 ]; then
    check_keys "$NATIVE_ROW" "native decode $case" ok kind nCell cells
  else
    check_keys "$NATIVE_ROW" "native decode $case" ok
  fi
  if [ "$m_ok" = 1 ]; then
    check_keys "$m" "model decode $case" ok kind nCell cells reads
  elif [ "$(row_get "$m" error)" = varintOverflow ]; then
    check_keys "$m" "model decode $case" ok kind nCell cells attempt error
  else
    check_keys "$m" "model decode $case" ok kind nCell cells error
  fi
  if [ "$o_ok" != "$n_ok" ] || [ "$o_ok" != "$m_ok" ]; then
    detail="ok: model=$m_ok oracle=$o_ok native=$n_ok"
    report_case btree_decoder "$case" 1 "$detail"
    return
  fi
  if [ "$o_ok" = 1 ]; then
    if [ "$(row_get "$ORACLE_ROW" kind)" != "$(row_get "$NATIVE_ROW" kind)" ] ||
       [ "$(row_get "$ORACLE_ROW" kind)" != "$(row_get "$m" kind)" ] ||
       [ "$(row_get "$ORACLE_ROW" nCell)" != "$(row_get "$NATIVE_ROW" nCell)" ] ||
       [ "$(row_get "$ORACLE_ROW" nCell)" != "$(row_get "$m" nCell)" ] ||
       ! cells_equal "$(row_get "$ORACLE_ROW" cells)" "$(row_get "$NATIVE_ROW" cells)" ||
       ! cells_equal "$(row_get "$ORACLE_ROW" cells)" "$(row_get "$m" cells)"; then
      detail="kind/nCell/cells: model=$(row_get "$m" kind)/$(row_get "$m" nCell)/$(row_get "$m" cells) oracle=$(row_get "$ORACLE_ROW" kind)/$(row_get "$ORACLE_ROW" nCell)/$(row_get "$ORACLE_ROW" cells) native=$(row_get "$NATIVE_ROW" kind)/$(row_get "$NATIVE_ROW" nCell)/$(row_get "$NATIVE_ROW" cells)"
      report_case btree_decoder "$case" 1 "$detail"
      return
    fi
  fi
  report_case btree_decoder "$case" 0 ""
}

# --- generated Lean -------------------------------------------------------

run_lean() {
  local unit=$1 file out err
  file=$WORK/lean/$unit.lean
  out=$WORK/lean/$unit.out
  err=$WORK/lean/$unit.err
  if ! "$LAKE" env lean --run "$file" > "$out" 2> "$err"; then
    printf '%s\n' "--- $out" >&2
    tail -n 40 -- "$out" >&2
    printf '%s\n' "--- $err" >&2
    tail -n 40 -- "$err" >&2
    die_setup "generated Lean failed for $unit"
  fi
  MODEL=()
  local line u c rest count=0 kind
  case "$unit" in
    wal_checksum) kind=checksum ;;
    wal_decoder) kind=frame ;;
    btree_decoder) kind=decode ;;
    *) die_setup "unknown unit $unit" ;;
  esac
  while IFS= read -r line; do
    [ -n "$line" ] || continue
    read -r u c rest <<< "$line"
    [ "$u" = "$kind" ] || die_setup "generated Lean printed an unexpected row for $unit: $line"
    MODEL[$c]=$line
    count=$((count + 1))
  done < "$out"
  [ "$count" -gt 0 ] || die_setup "generated Lean printed no rows for $unit"
}

lean_checksum() {
  local file=$WORK/lean/wal_checksum.lean line case big sa sb len hex order
  {
    cat <<'EOF'
import Sealean.Sqlite.Wal.Spec

set_option maxRecDepth 2000000
set_option maxHeartbeats 4000000

open Sealean.Sqlite.Wal

def row (name : String) (order : ByteOrder) (sa sb : Nat) (bs : List UInt8) : IO Unit := do
  let c := extend order ⟨sa, sb⟩ bs
  IO.println s!"checksum {name} a={c.a} b={c.b}"

def main : IO Unit := do
EOF
    for line in "${CK_LINES[@]}"; do
      IFS=$'\t' read -r case big sa sb len hex <<< "$line"
      if [ "$big" -eq 0 ]; then order=.little; else order=.big; fi
      printf '  row "%s" %s %s %s %s\n' "$case" "$order" "$sa" "$sb" "$(lean_bytes "$hex")"
    done
  } > "$file"
}

lean_decoder() {
  local file=$WORK/lean/wal_decoder.lean line case big pagesize sa sb wal frame page
  {
    cat <<'EOF'
import Sealean.Sqlite.Wal.Spec

set_option maxRecDepth 2000000
set_option maxHeartbeats 4000000

open Sealean.Sqlite.Wal

def row (name : String) (wal hdr page : List UInt8) (sa sb : Nat) : IO Unit := do
  let f : Frame := ⟨wal, hdr, page⟩
  let o := observe ⟨sa, sb⟩ f
  let okStr := if o.accepted then "1" else "0"
  let pageStr := match o.pageNo with | some n => toString n | none => "-"
  let dbStr := match o.dbSize with | some n => toString n | none => "-"
  let cksStr := match o.checksum with | some c => s!"{c.a},{c.b}" | none => "-"
  IO.println s!"frame {name} ok={okStr} page={pageStr} dbsize={dbStr} cks={cksStr}"

def main : IO Unit := do
EOF
    for line in "${WD_LINES[@]}"; do
      IFS=$'\t' read -r case big pagesize sa sb wal frame page <<< "$line"
      printf '  row "%s" %s %s %s %s %s\n' "$case" "$(lean_bytes "$wal")" "$(lean_bytes "$frame")" "$(lean_bytes "$page")" "$sa" "$sb"
    done
  } > "$file"
}

lean_btree() {
  local file=$WORK/lean/btree_decoder.lean line case pagesize usable slack alloc hex
  {
    cat <<'EOF'
import Sealean.Sqlite.Btree.Safety

set_option maxRecDepth 2000000
set_option maxHeartbeats 4000000

open Sealean.Sqlite.Btree

def kindName : PageKind → String
  | .intKeyLeaf => "intKeyLeaf"
  | .intKeyInterior => "intKeyInterior"
  | .indexLeaf => "indexLeaf"
  | .indexInterior => "indexInterior"

def errName : Corrupt → String
  | .badFlags => "badFlags"
  | .tooManyCells => "tooManyCells"
  | .badCellPointer => "badCellPointer"
  | .oversizeCell => "oversizeCell"
  | .shortRead => "shortRead"
  | .varintOverflow => "varintOverflow"

def cellsStr (cs : List CellExtent) : String :=
  if cs.isEmpty then "-" else String.intercalate ";" (cs.map (fun c => s!"{c.off}:{c.size}"))

def readsStr (rs : List (Nat × Nat)) : String :=
  if rs.isEmpty then "-" else String.intercalate ";" (rs.map (fun r => s!"{r.1}:{r.2}"))

def mkPage (bs : List UInt8) (slack : Nat) (hlen : 512 + slack ≤ bs.length) : Page :=
  Page.mk bs 512 512 slack (by decide) (by decide) (by decide) (by decide) hlen

def varintOff (kind : PageKind) (ptr : Nat) : Nat :=
  match kind with
  | .intKeyInterior => ptr + 4
  | .indexInterior => ptr + 4
  | _ => ptr

def attemptOf (p : Page) : Option (Nat × Nat) :=
  match readByte p 0 with
  | none => none
  | some b =>
      match decodeFlags b.toNat with
      | none => none
      | some k =>
          match cellPointers p (8 + kindChildPtrSize k) 1 with
          | some (ptr :: _) => some (varintReadExtent p (varintOff k ptr))
          | _ => none

def row (name : String) (p : Page) : IO Unit :=
  match decode p with
  | .ok d =>
      IO.println s!"decode {name} ok=1 kind={kindName d.state.kind} nCell={d.state.nCell} cells={cellsStr d.state.cells} reads={readsStr d.reads}"
  | .error e =>
      let attempt :=
        if e = Corrupt.varintOverflow then
          match attemptOf p with
          | some (off, len) => s!" attempt={off}:{len}"
          | none => ""
        else ""
      IO.println s!"decode {name} ok=0 kind=- nCell=- cells=-{attempt} error={errName e}"

def main : IO Unit := do
EOF
    for line in "${BT_LINES[@]}"; do
      IFS=$'\t' read -r case pagesize usable slack alloc hex <<< "$line"
      printf '  row "%s" (mkPage %s %s (by decide))\n' "$case" "$(lean_bytes "$hex")" "$slack"
    done
  } > "$file"
}

# --- unit preparation -----------------------------------------------------

prepare_checksum() {
  local line case big sa sb len hex dir
  for line in "${CK_LINES[@]}"; do
    IFS=$'\t' read -r case big sa sb len hex <<< "$line"
    dir=$WORK/wal_checksum/$case
    mkdir -p -- "$dir" || die_setup "cannot create $dir"
    gen_checksum_c "$case" "$big" "$sa" "$sb" "$len" "$hex" > "$dir/case.c"
  done
}

prepare_decoder() {
  local line case big pagesize sa sb wal frame page dir
  for line in "${WD_LINES[@]}"; do
    IFS=$'\t' read -r case big pagesize sa sb wal frame page <<< "$line"
    dir=$WORK/wal_decoder/$case
    mkdir -p -- "$dir" || die_setup "cannot create $dir"
    gen_decoder_c "$case" "$big" "$pagesize" "$sa" "$sb" "$wal" "$frame" "$page" > "$dir/case.c"
  done
}

prepare_btree() {
  local line case pagesize usable slack alloc hex dir
  for line in "${BT_LINES[@]}"; do
    IFS=$'\t' read -r case pagesize usable slack alloc hex <<< "$line"
    dir=$WORK/btree_decoder/$case
    mkdir -p -- "$dir" || die_setup "cannot create $dir"
    gen_btree_c "$case" "$slack" "$alloc" "$hex" > "$dir/case.c"
  done
}

# --- unit execution -------------------------------------------------------

run_checksum() {
  local line case big sa sb len hex dir
  prepare_checksum
  lean_checksum
  run_lean wal_checksum
  for line in "${CK_LINES[@]}"; do
    IFS=$'\t' read -r case big sa sb len hex <<< "$line"
    dir=$WORK/wal_checksum/$case
    run_oracle "$dir" ""
    run_native "$dir" "$root/c/sqlite"
    compare_checksum "$case"
  done
}

run_decoder() {
  local line case big pagesize sa sb wal frame page dir
  prepare_decoder
  lean_decoder
  run_lean wal_decoder
  for line in "${WD_LINES[@]}"; do
    IFS=$'\t' read -r case big pagesize sa sb wal frame page <<< "$line"
    dir=$WORK/wal_decoder/$case
    run_oracle "$dir" ""
    run_native "$dir" "$root/c/sqlite"
    compare_decoder "$case"
  done
}

run_btree() {
  local line case pagesize usable slack alloc hex dir inc extra
  prepare_btree
  lean_btree
  run_lean btree_decoder
  inc=$root/c/sqlite-btree
  extra=""
  if [ "$NEGATIVE" -eq 1 ]; then
    inc=$WORK/negative
    extra="-I $WORK/negative"
  fi
  for line in "${BT_LINES[@]}"; do
    IFS=$'\t' read -r case pagesize usable slack alloc hex <<< "$line"
    dir=$WORK/btree_decoder/$case
    run_oracle "$dir" "$extra"
    run_native "$dir" "$inc"
    compare_btree "$case"
  done
}

# --- negative control -----------------------------------------------------

prepare_negative() {
  local copy=$WORK/negative/btree_pin.c count
  mkdir -p -- "$WORK/negative" || die_setup "cannot create $WORK/negative"
  cp -- "$BTREE_PIN" "$copy" || die_setup "cannot copy $BTREE_PIN"
  count=$(grep -Fc -- "$MUTATION_SITE" "$copy")
  [ "$count" -eq 1 ] || die_setup "mutation site appears $count times in $BTREE_PIN, expected exactly 1"
  sed -i "s/$MUTATION_SITE/$MUTATION_BYTES/" "$copy" || die_setup "cannot mutate the copy"
  [ "$(grep -Fc -- "$MUTATION_BYTES" "$copy")" -eq 1 ] || die_setup "mutation was not applied exactly once"
  [ "$(grep -Fc -- "$MUTATION_SITE" "$copy")" -eq 0 ] || die_setup "mutation left the original guard"
}

check_negative_result() {
  local key ok=1
  for key in "${REG_KEYS[@]}"; do
    if [ -z "${NEG_OBSERVED[$key]+x}" ]; then
      fail_row negative "registered divergence $key was not observed"
      ok=0
      break
    fi
  done
  if [ "$ok" -eq 1 ] && [ "$NEG_FOUND" -ne 1 ]; then
    fail_row negative "the mutated projection did not produce the btree_decoder lookahead divergence"
    ok=0
  fi
  if [ "$ok" -eq 1 ]; then
    pass_row negative
  fi
}

# --- main -----------------------------------------------------------------

load_corpus
load_triage

if [ "$NEGATIVE" -eq 1 ]; then
  prepare_negative
fi

run_checksum
run_decoder
run_btree

if [ "$NEGATIVE" -eq 1 ]; then
  check_negative_result
  if [ "$(sha256sum -- "$BTREE_PIN" | cut -d' ' -f1)" != "$BTREE_PIN_SHA" ]; then
    fail_row negative "the tracked btree projection changed during the run"
  fi
else
  observed_sorted=$(for k in "${!OBSERVED[@]}"; do printf '%s\n' "$k"; done | LC_ALL=C sort)
  registry_sorted=$(printf '%s\n' "${REG_KEYS[@]}" | LC_ALL=C sort)
  observed_sorted=${observed_sorted%$'\n'}
  registry_sorted=${registry_sorted%$'\n'}
  if [ "$observed_sorted" = "$registry_sorted" ]; then
    pass_row triage
  else
    fail_row triage "observed divergences and the registry differ: observed [$(printf '%s' "$observed_sorted" | tr '\n' ' ')] registry [$(printf '%s' "$registry_sorted" | tr '\n' ' ')]"
  fi
fi

summarize
