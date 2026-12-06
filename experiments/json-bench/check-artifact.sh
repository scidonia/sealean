#!/usr/bin/env bash
# Check the recorded artifact identity of the JSON benchmark.
#
# The record is experiments/json-bench/artifact-identity.tsv. Every row has a
# class:
#
#   repo     -- recomputed from tracked files in this repository
#   git      -- recomputed from lean-llvm git objects at the recorded commit
#   runtime  -- recomputed by running the reproduced binary or reading the rerun
#               TSV (ns is host-dependent and never compared)
#   recorded -- a transcription or observation that cannot be recomputed; the
#               script checks presence and the required literal values only, and
#               never reports it as verified
#
# Default and --repo-only check every repo row, validate the record's key set,
# uniqueness, classes and required literals, and print UNCHECKED for every row
# the selected inputs cannot reach. The other flags add external checks:
#
#   --lean-llvm DIR   git objects at the recorded commit (never the worktree)
#   --corpus DIR      an extracted corpus directory with manifest.tsv and gen.py
#   --binary PATH     the reproduced bench_flat; needs --corpus
#   --rerun PATH      results/flat-repro.tsv
#
# Exit 0 iff every selected check passed, 1 on any mismatch, 2 on a malformed
# record or unusable input. The script never writes the record and never uses
# the network.
set -uo pipefail
export LC_ALL=C

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
record=${ARTIFACT_RECORD:-$here/artifact-identity.tsv}

docs="api-64k config-16k dense-1m escaped-1m escaped-32k geo-64k log-64k nested-1m numeric-1m unicode-32k"

usage() {
  printf 'usage: %s [--repo-only] [--lean-llvm DIR] [--corpus DIR] [--binary PATH] [--rerun PATH]\n' "$0" >&2
}
die() { printf 'check-artifact: %s\n' "$*" >&2; exit 2; }

lean_dir=
corpus_dir=
binary_path=
rerun_path=
while [ $# -gt 0 ]; do
  case $1 in
    --repo-only) shift ;;
    --lean-llvm)
      [ $# -ge 2 ] && [ -n "$2" ] || { usage; die "--lean-llvm needs a directory"; }
      lean_dir=$2; shift 2 ;;
    --corpus)
      [ $# -ge 2 ] && [ -n "$2" ] || { usage; die "--corpus needs a directory"; }
      corpus_dir=$2; shift 2 ;;
    --binary)
      [ $# -ge 2 ] && [ -n "$2" ] || { usage; die "--binary needs a path"; }
      binary_path=$2; shift 2 ;;
    --rerun)
      [ $# -ge 2 ] && [ -n "$2" ] || { usage; die "--rerun needs a path"; }
      rerun_path=$2; shift 2 ;;
    -h|--help) usage; exit 0 ;;
    *) usage; die "unknown argument: $1" ;;
  esac
done

[ -r "$record" ] || die "no readable record at $record"

# --- the required key set, embedded so a deleted row cannot pass silently ---
required_raw=(
  "schema.version:repo"
  "record.producer-revision:recorded"
  "leanllvm.commit:git"
  "leanllvm.commit.tree:git"
  "leanllvm.kernel_json.tree:git"
  "producer.file.kernel/json/s1_block.c:git"
  "producer.file.kernel/json/entry.c:git"
  "producer.file.kernel/json/escape.c:git"
  "producer.file.kernel/json/utf8.c:git"
  "producer.file.kernel/json/tape_native.c:git"
  "producer.file.kernel/json/tape_flat.c:git"
  "producer.file.kernel/json/tape_flat_walk.c:git"
  "producer.file.kernel/json/tape_flat_walk_empty.c:git"
  "producer.header.kernel/json/s1_block.h:git"
  "producer.header.kernel/json/s1_block_impl.h:git"
  "producer.header.kernel/json/entry.h:git"
  "producer.header.kernel/json/escape.h:git"
  "producer.header.kernel/json/utf8.h:git"
  "producer.header.kernel/json/tape_native.h:git"
  "producer.header.kernel/json/tape_bodyscan.h:git"
  "producer.header.kernel/json/tape_sink.h:git"
  "producer.header.kernel/json/tape_flat.h:git"
  "producer.header.kernel/json/stage2.h:git"
  "producer.header.conditional.kernel/json/tape_pos.h:git"
  "producer.header.conditional.kernel/json/tape_deliver.h:git"
  "producer.included-source.kernel/json/tape_walk.c:git"
  "producer.included-source.kernel/json/stage2.c:git"
  "corpus.gen.py:git"
  "corpus.gen.max_depth:git"
  "corpus.gen.max_tokens:git"
  "corpus.manifest.path:git"
  "corpus.manifest.sha256:git"
  "corpus.document.api-64k.json.sha256:git"
  "corpus.document.config-16k.json.sha256:git"
  "corpus.document.dense-1m.json.sha256:git"
  "corpus.document.escaped-1m.json.sha256:git"
  "corpus.document.escaped-32k.json.sha256:git"
  "corpus.document.geo-64k.json.sha256:git"
  "corpus.document.log-64k.json.sha256:git"
  "corpus.document.nested-1m.json.sha256:git"
  "corpus.document.numeric-1m.json.sha256:git"
  "corpus.document.unicode-32k.json.sha256:git"
  "corpus.max-tags:git"
  "corpus.tags_vocabulary:recorded"
  "corpus.digest_vocabulary:recorded"
  "harness.file.experiments/json-bench/bench_flat.c:repo"
  "harness.file.experiments/json-bench/bench_simdjson.cc:repo"
  "harness.file.experiments/json-bench/bench_simdjson_od.cc:repo"
  "harness.file.experiments/json-bench/bench_yyjson.c:repo"
  "harness.file.experiments/json-bench/build.sh:repo"
  "harness.file.experiments/json-bench/run.sh:repo"
  "harness.file.experiments/json-bench/summary.py:repo"
  "harness.file.experiments/json-bench/results/matrix-cpu.tsv:repo"
  "harness.file.experiments/json-bench/reproduce-flat.sh:repo"
  "model.file.Sealean/Json/Walk.lean:repo"
  "model.file.Sealean/Json/Correct.lean:repo"
  "model.file.Sealean/Json/Main.lean:repo"
  "model.file.Sealean/Json/Artifact.lean:repo"
  "model.file.Sealean/Examples/FullGrammar.lean:repo"
  "model.file.Sealean/Json/Abi.lean:repo"
  "model.limits:repo"
  "model.limits.c-literal:repo"
  "model.limits.side_condition:recorded"
  "model.spec_correct:recorded"
  "model.status.ok:recorded"
  "model.c_walk_link:recorded"
  "build.cc:recorded"
  "build.cxx:recorded"
  "build.cc.version:recorded"
  "build.cflags.common:recorded"
  "build.cflags.tape_flat:recorded"
  "build.cflags.walk:recorded"
  "build.cflags.walk_nopol:recorded"
  "build.cflags.walk_pol:recorded"
  "build.cflags.walk_empty:recorded"
  "build.link.objects:recorded"
  "build.deps.simdjson.version:recorded"
  "build.deps.yyjson.version:recorded"
  "build.deps.yyjson.tarball.sha256:recorded"
  "build.deps.simdjson.identity:recorded"
  "binary.recipe:recorded"
  "binary.recipe.toolchain:recorded"
  "binary.bench_flat.sha256.reproduced:runtime"
  "binary.bench_flat.sha256.host-override:recorded"
  "binary.host-override.link-flags:recorded"
  "binary.bench_flat.sha256.buildsh-default:recorded"
  "binary.original.sha256:recorded"
  "binary.original.note:recorded"
  "rerun.tsv.path:recorded"
  "rerun.tsv.columns:recorded"
  "rerun.tsv.ns:recorded"
  "rerun.reps:runtime"
  "rerun.api-64k.status:runtime"
  "rerun.api-64k.count:runtime"
  "rerun.api-64k.digest:runtime"
  "rerun.config-16k.status:runtime"
  "rerun.config-16k.count:runtime"
  "rerun.config-16k.digest:runtime"
  "rerun.dense-1m.status:runtime"
  "rerun.dense-1m.count:runtime"
  "rerun.dense-1m.digest:runtime"
  "rerun.escaped-1m.status:runtime"
  "rerun.escaped-1m.count:runtime"
  "rerun.escaped-1m.digest:runtime"
  "rerun.escaped-32k.status:runtime"
  "rerun.escaped-32k.count:runtime"
  "rerun.escaped-32k.digest:runtime"
  "rerun.geo-64k.status:runtime"
  "rerun.geo-64k.count:runtime"
  "rerun.geo-64k.digest:runtime"
  "rerun.log-64k.status:runtime"
  "rerun.log-64k.count:runtime"
  "rerun.log-64k.digest:runtime"
  "rerun.nested-1m.status:runtime"
  "rerun.nested-1m.count:runtime"
  "rerun.nested-1m.digest:runtime"
  "rerun.numeric-1m.status:runtime"
  "rerun.numeric-1m.count:runtime"
  "rerun.numeric-1m.digest:runtime"
  "rerun.unicode-32k.status:runtime"
  "rerun.unicode-32k.count:runtime"
  "rerun.unicode-32k.digest:runtime"
  "matrix.tsv.header:repo"
  "matrix.tsv.data-rows:repo"
  "matrix.tsv.identity:recorded"
)

# --- read and validate the record -------------------------------------------
[ -f "$record" ] || die "record is not a regular file: $record"
mapfile -t rec_lines < "$record" || die "cannot read $record"
[ "${#rec_lines[@]}" -ge 2 ] || die "record has no data rows"
[ "${rec_lines[0]}" = "$(printf 'key\tvalue\tclass\tsource')" ] ||
  die "record header is not key<TAB>value<TAB>class<TAB>source"

declare -A val=() cls=() src=() want_class=()
declare -a rec_keys=()
for ((i = 1; i < ${#rec_lines[@]}; i++)); do
  line=${rec_lines[$i]}
  [ -z "$line" ] && die "blank record row at line $((i + 1))"
  IFS=$'\t' read -r k v c s <<<"$line"
  [ -n "${k:-}" ] || die "row $((i + 1)) has no key"
  [ -n "${v:-}" ] || die "row $((i + 1)) ($k) has no value"
  [ -n "${c:-}" ] || die "row $((i + 1)) ($k) has no class"
  [ -n "${s:-}" ] || die "row $((i + 1)) ($k) has no source"
  case $c in
    repo|git|runtime|recorded) ;;
    *) die "row $k has invalid class '$c'" ;;
  esac
  [ -z "${val[$k]:-}" ] || die "duplicate key: $k"
  val[$k]=$v; cls[$k]=$c; src[$k]=$s
  rec_keys+=("$k")
done

for e in "${required_raw[@]}"; do
  want_class[${e%:*}]=${e##*:}
done
for e in "${required_raw[@]}"; do
  key=${e%:*}
  [ -n "${val[$key]:-}" ] || die "missing required key: $key"
done
for k in "${rec_keys[@]}"; do
  [ -n "${want_class[$k]:-}" ] || die "unexpected key: $k"
done
for e in "${required_raw[@]}"; do
  key=${e%:*}; want=${e##*:}
  [ "${cls[$key]}" = "$want" ] ||
    die "class of $key is '${cls[$key]}', required '$want'"
done

# --- result bookkeeping -----------------------------------------------------
declare -A res=() det=() mise=() misg=() unc=()
mark_ok() { res[$1]=1; det[$1]=${2:-}; }
mark_mis() { mise[$1]=$2; misg[$1]=$3; unset "res[$1]"; }
mark_unc() {
  if [ -z "${res[$1]:-}" ] && [ -z "${mise[$1]:-}" ] && [ -z "${unc[$1]:-}" ]; then
    unc[$1]=$2
  fi
}
merge_ok() {
  if [ -z "${mise[$1]:-}" ]; then res[$1]=1; det[$1]=${2:-}; fi
}
merge_mis() { mise[$1]=$2; misg[$1]=$3; unset "res[$1]"; }
merge_cmp() {
  local key=$1 got=$2
  if [ "${val[$key]}" = "$got" ]; then merge_ok "$key" "$got"; else merge_mis "$key" "${val[$key]}" "$got"; fi
}
sha_of() { sha256sum -- "$1" 2>/dev/null | cut -d' ' -f1; }
sha_stdin() { sha256sum | cut -d' ' -f1; }

# --- repo class -------------------------------------------------------------
check_hash_row() {
  local key=$1 path=$2 got
  if [ ! -f "$path" ]; then merge_mis "$key" "${val[$key]}" absent; return; fi
  got=$(sha_of "$path")
  merge_cmp "$key" "$got"
}

check_flags() {
  local key=$1 value=$2 tok bad=0
  local btext rtext
  btext=$(cat "$here/build.sh" 2>/dev/null) || { merge_mis "$key" "readable build.sh" absent; return; }
  rtext=$(cat "$here/reproduce-flat.sh" 2>/dev/null) || { merge_mis "$key" "readable reproduce-flat.sh" absent; return; }
  for tok in $value; do
    [ "$tok" = "<src>" ] && continue
    case $btext in *"$tok"*) ;; *) bad=1 ;; esac
    case $rtext in *"$tok"*) ;; *) bad=1 ;; esac
  done
  if [ "$bad" = 0 ]; then
    mark_ok "$key" "flag tokens present in build.sh and reproduce-flat.sh"
  else
    merge_mis "$key" "every flag token in build.sh and reproduce-flat.sh" "a token is absent"
  fi
}

link_invocation() {
  awk '/bench_flat\.c/ {inlink=1} inlink {print} inlink && /bench_flat"/ {exit}' "$1"
}

check_object_order() {
  local key=$1 objs=$2 seg tok pos rest ok tail
  for seg in "$(link_invocation "$here/build.sh")" "$(link_invocation "$here/reproduce-flat.sh")"; do
    pos=0; ok=1
    for tok in $objs; do
      rest=${seg:pos}
      case $rest in
        *"$tok"*)
          tail=${rest#*"$tok"}
          pos=$((pos + ${#rest} - ${#tail})) ;;
        *) ok=0; break ;;
      esac
    done
    if [ "$ok" = 0 ]; then
      merge_mis "$key" "recorded object order in the link command" "objects absent or out of order"
      return
    fi
  done
  mark_ok "$key" "object order present in build.sh and reproduce-flat.sh"
}

for e in "${required_raw[@]}"; do
  key=${e%:*}
  [ "${cls[$key]}" = repo ] || continue
  case $key in
    schema.version)
      if [ "${val[$key]}" = 1 ]; then mark_ok "$key" 1; else merge_mis "$key" 1 "${val[$key]}"; fi ;;
    harness.file.*) check_hash_row "$key" "$root/${key#harness.file.}" ;;
    model.file.*) check_hash_row "$key" "$root/${key#model.file.}" ;;
    model.limits|model.limits.c-literal|matrix.tsv.header|matrix.tsv.data-rows) ;;
    *) merge_mis "$key" "a repo check" "none implemented" ;;
  esac
done

# model.limits against the bench_flat.c literal
bfc=$here/bench_flat.c
call=
[ -f "$bfc" ] && call=$(grep -m1 'leanllvm_json_tape_flat(data' "$bfc")
lit=
if [ -n "$call" ]; then
  lit=$(sed -nE 's/.*leanllvm_json_tape_flat\(data, \(uint64_t\)n, ([^,]+), ([^,]+), ([^,]+),.*/\1, \2, \3/p' <<<"$call")
fi
to_nat() {
  case $1 in
    *u\<\<*) printf '%s' $(( ${1%%u<<*} << ${1#*u<<} )) ;;
    *) printf '%s' $(( $1 )) ;;
  esac
}
if [ -z "$lit" ]; then
  merge_mis model.limits.c-literal "1u<<20, 128, 1u<<20" "absent from bench_flat.c"
  merge_mis model.limits "maxInput=1048576,maxDepth=128,maxTokens=1048576" "no C literal"
else
  if [ "${val[model.limits.c-literal]}" = "$lit" ] && grep -qF -- "$lit" "$bfc"; then
    mark_ok model.limits.c-literal "$lit"
  else
    merge_mis model.limits.c-literal "$lit" "${val[model.limits.c-literal]}"
  fi
  IFS=',' read -r t1 t2 t3 <<<"$lit"
  t1=${t1# }; t2=${t2# }; t3=${t3# }
  derived="maxInput=$(to_nat "$t1"),maxDepth=$(to_nat "$t2"),maxTokens=$(to_nat "$t3")"
  if [ "${val[model.limits]}" = "$derived" ]; then
    mark_ok model.limits "$derived"
  else
    merge_mis model.limits "$derived" "${val[model.limits]}"
  fi
fi

# matrix header and row shape
mx=$root/experiments/json-bench/results/matrix-cpu.tsv
if [ ! -f "$mx" ]; then
  merge_mis matrix.tsv.header "doc,arm,round,ns" absent
  merge_mis matrix.tsv.data-rows 90 absent
else
  fh=$(head -1 "$mx")
  derived_h=$(printf '%s' "$fh" | tr '\t' ',')
  if [ "$fh" = $'doc\tarm\tround\tns' ] && [ "$derived_h" = "${val[matrix.tsv.header]}" ]; then
    mark_ok matrix.tsv.header "$derived_h"
  else
    merge_mis matrix.tsv.header "doc,arm,round,ns" "$derived_h"
  fi
  mapfile -t mrows < <(tail -n +2 "$mx")
  declare -A mseen=() mdocs=() marms=() mrounds=()
  mvalid=1
  for row in "${mrows[@]}"; do
    IFS=$'\t' read -r md ma mr mns <<<"$row"
    if [ -z "${md:-}" ] || [ -z "${ma:-}" ] || [ -z "${mr:-}" ] || [ -z "${mns:-}" ]; then mvalid=0; continue; fi
    mseen["$md|$ma|$mr"]=1; mdocs[$md]=1; marms[$ma]=1; mrounds[$mr]=1
  done
  if [ "$mvalid" = 1 ] &&
     [ "${#mrows[@]}" = "${val[matrix.tsv.data-rows]}" ] &&
     [ "${#mrows[@]}" = 90 ] &&
     [ "${#mdocs[@]}" = 10 ] && [ "${#marms[@]}" = 3 ] &&
     [ "${#mrounds[@]}" = 3 ] && [ "${#mseen[@]}" = 90 ] &&
     [ "${marms[flat]:-}" = 1 ] && [ "${marms[simdjson]:-}" = 1 ] &&
     [ "${marms[yyjson]:-}" = 1 ] &&
     [ "${mrounds[1]:-}" = 1 ] && [ "${mrounds[2]:-}" = 1 ] && [ "${mrounds[3]:-}" = 1 ]; then
    mark_ok matrix.tsv.data-rows "90 rows"
  else
    merge_mis matrix.tsv.data-rows "${val[matrix.tsv.data-rows]}" "${#mrows[@]} rows or wrong shape"
  fi
fi

# build configuration rows: flag tokens in both runners, object order
for e in "${required_raw[@]}"; do
  key=${e%:*}
  case $key in
    build.cflags.*) check_flags "$key" "${val[$key]}" ;;
    build.link.objects) check_object_order "$key" "${val[$key]}" ;;
  esac
done

# required literal values on recorded rows
if [ "${val[binary.original.sha256]}" = unrecorded ]; then
  mark_ok binary.original.sha256 unrecorded
else
  merge_mis binary.original.sha256 unrecorded "${val[binary.original.sha256]}"
fi
case "${val[model.c_walk_link]}" in
  open*) mark_ok model.c_walk_link "open" ;;
  *) merge_mis model.c_walk_link "open ..." "${val[model.c_walk_link]}" ;;
esac

# --- git class --------------------------------------------------------------
commit=${val[leanllvm.commit]}
if [ -n "$lean_dir" ]; then
  [ -d "$lean_dir" ] || die "not a directory: $lean_dir"
  got_commit=$(git -C "$lean_dir" rev-parse --verify "${commit}^{commit}" 2>/dev/null) ||
    die "lean-llvm commit $commit is absent from $lean_dir"
  [ "$got_commit" = "$commit" ] || die "commit $commit resolves to $got_commit"

  for e in "${required_raw[@]}"; do
    key=${e%:*}
    [ "${cls[$key]}" = git ] || continue
    case $key in
      leanllvm.commit)
        mark_ok "$key" "$commit" ;;
      leanllvm.commit.tree)
        got=$(git -C "$lean_dir" rev-parse "${commit}^{tree}" 2>/dev/null) ||
          die "cannot read the tree of $commit"
        merge_cmp "$key" "$got" ;;
      leanllvm.kernel_json.tree)
        got=$(git -C "$lean_dir" rev-parse "$commit:kernel/json" 2>/dev/null) ||
          die "object absent at $commit: kernel/json"
        merge_cmp "$key" "$got" ;;
      producer.file.*|producer.header.*|producer.included-source.*)
        case $key in
          producer.file.*) p=${key#producer.file.} ;;
          producer.header.conditional.*) p=${key#producer.header.conditional.} ;;
          producer.header.*) p=${key#producer.header.} ;;
          producer.included-source.*) p=${key#producer.included-source.} ;;
        esac
        git -C "$lean_dir" cat-file -e "$commit:$p" 2>/dev/null ||
          die "object absent at $commit: $p"
        got=$(git -C "$lean_dir" show "$commit:$p" | sha_stdin)
        merge_cmp "$key" "$got" ;;
      corpus.*) ;;
      *) die "no git check implemented for $key" ;;
    esac
  done
fi

# --- corpus class (git objects or an extracted directory) -------------------
check_gen_constants() {
  local f=$1
  if grep -qx 'MAX_DEPTH = 128' "$f" && [ "${val[corpus.gen.max_depth]}" = 128 ]; then
    merge_ok corpus.gen.max_depth 128
  else
    merge_mis corpus.gen.max_depth 128 "not found in gen.py"
  fi
  if grep -qx 'MAX_TOKENS = 1048576' "$f" && [ "${val[corpus.gen.max_tokens]}" = 1048576 ]; then
    merge_ok corpus.gen.max_tokens 1048576
  else
    merge_mis corpus.gen.max_tokens 1048576 "not found in gen.py"
  fi
}

check_corpus_tree() {
  local dir=$1 man=$1/manifest.tsv got name bytes sha tags digest key fsz fs maxtags=0
  [ -f "$man" ] || die "corpus at $dir has no manifest.tsv"
  merge_cmp corpus.manifest.sha256 "$(sha_of "$man")"
  declare -A listed=()
  while IFS=$'\t' read -r name bytes sha tags digest; do
    [ "$name" = name ] && continue
    [ -n "$name" ] || continue
    listed[$name]=1
    if [ -n "$tags" ] && [ "$tags" -gt "$maxtags" ]; then maxtags=$tags; fi
    key="corpus.document.$name.sha256"
    [ -n "${val[$key]:-}" ] || die "corpus manifest lists an undocumented document: $name"
    if [ ! -f "$dir/$name" ]; then
      merge_mis "$key" "${val[$key]}" absent
      continue
    fi
    fsz=$(wc -c < "$dir/$name"); fsz=${fsz//[[:space:]]/}
    fs=$(sha_of "$dir/$name")
    if [ "$fsz" != "$bytes" ]; then merge_mis "$key" "bytes=$bytes" "bytes=$fsz"; fi
    if [ "$fs" != "$sha" ]; then merge_mis "$key" "manifest-sha=$sha" "sha=$fs"; fi
    merge_cmp "$key" "$fs"
  done < "$man"
  for d in $docs; do
    [ -n "${listed[$d.json]:-}" ] ||
      merge_mis "corpus.document.$d.json.sha256" "${val[corpus.document.$d.json.sha256]}" "absent from manifest"
  done
  merge_cmp corpus.max-tags "$maxtags"
  if [ -f "$dir/gen.py" ]; then
    merge_cmp corpus.gen.py "$(sha_of "$dir/gen.py")"
    check_gen_constants "$dir/gen.py"
  else
    mark_unc corpus.gen.py "gen.py not present in the corpus directory"
  fi
}

if [ -n "$lean_dir" ]; then
  mpath=${val[corpus.manifest.path]}
  cdir=$(dirname -- "$mpath")
  ctmp=$(mktemp -d) || die "mktemp failed"
  if ! git -C "$lean_dir" cat-file -e "$commit:$mpath" 2>/dev/null; then
    rm -rf "$ctmp"
    die "object absent at $commit: $mpath"
  fi
  git -C "$lean_dir" show "$commit:$mpath" > "$ctmp/manifest.tsv" || {
    rm -rf "$ctmp"; die "cannot read $commit:$mpath"
  }
  while IFS=$'\t' read -r cname _; do
    [ "$cname" = name ] && continue
    [ -n "$cname" ] || continue
    if ! git -C "$lean_dir" cat-file -e "$commit:$cdir/$cname" 2>/dev/null; then
      rm -rf "$ctmp"
      die "object absent at $commit: $cdir/$cname"
    fi
    git -C "$lean_dir" show "$commit:$cdir/$cname" > "$ctmp/$cname" || {
      rm -rf "$ctmp"; die "cannot read $commit:$cdir/$cname"
    }
  done < "$ctmp/manifest.tsv"
  if git -C "$lean_dir" cat-file -e "$commit:$cdir/gen.py" 2>/dev/null; then
    git -C "$lean_dir" show "$commit:$cdir/gen.py" > "$ctmp/gen.py" || {
      rm -rf "$ctmp"; die "cannot read $commit:$cdir/gen.py"
    }
  fi
  mark_ok corpus.manifest.path "$mpath"
  check_corpus_tree "$ctmp"
  rm -rf "$ctmp"
fi
if [ -n "$corpus_dir" ]; then
  [ -d "$corpus_dir" ] || die "not a directory: $corpus_dir"
  check_corpus_tree "$corpus_dir"
fi

# --- runtime class ----------------------------------------------------------
if [ -n "$binary_path" ]; then
  [ -n "$corpus_dir" ] || die "--binary requires --corpus"
  [ -f "$binary_path" ] && [ -x "$binary_path" ] || die "not an executable: $binary_path"
  bin_sha=$(sha_of "$binary_path")
  merge_cmp binary.bench_flat.sha256.reproduced "$bin_sha"
  merge_cmp rerun.reps 1
  for d in $docs; do
    if [ ! -f "$corpus_dir/$d.json" ]; then
      merge_mis "rerun.$d.status" "${val[rerun.$d.status]}" "absent $d.json"
      continue
    fi
    out=$("$binary_path" "$corpus_dir/$d.json" 1 2>/dev/null) || true
    status=$(sed -n 's/.*status=\([0-9]*\).*/\1/p' <<<"$out")
    count=$(sed -n 's/.*count=\([0-9]*\).*/\1/p' <<<"$out")
    digest=$(sed -n 's/.*digest=\([0-9a-f]*\).*/\1/p' <<<"$out")
    if [ -z "$status" ] || [ -z "$count" ] || [ -z "$digest" ]; then
      merge_mis "rerun.$d.status" "${val[rerun.$d.status]}" "run-failed"
      continue
    fi
    merge_cmp "rerun.$d.status" "$status"
    merge_cmp "rerun.$d.count" "$count"
    merge_cmp "rerun.$d.digest" "$digest"
  done
fi

if [ -n "$rerun_path" ]; then
  [ -r "$rerun_path" ] || die "cannot read rerun TSV: $rerun_path"
  hdr=$(head -1 "$rerun_path")
  [ "$hdr" = $'doc\tstatus\tcount\tdigest\tns' ] ||
    die "rerun TSV header is not doc<TAB>status<TAB>count<TAB>digest<TAB>ns"
  merge_cmp rerun.reps 1
  declare -A seen=()
  while IFS=$'\t' read -r doc status count digest ns; do
    [ "$doc" = doc ] && continue
    [ -n "$doc" ] || continue
    case " $docs " in *" $doc "*) ;; *)
      die "rerun TSV names an undocumented document: $doc" ;;
    esac
    if [ -n "${seen[$doc]:-}" ]; then
      merge_mis "rerun.$doc.status" "one row per document" "duplicate row"
      continue
    fi
    seen[$doc]=1
    merge_cmp "rerun.$doc.status" "$status"
    merge_cmp "rerun.$doc.count" "$count"
    merge_cmp "rerun.$doc.digest" "$digest"
  done < <(tail -n +2 "$rerun_path")
  for d in $docs; do
    [ -n "${seen[$d]:-}" ] ||
      merge_mis "rerun.$d.status" "${val[rerun.$d.status]}" "missing row"
  done
fi

# --- mark every key the selected inputs could not reach ---------------------
for e in "${required_raw[@]}"; do
  key=${e%:*}; c=${cls[$key]}
  [ -z "${res[$key]:-}" ] && [ -z "${mise[$key]:-}" ] && [ -z "${unc[$key]:-}" ] || continue
  case $c in
    git)
      case $key in
        corpus.manifest.path)
          mark_unc "$key" "git path; requires --lean-llvm" ;;
        corpus.*)
          mark_unc "$key" "requires --lean-llvm or --corpus" ;;
        *)
          mark_unc "$key" "requires --lean-llvm" ;;
      esac ;;
    runtime)
      case $key in
        binary.*) mark_unc "$key" "requires --binary" ;;
        *) mark_unc "$key" "requires --rerun or --binary" ;;
      esac ;;
    repo) mark_unc "$key" "not reached" ;;
    recorded) ;;
  esac
done

# --- report -----------------------------------------------------------------
verified=0 mismatched=0 unchecked_n=0 recorded_n=0
for e in "${required_raw[@]}"; do
  key=${e%:*}; c=${cls[$key]}
  if [ -n "${mise[$key]:-}" ]; then
    printf 'MISMATCH %s %s expected=%s got=%s\n' "$c" "$key" "${mise[$key]}" "${misg[$key]}"
    mismatched=$((mismatched + 1))
  elif [ -n "${res[$key]:-}" ]; then
    if [ "$c" = recorded ]; then
      printf 'RECORDED %s %s\n' "$key" "${val[$key]}"
      recorded_n=$((recorded_n + 1))
    else
      printf 'OK %s %s %s\n' "$c" "$key" "${det[$key]:-}"
      verified=$((verified + 1))
    fi
  elif [ "$c" = recorded ]; then
    printf 'RECORDED %s %s\n' "$key" "${val[$key]}"
    recorded_n=$((recorded_n + 1))
  else
    printf 'UNCHECKED %s %s (%s)\n' "$c" "$key" "${unc[$key]:-not selected}"
    unchecked_n=$((unchecked_n + 1))
  fi
done
printf 'summary: verified=%d mismatch=%d unchecked=%d recorded=%d\n' \
  "$verified" "$mismatched" "$unchecked_n" "$recorded_n"

[ "$mismatched" -eq 0 ] || exit 1
exit 0
