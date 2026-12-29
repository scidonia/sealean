#!/usr/bin/env bash
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$here"

python3 scripts/gen_fixture.py

fixtures=(
  "parquet_core parquet_core.expected"
  "parquet_dict_snappy parquet_dict_snappy.expected"
  "parquet_dict_snappy_v2 parquet_dict_snappy.expected"
)

cc_list=(gcc clang)
for cc in "${cc_list[@]}"; do
  out="/tmp/parquet_reader_${cc}"
  "$cc" -std=c11 -Wall -Wextra -Werror -O2 \
    c/parquet_read.c c/parquet_main.c -o "$out"
  for entry in "${fixtures[@]}"; do
    set -- $entry
    fixture="$1"
    expected="$2"
    "$out" "fixtures/${fixture}.parquet" > "/tmp/${fixture}_${cc}.actual"
    diff -u "fixtures/${expected}" "/tmp/${fixture}_${cc}.actual"
    echo "PASS: $cc $fixture matches expected relation"
  done
  if "$out" /dev/null >/dev/null 2>&1; then
    echo "$cc: empty input was not rejected" >&2
    exit 1
  fi
  echo "PASS: $cc reader refuses empty input"
done

# A truncated file must be refused.
head -c 100 fixtures/parquet_dict_snappy.parquet > /tmp/parquet_truncated.parquet
if /tmp/parquet_reader_gcc /tmp/parquet_truncated.parquet >/dev/null 2>&1; then
  echo "truncated file was not rejected" >&2
  exit 1
fi
echo "PASS: truncated dictionary file refused"

# Build the Lean specification and executable checks.
lake build
for entry in "${fixtures[@]}"; do
  set -- $entry
  fixture="$1"
  expected="$2"
  lake exe parquetCheck "fixtures/${fixture}.parquet" > "/tmp/${fixture}_lean.actual"
  diff -u "fixtures/${expected}" "/tmp/${fixture}_lean.actual"
  echo "PASS: Lean $fixture matches expected relation"
done
if lake exe parquetCheck /tmp/parquet_truncated.parquet >/dev/null 2>&1; then
  echo "Lean parser accepted a truncated file" >&2
  exit 1
fi
echo "PASS: Lean parser refuses truncated input"

# Build the C SQL engine and exercise it against the Lean parser and model.
for cc in "${cc_list[@]}"; do
  "$cc" -std=c11 -Wall -Wextra -Werror -O2 \
    c/parquet_read.c c/sql.c c/sql_main.c -lm -o "/tmp/parquet_sql_${cc}"
done

check_sql_case() {
  local format="$1"
  local sql="$2"
  local expected="$3"
  /tmp/parquet_sql_gcc --table core=fixtures/parquet_core.parquet \
    --format "$format" "$sql" > /tmp/sql_gcc.actual
  /tmp/parquet_sql_clang --table core=fixtures/parquet_core.parquet \
    --format "$format" "$sql" > /tmp/sql_clang.actual
  diff -u /tmp/sql_gcc.actual /tmp/sql_clang.actual
  lake exe parquetSql --table core=fixtures/parquet_core.parquet \
    --format "$format" "$sql" > /tmp/sql_lean.actual
  diff -u /tmp/sql_gcc.actual /tmp/sql_lean.actual
  if [ "$expected" != "$(cat /tmp/sql_gcc.actual)" ]; then
    echo "SQL expected output mismatch for: $sql" >&2
    diff -u <(printf '%s\n' "$expected") /tmp/sql_gcc.actual || true
    exit 1
  fi
  echo "PASS: SQL $format: $sql"
}

check_sql_case csv "SELECT 1 + 2 * 3 AS answer" $'answer\n7'
check_sql_case csv \
  "SELECT name, score FROM core WHERE score IS NOT NULL ORDER BY score DESC LIMIT 2" \
  $'name,score\ncarol,3.5\nalice,1.5'
check_sql_case jsonl \
  "SELECT active, COUNT(*) AS n, SUM(id) AS total FROM core GROUP BY active ORDER BY active" \
  $'{"active":false,"n":2,"total":6}\n{"active":true,"n":2,"total":4}'
check_sql_case csv \
  "SELECT name, COALESCE(note, 'none') AS note FROM core WHERE name LIKE 'a%' OR id BETWEEN 3 AND 4 ORDER BY id" \
  $'name,note\nalice,a\ncarol,ccc\ndave,'
check_sql_case csv \
  "SELECT name FROM core WHERE id IN (1, 3, NULL) AND active = true ORDER BY name" \
  $'name\nalice\ncarol'
check_sql_case jsonl \
  "SELECT id, CAST(score AS TEXT) AS score_text FROM read_parquet('fixtures/parquet_core.parquet') WHERE id = 4" \
  $'{"id":4,"score_text":"-2"}'

# The C SQL CLI reads a command from stdin and from a file as well.
printf 'SELECT 40 + 2 AS answer\n' > /tmp/sealean_sql_input.sql
if [ "$(/tmp/parquet_sql_gcc < /tmp/sealean_sql_input.sql)" != $'answer\n42' ]; then
  echo "SQL stdin query failed" >&2
  exit 1
fi
if [ "$(/tmp/parquet_sql_gcc -f /tmp/sealean_sql_input.sql --format jsonl)" != '{"answer":42}' ]; then
  echo "SQL file query failed" >&2
  exit 1
fi
if /tmp/parquet_sql_gcc "SELECT FROM core" >/dev/null 2>&1; then
  echo "invalid SQL was accepted" >&2
  exit 1
fi
if lake exe parquetSql "SELECT FROM core" >/dev/null 2>&1; then
  echo "Lean SQL parser accepted invalid SQL" >&2
  exit 1
fi
echo "PASS: SQL stdin, file, and refusal cases"

# If the sibling sqrl fixture is present, use it as an external Snappy +
# dictionary + multiple-row-group corpus and require C/Lean agreement.
people="${SQRL_FIXTURE:-../../../sqrl/fixtures/people.parquet}"
if [ -f "$people" ]; then
  /tmp/parquet_reader_gcc "$people" > /tmp/people_gcc.actual
  /tmp/parquet_reader_clang "$people" > /tmp/people_clang.actual
  diff -u /tmp/people_gcc.actual /tmp/people_clang.actual
  lake exe parquetCheck "$people" > /tmp/people_lean.actual
  diff -u /tmp/people_gcc.actual /tmp/people_lean.actual
  echo "PASS: external sqrl people.parquet C/Lean agreement"

  people_query="SELECT department, COUNT(*) AS n, AVG(salary) AS avg_salary FROM people WHERE active = true GROUP BY department HAVING COUNT(*) >= 1 ORDER BY n DESC, department LIMIT 3"
  for cc in "${cc_list[@]}"; do
    "/tmp/parquet_sql_${cc}" --table people="$people" --format jsonl "$people_query" \
      > "/tmp/people_sql_${cc}.actual"
  done
  diff -u /tmp/people_sql_gcc.actual /tmp/people_sql_clang.actual
  lake exe parquetSql --table people="$people" --format jsonl "$people_query" \
    > /tmp/people_sql_lean.actual
  diff -u /tmp/people_sql_gcc.actual /tmp/people_sql_lean.actual
  echo "PASS: external sqrl people.parquet SQL C/Lean agreement"
fi
