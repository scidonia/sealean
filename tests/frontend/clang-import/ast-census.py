#!/usr/bin/env python3
"""Census the project-file nodes of Clang text AST dumps.

usage: ast-census.py SOURCE BUILD ASTDIR [--sample N] [--tsv]

Reads `<ASTDIR>/<unit>.ast.txt` (top-level dumps only; the repeated
`.fixed` copies R0's inventory left behind are ignored) and reports, per
unit, the node kinds whose resolved location lies in the source tree or the
build tree, plus a sample of their text lines.  This is an analysis aid for
the importer fixtures, not part of the importer.

`--tsv` prints the machine-readable census instead of the report: a
`unit\tkind\tcount` table with one row for every top-level unit and every
project kind, so a unit's absent kinds are explicit zeros.  The pinned
`census.tsv` is this mode's output.
"""
import os
import re
import sys
import collections

LINE = re.compile(r"^([|`\- ]*)([A-Z][A-Za-z]*) ")
LOC = re.compile(r"<([^<>]*)>")
QELEM = re.compile(r"([A-Za-z_]\w*) '([^']*)'")


def main():
    src, build, astdir = sys.argv[1:4]
    sample = 0
    if "--sample" in sys.argv:
        sample = int(sys.argv[sys.argv.index("--sample") + 1])
    tsv = "--tsv" in sys.argv
    srcdir = os.path.realpath(src) + "/"
    builddir = os.path.realpath(build) + "/"
    units = sorted(
        f[:-8]
        for f in os.listdir(astdir)
        if f.endswith(".ast.txt") and ".fixed" not in f
    )
    total = collections.Counter()
    allkinds = collections.Counter()
    project_kinds = collections.Counter()
    samples = []
    kind_samples = collections.defaultdict(list)
    ksamples = 0
    if "--kind-samples" in sys.argv:
        ksamples = int(sys.argv[sys.argv.index("--kind-samples") + 1])
    risk_rows = []
    per_unit = {}
    for unit in units:
        path = os.path.join(astdir, unit + ".ast.txt")
        cur_file = None
        counts = collections.Counter()
        nproj = 0
        for line in open(path, encoding="utf-8", errors="replace"):
            m = LINE.match(line)
            if not m:
                continue
            kind = m.group(2)
            allkinds[kind] += 1
            lm = LOC.search(line)
            if not lm:
                continue
            content = lm.group(1)
            if content in ("built-in", "invalid sloc") or content.startswith("scratch space"):
                continue
            first = content.split(",")[0].strip()
            mm = re.match(r"^(.*):(\d+):(\d+)$", first)
            if mm:
                f = mm.group(1)
                if f.startswith("/"):
                    cur_file = os.path.realpath(f)
                elif f in ("line", "col"):
                    pass
                else:
                    continue
            elif re.match(r"^col:\d+$", first):
                pass
            else:
                continue
            if not cur_file:
                continue
            rel = None
            if cur_file.startswith(srcdir):
                rel = cur_file[len(srcdir):]
            elif cur_file.startswith(builddir):
                rel = "generated/" + cur_file[len(builddir):]
            if rel is None:
                continue
            nproj += 1
            counts[kind] += 1
            text = line.rstrip("\n")
            if "typeof" in text:
                sugar = re.search(r"'([^']*)'", text)
                canon = re.search(r"'[^']*':'([^']*)'", text)
                risk_rows.append(
                    (unit, rel, "typeof", "canonical" if canon else "unresolved", text)
                )
            if "unnamed struct at" in text or "unnamed enum at" in text:
                risk_rows.append((unit, rel, "unnamed", "-", text))
            if kind in ("PredefinedExpr", "AtomicExpr", "RecoveryExpr"):
                risk_rows.append((unit, rel, kind, "-", text))
            project_kinds[kind] += 1
            if ksamples and len(kind_samples[kind]) < ksamples:
                kind_samples[kind].append((unit, rel, line.rstrip("\n")))
            if sample and len(samples) < sample:
                samples.append((unit, rel, line.rstrip("\n")))
        total[unit] = nproj
        per_unit[unit] = counts
        if not tsv:
            top = ", ".join(f"{k}:{v}" for k, v in counts.most_common(12))
            print(f"{unit}\t{nproj}\t{top}")
    if tsv:
        kind_order = sorted(project_kinds)
        print("unit\tkind\tcount")
        for unit in units:
            for kind in kind_order:
                print(f"{unit}\t{kind}\t{per_unit[unit][kind]}")
        return
    print("--- totals by unit ---")
    for unit, n in total.items():
        print(f"{unit}\t{n}")
    print("--- project kinds ---")
    for k, v in project_kinds.most_common():
        print(f"{k}\t{v}")
    print("--- all kinds (distinct {}) ---".format(len(allkinds)))
    for k, v in allkinds.most_common():
        print(f"{k}\t{v}")
    print("--- project risks ---")
    for unit, rel, what, note, text in risk_rows:
        print(f"{unit}\t{rel}\t{what}\t{note}\t{text}")
    if ksamples:
        print("--- kind samples ---")
        for kind in sorted(kind_samples):
            for unit, rel, text in kind_samples[kind]:
                print(f"{kind}\t{unit}\t{rel}\t{text}")
    if sample:
        print("--- samples ---")
        for unit, rel, text in samples:
            print(f"{unit}\t{rel}\t{text}")


if __name__ == "__main__":
    main()
