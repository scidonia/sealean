#!/usr/bin/env python3
"""Summarise run.sh's TSV: median ns per (document, arm) and CPU-time ratios."""
import collections
import csv
import math
import statistics
import sys

path = sys.argv[1] if len(sys.argv) > 1 else "measure.tsv"
rows = list(csv.DictReader(open(path), delimiter="\t"))
by = collections.defaultdict(list)
for r in rows:
    by[(r["doc"], r["arm"])].append(float(r["ns"]))
docs = sorted({d for d, _ in by})
arms = ["flat", "simdjson", "yyjson"]
print(f"{'doc':14} " + " ".join(f"{a:>10}" for a in arms) +
      f" {'flat/simd':>10} {'flat/yy':>9}")
rs = []
ry = []
for d in docs:
    v = {a: statistics.median(by[(d, a)]) / 1e3 for a in arms}
    rs.append(v["flat"] / v["simdjson"])
    ry.append(v["flat"] / v["yyjson"])
    print(f"{d:14} " + " ".join(f"{v[a]:10.1f}" for a in arms) +
          f" {rs[-1]:10.3f} {ry[-1]:9.3f}")
geo = lambda xs: math.exp(sum(map(math.log, xs)) / len(xs))
print(f"geomean flat/simdjson={geo(rs):.3f} "
      f"flat/yyjson={geo(ry):.3f} "
      f"worst={max(rs):.3f}/{max(ry):.3f}")
