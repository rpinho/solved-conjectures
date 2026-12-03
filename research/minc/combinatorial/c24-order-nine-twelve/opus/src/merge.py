#!/usr/bin/env python3
"""Merge enum job outputs for one (n, k, maxent) and compare with the independent labeled count.
usage: merge.py n k maxent file...   (exact Python integers throughout)"""
import sys
import os
import re

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from labeled_count import count  # noqa: E402

n, k, maxent = map(int, sys.argv[1:4])
files = sys.argv[4:]
cls = {}
secs = []
jobs_seen = set()
canon_calls = canon_nodes = 0
maxnodes = 0
for fn in files:
    txt = open(fn).read()
    m = re.search(r"^RUN n=(\d+) k=(\d+) maxent=(\d+) split=(\d+) njobs=(\d+) job=(\d+) skiplast=(\d+) seconds=([\d.]+)", txt, re.M)
    assert m, f"incomplete output {fn}"
    assert (int(m[1]), int(m[2]), int(m[3])) == (n, k, maxent), fn
    njobs = int(m[5])
    jobs_seen.add(int(m[6]))
    secs.append(float(m[8]))
    c = re.search(r"^CANON calls=(\d+) nodes=(\d+) maxnodes=(\d+)", txt, re.M)
    canon_calls += int(c[1]); canon_nodes += int(c[2]); maxnodes = max(maxnodes, int(c[3]))
    for name in ("binary", "nonbinary"):
        cm = re.search(rf"^CLASS {name} count=(\d+) labeled=(\d+) min=(\S+) nmin=(\d+) max=(\S+)", txt, re.M)
        s = cls.setdefault(name, dict(count=0, labeled=0, min=None, nmin=0, argmin=None, max=None))
        s["count"] += int(cm[1]); s["labeled"] += int(cm[2])
        if cm[3] != "NA":
            mn = int(cm[3]); mx = int(cm[5])
            am = re.search(rf"^ARGMIN {name} (.*)$", txt, re.M)[1].split()
            if s["min"] is None or mn < s["min"]:
                s["min"], s["nmin"], s["argmin"] = mn, int(cm[4]), am
            elif mn == s["min"]:
                s["nmin"] += int(cm[4])
            s["max"] = mx if s["max"] is None else max(s["max"], mx)
assert jobs_seen == set(range(njobs)), f"missing jobs: {sorted(set(range(njobs)) - jobs_seen)}"

ref_total = count(n, k, maxent)
ref_bin = count(n, k, 1)
ref = {"binary": ref_bin, "nonbinary": ref_total - ref_bin}
print(f"MERGE n={n} k={k} maxent={maxent} jobs={len(files)} cpu_seconds_sum={sum(secs):.1f} "
      f"slowest_job={max(secs):.1f} canon_calls={canon_calls} canon_nodes={canon_nodes} max_nodes_one_test={maxnodes}")
for name in ("binary", "nonbinary"):
    s = cls[name]
    ok = "MATCH" if s["labeled"] == ref[name] else "MISMATCH"
    print(f"  {name}: representatives={s['count']} min_perm={s['min']} reps_attaining_min={s['nmin']} max_perm={s['max']}")
    print(f"  {name}: sum of orbit sizes={s['labeled']} independent labeled count={ref[name]} -> {ok}")
    if s["argmin"]:
        print(f"  {name}: attaining matrix rows: {' '.join(s['argmin'])}")
