"""Merge split enumeration outputs: python3 merge.py out_file part1 part2 ...  (flags OR, counts summed)."""
import sys
acc = {}
for fn in sys.argv[2:]:
    for line in open(fn):
        t = line.split()
        key = tuple(map(int, t[:3])); fl = int(t[3])
        if key not in acc: acc[key] = [0, t[4], t[5], 0, {}]
        e = acc[key]; e[3] += int(t[6])
        for b in (1, 2, 4):
            if fl & b and not e[0] & b: e[0] |= b; e[4][b] = (t[4], t[5])
with open(sys.argv[1], 'w') as fh:
    for key in sorted(acc):
        e = acc[key]
        wit = e[4].get(4) or e[4].get(2) or e[4].get(1)
        fh.write("%d %d %d %d %s %s %d\n" % (key[0], key[1], key[2], e[0], wit[0], wit[1], e[3]))
