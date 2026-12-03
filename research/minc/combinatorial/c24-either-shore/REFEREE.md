# Independent checks

**Verdict: the two-shore comparison and the nine- and ten-column classifications hold.**

Claude Sonnet 5.5 wrote a separate square-cap enumeration. It orders the square incidence matrices in both directions and counts matchings through every cap edge using forward and backward subset counts. Its source counts match 3,352 and 14,323 ordered profiles at nine and ten columns. The 18 order-12 shards covered 7,609,065 square boards of order 12 and produced 76,470 ordered profiles for the eleven-column replacements with three distinct port rows. Combining the square profiles with the repeated-port reduction reproduced every replacement frontier and all source candidates awaiting a region check. Sonnet also rebuilt the matching formula and checked it by direct subset summation on 1,000 glued graphs through order 14. The lane compared the referee's rational polygon clipping with its integer-ray calculation at all 179 candidate regions. [Square enumerator](referee/src/enum.c) · [Exact cofactor identity replay](referee/src/verify_formulas.py) · [Profile comparison](compare-referee.log) · [Rational region comparison](compare_geometry.py).

Claude Opus 5.5 reconstructed the order-36 core. Two different frontier counting orders reproduced the cofactors and the expanded permanent 1,381,872. The verifier checked every one- or two-edge deletion and confirmed edge connectivity three by max-flow. The same computation confirms 679,936 for the cubic binary order-37 replacement, using 12 insertions into a 3-by-2 base. The referee also independently derived the opposite-role contradiction that proves strict descent on at least one side. [Independent order-37 replay](witness-referee/check_c24.py) · [Output](witness-referee/check_c24.out).

The same referee independently proved the repeated-port reduction and checked it by direct enumeration through eight replacement columns. The two-port grouping replay compared 160,350 rectangular representatives, including 60,671 whose suppression uses a double. The simple square graphs in this reduction may be disconnected, as the replacement is only required to be binary and cubic. [Independent repeated-port replay](witness-referee/check_repeated_ports.py) · [Output](witness-referee/check_repeated_ports.out).

The strongest scope caveat is that the two-shore theorem uses a finite cofactor classification. The exact regions for an individual shore allow arbitrary positive exterior weights. The explicit order-37 example realizes one strict failure region with a simple cubic exterior. The proof concerns a marked port of a 3-edge cut in a simple 3-edge-connected suppressed core, with both shore sizes in the specified range.

To rerun the independent comparison in this directory, compile the square enumerator and generate all profile files. The order-12 run can be split by passing a zero-based shard index and the total number of shards after the order. Combine shard outputs with [the merge script](referee/src/merge.py).

```sh
mkdir -p referee/out
cc -std=c17 -O3 referee/src/enum.c -o referee/enum
for order in 3 4 5 6 7 8 9 10 11 12; do
    ./referee/enum "$order" > "referee/out/prof_n$order.txt"
done
python3 compare_referee.py
python3 compare_geometry.py
```
