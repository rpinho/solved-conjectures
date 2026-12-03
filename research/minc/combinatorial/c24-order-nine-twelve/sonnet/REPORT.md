# Referee report: minimum permanent of k-regular nonnegative integer matrices

The [derivation](DERIVATION.md) preceded inspection of the [supplied C++ code](../referee.cpp). The [witness checker](witness_check.py) and the replay logs are included.

## Results (from canonical.cpp, replayed by me; clang++ -O2, no warnings)
| (n,k) | class | orbits (S_n x S_n) | min permanent | witness verified |
|---|---|---|---|---|
| (9,4)  | binary | 3,529 | **440** | yes |
| (9,4)  | nonbinary (some entry >=2) | 30,498,791 | **472** | yes |
| (12,3) | binary | 56,349 | **113** | yes |
| (12,3) | nonbinary (some entry >=2) | 3,155,782 | **137** | yes |

Overall minimum over all nonnegative matrices (binary or not): 440 at (9,4), 113 at (12,3); binary wins in both. Both consistent with my bounds: per>=1, and van der Waerden gives >=29 for (12,3).

## Process
- validate (n<=4, k<=4): brute-force labeled enumeration, orbit counts and minima all agree with the reduced search (validate.log), exit 0.
- Targets ran with 8+8 workers (run_9_4.log, run_12_3.log; ~210 s and ~185 s). Reruns with 6 and 10 workers gave byte-identical counts, minima and witnesses (rerun_compare.log), so shard reduction is consistent.
- witness_check.py: independent exact permanent via Glynn's formula (integer, different from the code's subset DP and Ryser), also checks row/column sums and binary/nonbinary class. All four witnesses: Glynn value equals claimed minimum (witness_check.log). The program also aborts unless its own Ryser matches.

## Code audit (read after writing derivation)
- Permanent: memoized subset DP, nonnegative additions in uint64, exact (per<=k^n). Cross-checked by Ryser at output and by the defining sum in validate.
- Canonicality: row-by-row orderly generation with column blocks refined by equal-row-prefix ties; the `greater` test rejects a prefix if some row subset gives a lexicographically larger profile. At the last row it tests the complete matrix. Merge sums counts correctly (record +1, then count-1).
- Final row: determined by column capacities (lo/hi bounds force it); counted in `record`.
- Sharding: prefixes at depth min(4,n-1) are collected, then claimed via an atomic counter; each prefix goes to exactly one worker; reduction is min plus sum.

## Strongest objection / scope caveats
1. **Coverage is evidenced, not proven.** The validation only reaches n<=4, far below n=9,12; the pruning rule (`greater` with block refinement, tie bounds on `hi`) is only exercised there on shallow depths. A bug that over-prunes only at depth>=5 would not be caught. Mitigations: orbit count is exactly the number of canonical forms in the small cases; results are identical across worker counts (rules out shard/threading error but not a systematic pruning error); witnesses are exactly verified, so the values are valid upper bounds. **Not ruled out:** that a smaller-permanent orbit was pruned. Lower-bound correctness (minimality) rests on the unproven completeness of the reduction. I did not run a second independent enumerator at n=9 or 12 (e.g. no orbit count by Burnside, no randomized sampling check); a cheap next step would be random labeled k-regular matrices canonicalized and checked against the minimum, and orbit-count check for n=5..6 against brute force (the validate limit n<=4 is hard-coded).
2. "Nonbinary" means at least one entry >=2, disjoint from binary; it is not the minimum over all matrices (that is the binary value here).
3. Orbit counts are under independent row and column permutations only, not transpose.
4. Integer overflow: ruled out (max permanent <= 4^9 and 3^12, uint64).
5. Clean-room status: I used no internet or outside sources; the numbers are not compared with literature from memory.

Nothing published; no one contacted.
