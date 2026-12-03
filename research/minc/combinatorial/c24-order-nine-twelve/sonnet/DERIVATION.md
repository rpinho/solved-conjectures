# Independent derivation (written before opening canonical.cpp)

Goal: min permanent over nonnegative integer n×n matrices with all row and column sums k; binary (0/1) and general classes; (n,k)=(9,4),(12,3).

## Symmetry
per(PAQ)=per(A) for permutation matrices P,Q, and per(A^T)=per(A). The class is closed under S_n x S_n (x transpose). So it suffices to enumerate one representative per orbit (orbit under S_n x S_n; transpose optionally merges orbits further, but orbit counts should be stated for the group used).

Canonical form: lexicographically minimal row-major string over all (P,Q). Complete reduction by orderly generation, row by row:
- Rows of the final matrix sorted (as vectors) in a fixed order; columns are then permuted.
- A prefix of r rows of a canonical matrix must itself be canonical among r-row matrices (min over column perms and row perms of the prefix), because the minimal string of the full matrix restricted to the first r rows is minimal for those rows given that any permutation of the first r rows/any column perm of the prefix extends to the full matrix by keeping the remaining rows. Hence pruning non-canonical prefixes is sound (never discards an orbit) provided the canonicality test is exact (test against all column perms, or equivalent with row selection), and the final full matrix is accepted only if fully canonical. Weaker pruning (only necessary conditions) is still sound; accepting non-canonical leaves only causes duplicates (harmless for the minimum, but orbit counts inflate).
- Column sums: during the prefix, column sums <= k; at the last row the row is forced = k - column sums (final row coverage: it must be a valid row with sum k, which is automatic if the n-1 prefix has row sums k and col sums<=k with total k(n-1)), so the last row is determined. Coverage check: the last row must be counted, not skipped.
- Sharding (by first/second-row choices or by prefix index) must partition the search with each prefix assigned to exactly one shard; reduction of min is min, of counts is sum.

## Permanent recurrence
Independent of any code: Ryser per(A)=sum_{S subset cols} (-1)^{n-|S|} prod_i sum_{j in S} a_ij, or the row-expansion DP over column subsets: f(S)=sum_{j in S} a_{|S|,j} f(S\{j}) (rows processed in order, S = set of used columns, |S|=row index). The DP uses only nonnegative additions (no cancellation), exact in 64-bit as per <= ... For regular matrices with row sums k, per <= k^n (here 4^9=262144, 3^12=531441), so int64 is ample. Each Ryser product is at most k^n and an alternating partial sum has absolute value at most 2^n k^n.

## Bounds
- per >= 1: A/k doubly stochastic, Birkhoff gives a permutation in support, so per>=1 (any such matrix has positive permanent).
- van der Waerden (Egorychev–Falikman): per >= k^n n!/n^n: (9,4): 245.538... -> >=246; (12,3): 28.6 -> >=29. So for (12,3) the minimum is >= 29 (integer), a check on the enumeration.
- Upper bound for any witness: per <= k^n; Bregman for binary: per <= (k!)^{n/k}.
- Block-diagonal candidates give small numbers: for (12,3), e.g. 4 copies of J_3 gives 6^4=1296 (large); minimal ones are expected to be spread, so no easy guess; the search must decide.

## Expectations on the code check
1. exact prefix canonicality (or sound necessary condition), 2. last row computed and counted, 3. binary vs nonbinary being separate runs of the same enumeration (binary = entries<=1) with separate minima, 4. shard reduction = min and sum, using int64/128 without overflow, 5. validate mode against brute force on small cases, e.g. known orbit counts of binary regular matrices for small n.
