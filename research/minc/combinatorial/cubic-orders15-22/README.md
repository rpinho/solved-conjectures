# Cubic permanent comparisons at orders 15 through 22

For Minc's Conjecture 24, every minimizer of the permanent over nonnegative integer matrices with line sum three is binary at every order from 15 through 22. For Problem 11, explicit binary matrices beat all cubic binary circulants at each order from 15 through 22. The binary witness values are upper bounds on the unrestricted minima. [Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Problem 11](https://yair-lavi.com/mincs-list/problem-11/index.html).

| Order | Binary witness | Circulant minimum | Nonbinary lower bound |
| ---: | ---: | ---: | ---: |
| 15 | 288 | 304 | 320 |
| 16 | 392 | 417 | 428 |
| 17 | 527 | 581 | 570 |
| 18 | 714 | 809 | 760 |
| 19 | 967 | 1,105 | 1,015 |
| 20 | 1,308 | 1,537 | 1,355 |
| 21 | 1,768 | 2,064 | 1,808 |
| 22 | 2,406 | 2,953 | 2,410 |

## Nonbinary lower bound

For a cubic bipartite multigraph, let $P$ count perfect matchings with distinct copies of parallel edges. Voorhoeve's $u(m)$ is the minimum of $P$ at order $m$. His $v(m)$ is the minimum of $P-x$ over a graph and a specified edge copy, where $x$ counts perfect matchings using that copy. Lemmas 1 and 2 give $u(m)\ge\lceil 3v(m)/2\rceil$ and $v(m)\ge\lceil 4v(m-1)/3\rceil$. These apply to integer matrices and allow disconnected multigraphs. [Voorhoeve, §§2–3](https://ir.cwi.nl/pub/6832/6832D.pdf).

An entry of three is an isolated triple, which gives at least $3u(n-1)$. Otherwise, choose a double. Remove its two endpoints and connect their remaining neighbors by a marked edge copy. Those neighbors survive because neither removed vertex has another edge to the other removed vertex. The core stays cubic even if the new copy joins an already adjacent pair. Each core matching using the mark lifts once, using the two surviving outer edges of the gadget. Each one avoiding the mark lifts twice, by its choice of double copy. Thus the expanded board has permanent $P+(P-x)$, at least $u(n-1)+v(n-1)$. Both cases give at least $\lceil 5v(n-1)/2\rceil$. Iterating the integer recurrence from the exact value $v(10)=40$ yields the last column of the table. The suppression identity was also used in the earlier exact census of nonbinary minima at orders 13 and 14. [Earlier finite result](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7397632767).

## Exact minimum after deleting one edge at order 10

Two searches give $v(10)=40$. The marked search enumerates matrices of line sum three with rows and columns in decreasing lexicographic order. Such a representative exists in every orbit because the row-major lexicographic maximum cannot contain a row or column inversion. For each positive entry the permanent after decrementing it by one is the full permanent minus the corresponding complementary minor. Forward and backward subset counts give all these minors from the same matching recursion. The least values after deleting one copy are 40 from a binary board and 42 from a nonbinary board. The program visits 76,156 binary and 3,165,150 nonbinary representatives, with possible duplicates within orbits.

The direct search starts with margins $(2,3,\ldots,3)$ on both sides. Adding one at the intersection of the deficient row and column recovers a cubic matrix, so it covers the same class as the marked search. Row and column permutations first move the deficient positions to zero. The row-major maximum among permutations fixing those positions then sorts the remaining rows and columns lexicographically. The program builds each row against residual column caps and preserves the ordering by comparing entries within each block of columns with equal prefixes. The total row mass exhausts those caps on completion. The direct search visits 86,248 binary and 4,197,454 nonbinary representatives and also returns 40 and 42. Here the classification describes the matrix after the decrement. Direct Ryser sums check the attaining matrices from both searches. [Marked replay output](avoid10.txt) · [Direct replay output](deficient10.txt).

## Exact replay

The witness masks and minimizing circulant shifts are in [growth.txt](growth.txt). Bit zero represents column zero. The witnesses grow from the previously checked binary order-14 matrix of permanent 212. Each extension removes two disjoint edges, joins their left endpoints to a new right vertex, joins their right endpoints to a new left vertex, and joins the new pair. Searching every pair from the preceding witness gives the next explicit matrix. The exact comparison is made on those matrices.

A shift of the support of a circulant permutes columns, so every cubic circulant is represented by a three-element support $`\{0,a,b\}`$ with $1\le a<b<n$. The subset DP and Ryser replays check all such supports, including disconnected examples at composite orders. The Ryser replay groups column subsets into cyclic orbits, whose terms are equal by invariance under simultaneous shifts. The total absolute weight of all terms is bounded by $6^n$, which fits in signed 64 bits for these orders. An independent adaptive matching recursion supplied by Claude Sonnet 5.5 reproduced the witness margins and both sets of permanent values. That replay also skips duplicate supports using simultaneous multiplication of row and column indices by a unit and support translation. The two local enumeration passes check all translation representatives directly.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror exact.cpp -o exact
c++ -std=c++17 -O3 -Wall -Wextra -Werror verify.cpp -o verify
c++ -std=c++17 -O3 -Wall -Wextra -Werror sonnet.cpp -o sonnet
./exact > growth.txt
./verify < growth.txt > exact-verification.txt
awk '/^witness/ {$1=""; $3=""; print}' growth.txt | ./sonnet > sonnet-exact.txt
cc -std=c17 -O3 -Wall -Wextra -Werror avoid.c -o avoid
cc -std=c17 -O3 -Wall -Wextra -Werror deficient.c -o deficient
./avoid 10 3 > avoid10.txt
./deficient 10 3 > deficient10.txt
python3 verify_table.py
```

Lavi's Problem 11 table gives cubic comparisons through order 14, including a beater at order 14, and an asymptotic result for fixed degree. The finite comparisons here concern the subsequent eight orders. [Lavi's Problem 11 progress](https://yair-lavi.com/mincs-list/problem-11/index.html).

[Independent referee and scope](REFEREE.md).
