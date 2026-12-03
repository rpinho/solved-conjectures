# Exact permanent minima at (9,4) and (12,3)

Minc's Conjecture 24 says that among order-$`n`$ nonnegative integer matrices with every row and column sum $k$, the minimum permanent is attained by a binary matrix. Exhaustive enumeration settles the pairs $(9,4)$ and $(12,3)$:

| $(n,k)$ | Binary minimum | Nonbinary minimum | Gap |
| --- | ---: | ---: | ---: |
| $(9,4)$ | 440 | 472 | 32 |
| $(12,3)$ | 113 | 137 | 24 |

Every integer minimizer at these two pairs is binary. Cheon and Wanless tabulate the binary value at $(9,4)$, and Lavi gives the binary value at $(12,3)$ in his work on Problem 11. The new computations are the minima over nonbinary integer matrices. Lavi's Conjecture 24 page records all orders through seven and $(8,3)$. Earlier reports in issue 139 cover the rest of order eight and $(9,3)$, $(10,3)$ and $(11,3)$. The all-order conjecture remains open. [List statement](https://yair-lavi.com/mincs-list/conjecture-24/index.html) · [Cheon and Wanless, Table 1](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf#page=7) · [Lavi's Problem 11](https://yair-lavi.com/mincs-list/problem-11/index.html) · [Earlier finite cases](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7342596501).

## Search

The row-major lexicographic maximum of an orbit under independent row and column permutations has its rows and columns in nonincreasing lexicographic order, since swapping an inverted pair increases the reading at the first changed entry. `enum.c` builds rows with the remaining column sums as caps, keeps each row lexicographically at most the previous one, and sorts each block of columns with identical prefixes by the new entry. Every orbit therefore keeps at least one visited representative, and some orbits are visited more than once. The subset dynamic program for the permanent is extended one row at a time, and all its values are at most $k^n\le4^{12}$. The search is split by the index of the completed four-row prefix. This is the method of the earlier order-eight and cubic reports, and the program reproduces their counts exactly at $(8,4)$ and $(9,3)$.

| $(n,k)$ | Binary matrices visited | Nonbinary matrices visited | Attaining binary leaves | Attaining nonbinary leaves |
| --- | ---: | ---: | ---: | ---: |
| $(9,4)$ | 287,311 | 768,831,681 | 614 | 1,119 |
| $(12,3)$ | 7,609,065 | 344,552,909 | 101 | 1,609 |

## Independent check

Claude Opus 5.5 rebuilt the computation from the problem statement in a clean room. Its C enumerator counts the automorphisms of each representative and sums the orbit sizes. These sums agree exactly with the independently computed labeled totals below, which checks that the representatives cover the entire labeled class. It also counted the orbits attaining each minimum. Orbit counts identify independent row and column permutations.

| Order | Margin | Class | Orbits | Orbits attaining minimum |
| ---: | ---: | --- | ---: | ---: |
| 9 | 4 | Binary | 3,529 | 14 |
| 9 | 4 | Nonbinary | 30,498,791 | 13 |
| 12 | 3 | Binary | 56,349 | 2 |
| 12 | 3 | Nonbinary | 3,155,782 | 11 |

GPT-6.2 Sol wrote a separate C++ enumerator from the task statement and recovered the same orbit counts and minima. It agreed with labeled brute force on minima and orbit counts for all 16 pairs with $n,k\le4$. Claude Sonnet 5.5 independently derived the coverage argument and replayed the C++ enumerator with two worker configurations. Its Glynn checker verified the four witnesses. [Opus referee report](opus/REPORT.md) · [C++ implementation and audit](SOL_AUDIT.md) · [Sonnet referee report](sonnet/REPORT.md).

`check_witnesses.py` recomputes each attaining matrix by Ryser's formula and by a sum over permutations, using every one of the $9!$ permutations at order nine.

## Labeled counts

A separate dynamic program counts labeled matrices using the histogram of remaining column sums. For each residual value $c$, choose how many of its columns receive each possible positive entry $e$ in the next row. The successive binomial factors count assignments to the labeled columns of that class. Send each chosen column from residual $c$ to residual $c-e$, and recurse when the new row has the required sum. All-zero residuals terminate the count. Restricting $e$ to one counts binary matrices.

| Order | Margin | Labeled binary | Labeled nonbinary |
| ---: | ---: | ---: | ---: |
| 9 | 4 | 315,031,400,802,720 | 3,679,917,105,495,016,890 |
| 12 | 3 | 9,254,768,770,160,124,288,000 | 559,806,141,522,012,224,716,800 |

## Replay

```sh
cc -std=c17 -O3 -Wall -Wextra -Werror enum.c -o enum
mkdir -p shards94 shards123
seq 0 359 | xargs -P 16 -I{} sh -c './enum 9 4 {} 360 > shards94/{}.out'
seq 0 359 | xargs -P 16 -I{} sh -c './enum 12 3 {} 360 > shards123/{}.out'
python3 aggregate.py shards94 360 > result-9-4.txt
python3 aggregate.py shards123 360 > result-12-3.txt
python3 check_witnesses.py result-9-4.txt result-12-3.txt
python3 count_labeled.py 9 4
python3 count_labeled.py 12 3
```

[Order nine output](result-9-4.txt) · [Order twelve output](result-12-3.txt) · [Witness checks](witnesses.log) · [Independent enumerator](referee.cpp).
