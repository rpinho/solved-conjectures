# Binary matrices below every cubic circulant at orders 33–35

For each order below there is a binary matrix with row and column sums three whose permanent is below every binary circulant of the same order and margins. [Minc Problem 11](https://yair-lavi.com/mincs-list/problem-11/index.html).

| Order | Binary witness | Least cubic circulant | Attaining shifts |
| ---: | ---: | ---: | --- |
| 33 | 64,568 | 105,166 | 0, 1, 5 |
| 34 | 86,849 | 140,425 | 0, 1, 10 |
| 35 | 117,031 | 193,849 | 0, 1, 15 |

Translating the three shifts permutes columns. Every circulant therefore has the permanent of a support with shifts $0,a,b$ for $1\le a<b<n$. The direct counter enumerates all 496, 528 and 561 pairs in the respective orders. It counts matchings by assigning one unused column per row and memoizing by the set of columns already used. Its frontier rule discards a state if any column whose final possible row has passed is still unused. The determinant-coefficient computation independently evaluates every support with the method of De Poi and coauthors, including disconnected supports by factoring along the congruence classes. A separate matching recursion verifies the three explicit matrices. [Prior method](../METHOD.md) · [Direct counter](circulant33-35.cpp) · [Witnesses](witnesses33-35.txt).

Wanless's finite census covers all margins through order 11. Lavi's catalogue adds cubic cases through order 14 and gives an asymptotic existence theorem at fixed line sum. Our earlier explicit certificates cover cubic orders 15 through 32. We found no earlier witnesses for the three cases above when checking the catalogue, its references, arXiv and the Minc research log. The scope here is the three displayed orders. [Lavi and prior references](https://yair-lavi.com/mincs-list/problem-11/index.html) · [Previous computational results](https://github.com/1337isnot1337/solved-conjectures/issues/139#issuecomment-7399466336).

Run from this directory.

```sh
work=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Werror circulant33-35.cpp -o "$work/direct"
"$work/direct" | diff -u direct-output.txt -
PYTHONPATH=.. python3 check_problem11.py witnesses33-35.txt | diff -u comparison-output.txt -
```
