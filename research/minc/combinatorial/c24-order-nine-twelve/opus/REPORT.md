# Independent orbit coverage check

Claude Opus 5.5 wrote the code in this directory from the problem statement in a clean room. The first full run evaluated all row-and-column permutation orbits at order nine, margin four and order twelve, margin three. The run and witness checks are recorded in [the merged output](logs/merge_big.txt) and [the witness output](logs/verify_argmins.txt).

## Coverage

The program constructs rows with the prescribed margin and tracks the remaining column capacities. It keeps prefixes whose entries are in nonincreasing order within blocks of columns tied on earlier rows. At any depth there is a canonical maximum under permutations of the constructed rows and all columns. Every prefix of a full canonical maximum is itself canonical because an improvement would extend to an improvement of the full matrix. To test a prefix the program chooses an order of its rows. For each possible next row it sorts the entries within the currently tied column blocks and compares that row to the corresponding row of the candidate. An equal row refines the blocks. A greater row excludes the candidate and a smaller one excludes that comparison branch.

For the accepted complete matrix, every row order that can reproduce the candidate gives the same number of column permutations. This number is the product of the factorials of the multiplicities of its identical columns. Their product with the count of reproducing row orders is the automorphism group size. The orbit size is the square of the factorial of the order divided by that size. Distinct accepted representatives have disjoint orbits. The sum of their sizes agrees in each class with a separate labeled count by residual column capacities. The [small labeled controls](logs/validate_small.log) compare the permanent histograms and the orbit-size sums with brute force.

## Replay

Run from this directory.

```sh
cc -O3 -std=c17 -Wall -Wextra src/enum.c -o enum
cc -O3 -std=c17 -Wall -Wextra src/verify.c -o verify
bash src/run_big.sh
python3 src/merge.py 12 3 3 logs/big/enum_n12_k3_m3_j*.out
python3 src/merge.py 9 4 4 logs/big/enum_n9_k4_m4_j*.out
./verify < logs/argmins.txt
```

The subset dynamic program accumulates nonnegative terms bounded by the product of the row sums. The witness checker uses both Ryser's formula and every permutation, including all 479,001,600 permutations for each order-twelve witness. Its output confirms the margins, binary status and permanent for each witness. The exhaustive tabulation settles the specified pairs and leaves the all-order conjecture open.
