# Every cubic permanent minimizer at order 33 is binary

At order 33 and line sum three, every nonnegative integer matrix minimizing the permanent is binary. The binary witness has permanent **64,568**. Every nonbinary matrix in the same class has permanent at least **64,820**. This proves the finite case of [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html) and leaves the value of the minimum open.

In Voorhoeve's edge-deleted class the order-18 minimum lies between **461 and 468**. The higher-cutoff replay exhausts every candidate through 460. It reaches the complete order-17 cutoff at 345, where the earlier independent order-one census verified the permanent histogram. The two-copy and cubic-merge exceptions at order 18 exceed the cutoff because $v(17)=340$ and $u(17)\ge510$. For the remaining case, merging two regular columns and deleting one of their four copies produces a seed at most $\lfloor3\cdot460/4\rfloor=345$. The [earlier coverage proof](../order32/METHOD.md) and the [independent reconstruction](../order32/REFEREE.md) account for every inverse operation. A separate Ryser computation verifies the upper bound of 468. [Exact higher-cutoff output](lift-output.txt) · [Ryser output](order18-ryser-output.txt).

The integer recurrence gives $v(32)\ge25928$. Double suppression gives the nonbinary lower bound $u(32)+v(32)\ge\lceil5v(32)/2\rceil\ge64820$. Claude Sonnet 5.5 independently rebuilt the suppression proof and checked the recurrence from the new cutoff in a separate review. The same bound sharpens the order-32 nonbinary lower bound to 48,615. [Order-33 comparison](order33-output.txt) · [Binary witness](../orders33-35/witnesses33-35.txt).

The higher-cutoff replay took 18 min 2 s. Run from this directory.

```sh
work=$(mktemp -d)
cc -std=c17 -O3 -Wall -Wextra -Werror ../low_deficient.c -o "$work/base"
c++ -std=c++17 -O3 -Wall -Wextra -Werror ../orders16-17/lift.cpp -o "$work/lift"
"$work/base" 10 3 45 > "$work/seed.txt"
"$work/lift" "$work/seed.txt" 460 18 > "$work/lift-output.txt"
diff -u lift-output.txt "$work/lift-output.txt"
python3 ../check_lift_witnesses.py order18-witness.txt | diff -u order18-ryser-output.txt -
PYTHONPATH=.. python3 check_order33.py ../orders33-35/witnesses33-35.txt 461 | diff -u order33-output.txt -
```
