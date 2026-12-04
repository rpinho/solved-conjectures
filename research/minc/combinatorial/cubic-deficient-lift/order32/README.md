# Every cubic permanent minimizer at order 32 is binary

At order 32 and line sum three, every nonnegative integer matrix minimizing the permanent is binary. The binary witness has permanent **47,930**. All nonbinary matrices in the same class have permanent at least **48,075**. The witness gives an upper bound for the cubic minimum. This proves the finite case of [Minc Conjecture 24](https://yair-lavi.com/mincs-list/conjecture-24/index.html).

Two exhaustive searches establish $v(18)\ge455$ for Voorhoeve's edge-deleted class. Both use a cutoff of 454 at order 18 and 340 at order 17. The independent search from order one found nine side-preserving classes at order 17 and no board at order 18. The search from order ten retained 24 representatives at order 17, with repeated isomorphism classes permitted, and also found no board at order 18. A cofactor replay sharpens the edge-deleted bound to $v(18)\ge456$. A separate exact matching counter verifies the binary witness. [Proof of coverage](METHOD.md) · [Independent review](REFEREE.md) · [Prior art](PRIOR_ART.md).

The order-ten replay took 3 min 20 s. The independent order-one replay took 5 min 42 s and checked the labeled classes at orders one through five by brute force. The programs and binary witness are in the parent certificate directories. Run these commands from this directory.

```sh
work=$(mktemp -d)
cc -std=c17 -O3 -Wall -Wextra -Werror ../low_deficient.c -o "$work/base"
c++ -std=c++17 -O3 -Wall -Wextra -Werror ../orders16-17/lift.cpp -o "$work/lift"
c++ -std=c++17 -O3 ../orders16-17/full_lift.cpp -o "$work/replay"
"$work/base" 10 3 45 > "$work/seed.txt"
"$work/lift" "$work/seed.txt" 454 18 > "$work/lift-output.txt"
diff -u lift-output.txt "$work/lift-output.txt"
"$work/replay" 18 454 --restricted --relabel 0 --horizon 32 > "$work/independent-output.txt"
diff -u independent-output.txt "$work/independent-output.txt"
python3 verify_cofactors.py seeds17.txt > "$work/cofactor-output.txt"
diff -u cofactor-output.txt "$work/cofactor-output.txt"
PYTHONPATH=.. python3 check_order32.py ../orders16-17/order32.txt 456 > "$work/order32-output.txt"
diff -u order32-output.txt "$work/order32-output.txt"
```
