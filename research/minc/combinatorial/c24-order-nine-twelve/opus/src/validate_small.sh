#!/bin/bash
# Cross-check enum (symmetry-reduced) against brute force over all labeled matrices.
# For every permanent value p and class (0/1, nonbinary):
#   sum over enumerated orbit representatives with perm p of (n!)^2/|Aut|  ==  #labeled matrices with perm p
# Also checks minima, and that the 0/1-only run (maxent=1) gives the same 0/1 data as the full run,
# and repeats the enum run with different skiplast / split settings.
cd "$(dirname "$0")/.."
fail=0
for nk in "2 1" "2 2" "2 3" "3 1" "3 2" "3 3" "3 4" "4 1" "4 2" "4 3" "4 4" "5 2" "5 3" "5 4" "6 2" "6 3"; do
  set -- $nk; n=$1; k=$2
  ./brute $n $k > logs/small/brute_${n}_${k}.txt
  grep BHIST logs/small/brute_${n}_${k}.txt | awk '{print $2, $3, $4}' | sort > /tmp/ref_b_$$
  for cfg in "0 1 0 0" "0 1 0 1" "0 1 0 2" "1 3 0 2" "2 3 0 2" "3 4 0 1"; do
    set -- $cfg; sd=$1; nj=$2; sl=$4; [ "$sd" -ge "$n" ] && sd=$((n-1))
    out=logs/small/enum_${n}_${k}_sd${sd}_sl${sl}.txt
    : > $out
    if [ "$sd" = 0 ]; then ./enum $n $k $k 0 1 0 1 $sl >> $out
    else for j in $(seq 0 $((nj-1))); do ./enum $n $k $k $sd $nj $j 1 $sl >> $out; done; fi
    grep '^HIST' $out | awk '{a[$2" "$3]+=$5} END{for (x in a) print x, a[x]}' | sort > /tmp/got_b_$$
    if cmp -s /tmp/ref_b_$$ /tmp/got_b_$$; then r=OK; else r=MISMATCH; fail=1; fi
    echo "n=$n k=$k split=$sd/$nj skiplast=$sl histogram(perm -> labeled count) vs brute: $r"
  done
  # 0/1-only run must reproduce the 0/1 part
  ./enum $n $k 1 0 1 0 1 > logs/small/enum01_${n}_${k}.txt
  grep '^HIST' logs/small/enum01_${n}_${k}.txt | awk '{print $2, $3, $5}' | sort > /tmp/got01_$$
  grep '^binary' /tmp/ref_b_$$ > /tmp/ref01_$$
  if cmp -s /tmp/ref01_$$ /tmp/got01_$$; then r=OK; else r=MISMATCH; fail=1; fi
  echo "n=$n k=$k 0/1-only run histogram vs brute: $r"
  grep '^BRUTE' logs/small/brute_${n}_${k}.txt
  grep '^CLASS' logs/small/enum_${n}_${k}_sd0_sl2.txt | sed "s/^/ENUM n=$n k=$k /"
done
rm -f /tmp/ref_b_$$ /tmp/got_b_$$ /tmp/got01_$$ /tmp/ref01_$$
echo "OVERALL: $([ $fail = 0 ] && echo ALL OK || echo FAILURES)"
