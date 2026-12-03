#!/bin/bash
# Production runs: (12,3) and (9,4), full L(n,k) (maxent=k) plus 0/1-only (maxent=1) cross-check runs.
# Job-level parallelism: canonical prefixes with SPLIT rows are dealt round-robin to NJ jobs;
# the job queue is drained by xargs -P 16 (16 worker processes).
cd "$(dirname "$0")/.."
NJ=128
mkdir -p logs/big
{
  for j in $(seq 0 $((NJ-1))); do echo "12 3 3 5 $NJ $j"; done
  for j in $(seq 0 $((NJ-1))); do echo "9 4 4 4 $NJ $j"; done
  for j in $(seq 0 15); do echo "12 3 1 5 16 $j"; done
  for j in $(seq 0 15); do echo "9 4 1 4 16 $j"; done
} > logs/big/joblist.txt
echo "START $(date '+%Y-%m-%d %H:%M:%S') epoch=$(date +%s)" > logs/big/wallclock.txt
xargs -P 16 -L 1 sh -c './enum "$0" "$1" "$2" "$3" "$4" "$5" 0 2 > "logs/big/enum_n$0_k$1_m$2_j$5.out"' < logs/big/joblist.txt
echo "END   $(date '+%Y-%m-%d %H:%M:%S') epoch=$(date +%s)" >> logs/big/wallclock.txt
