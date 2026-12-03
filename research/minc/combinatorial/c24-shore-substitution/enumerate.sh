#!/bin/bash
set -euo pipefail

genbg=$1
order=$2
shards=${3:-12}
base=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$base/shards"
pids=()
for ((part=0; part<shards; part++)); do
    (
        "$genbg" -g -d3 -D3 "$order" "$order" "$((3*order))" "$part/$shards" |
            "$base/cap_profiles" "$order" 1 > "$base/shards/$order.$part.txt"
    ) 2> "$base/shards/$order.$part.log" &
    pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do
    if ! wait "$pid"; then failed=1; fi
done
if ((failed)); then exit 1; fi
for ((part=0; part<shards; part++)); do
    cat "$base/shards/$order.$part.txt"
done | LC_ALL=C sort -k1,1n -k2,2n -k3,3n -k4,4nr |
    awk '!seen[$1 FS $2 FS $3]++' > "$base/cap-$order.tmp"
mv "$base/cap-$order.tmp" "$base/cap-$order.txt"
