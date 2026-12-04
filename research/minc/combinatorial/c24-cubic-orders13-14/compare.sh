#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
reader=$1
order=$2
shards=$3
pids=()
for ((part=0; part<shards; part++)); do
    (
        stem="profiles/$order.$part"
        input="graphs/$order.$part.g6"
        "$reader" "$order" 0 < "$input" > "$stem.dfs" 2> "$stem.dfs.log"
        ./cap_subset "$order" < "$input" > "$stem.dp" 2> "$stem.dp.log"
        cut -d ' ' -f 1-3 "$stem.dfs" | diff - "$stem.dp"
        ./cap_sonnet "$order" < "$input" > "$stem.sonnet"
    ) &
    pids+=("$!")
done
status=0
for pid in "${pids[@]}"; do
    wait "$pid" || status=1
done
exit "$status"
