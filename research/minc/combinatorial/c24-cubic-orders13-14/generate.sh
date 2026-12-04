#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
genbg=$1
order=$2
shards=$3
mkdir -p graphs
pids=()
for ((part=0; part<shards; part++)); do
    (
        target="graphs/$order.$part.g6"
        log="graphs/$order.$part.log"
        if [[ -f "$target" ]]; then
            if grep -Fq "class=$part/$shards" "$log" && grep -q '^>Z ' "$log"; then exit 0; fi
            printf 'Cannot reuse %s with shard %s/%s\n' "$target" "$part" "$shards" >&2
            exit 1
        fi
        "$genbg" -g -d3 -D3 "$order" "$order" "$((3*order))" "$part/$shards" > "$target.part" 2> "$log"
        mv "$target.part" "$target"
    ) &
    pids+=("$!")
done
status=0
for pid in "${pids[@]}"; do
    wait "$pid" || status=1
done
exit "$status"
