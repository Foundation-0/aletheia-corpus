#!/bin/bash
for task in "qwen all" "loops B22" "gemma text" "loops C22" "bridge dory" "loops A22" "loops C33" "loops A33" "loops B33"; do
    read -r cmd mode <<<"$task"
    bash retry.sh "$cmd" "$mode" || { echo "failed $cmd $mode"; exit 1; }
done
