#!/usr/bin/env bash
set -euo pipefail
method=$1
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
if [[ $method == join ]]; then
  time python3 -I -B src/join.py > results/join.jsonl
fi
test "$(wc -l < results/$method.jsonl)" -eq 35
echo "python3 -I -B src/$method.py RC=0 35 codes, 70 sectors"
for args in '-I -O -B' '-I -B -W error'; do
  read -ra opts <<< "$args"
  time python3 "${opts[@]}" "src/$method.py" > "$tmp/out"
  cmp "results/$method.jsonl" "$tmp/out"
  printf 'python3 %s src/%s.py RC=0 35 codes, 70 sectors, identical output\n' "$args" "$method"
done
