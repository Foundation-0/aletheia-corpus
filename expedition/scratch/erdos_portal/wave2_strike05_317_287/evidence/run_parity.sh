set -eu
d=$1
while true; do
  read -r x y < "$d/summary.txt" || true
  if (( y >= 2390 )); then break; fi
  sleep 3
done
date -u
pids=()
for mode in regular optimized warning; do
 opts=(-I -B)
 if [[ "$mode" = optimized ]]; then opts+=(-O); fi
 if [[ "$mode" = warning ]]; then opts+=(-W error); fi
 (time python3 "${opts[@]}" verify.py > "$d/$mode.full") &
 pids+=("$!")
done
for pid in "${pids[@]}"; do wait "$pid"; done
cmp "$d/regular.full" "$d/optimized.full"
cmp "$d/regular.full" "$d/warning.full"
sha256sum "$d"/*.full
date -u
