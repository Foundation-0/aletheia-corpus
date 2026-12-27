set -euo pipefail
for n in 12 57 56; do
 (
 case $n in
  12) cd "$S" ;;
  57) cd "$Z" ;;
  56) cd "$K"; export PATH=$HOME/.venvs/aletheia-gpu/bin:$PATH OMP_NUM_THREADS=1 ;;
 esac
 for r in 1 2 3; do ./check.sh >"$W/check$n.$r.log"; done
 cmp "$W/check$n.1.log" "$W/check$n.2.log"
 cmp "$W/check$n.1.log" "$W/check$n.3.log"
 sha256sum "$W"/check$n.?.log
 grep -E 'SHA256=|^([a-f0-9]{64}) |PASS=1' "$W/check$n.1.log"
 ) &
 pids[$n]=$!
done
for n in 12 57 56; do wait "${pids[$n]}"; done
