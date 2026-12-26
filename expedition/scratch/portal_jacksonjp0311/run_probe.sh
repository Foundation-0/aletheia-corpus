set -eu
ulimit -v 149000
for mode in plain optimized warning; do
 case "$mode" in
 plain) set -- -I -B ;;
 optimized) set -- -I -O -B ;;
 warning) set -- -I -B -W error ;;
 esac
 python3 -I -B measure.py python3 "$@" stage1_probe.py >"probe_$mode.json" 2>"probe_$mode.log"
 cmp probe_plain.json "probe_$mode.json"
done
sha256sum stage1_probe.py probe_*.json >probe.sha256
