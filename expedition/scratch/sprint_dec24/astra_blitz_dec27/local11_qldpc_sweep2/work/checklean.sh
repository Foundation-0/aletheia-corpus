set -euo pipefail
while test "$(wc -l < results/join.jsonl)" -ne 35; do sleep 3; done
sleep 2
python3 -I -B src/emit.py --write
wc -c lean/Frontier.lean
pid=$(pgrep -u "$(id -u)" -f '^python3 -I -O -B src/join.py$' | while read -r p; do if [[ "$(readlink /proc/$p/cwd)" == "$PWD" ]]; then echo "$p"; fi; done)
test -n "$pid"
kill -STOP "$pid"; trap 'kill -CONT "$pid"' EXIT
time bash src/formal.sh > ../work/formal.log 2>&1
tail -10 ../work/formal.log
