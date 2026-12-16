set -eu
export TMPDIR="$W/tmp"
for f in "$@"; do
  ~/.local/bin/aletheia mutate "$f.py" --work-root . --test-cmd 'python3 -I -B -W error controls.py' --max-mutants 0 --json > "../log/mutate-$f.json" || :
  "$P" -I -B -c 'import json,sys; m=json.load(open(sys.argv[1])); print(m.get("target"),m.get("verdict"),m.get("survivors"),m.get("total_mutants"))' "../log/mutate-$f.json"
done
