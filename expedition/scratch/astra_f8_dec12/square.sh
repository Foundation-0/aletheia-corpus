set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 WEIGHTS=0
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
P=$HOME/.venvs/aletheia-gpu/bin/python3
uv pip install --python "$P" --target "$dir" --no-deps --only-binary :all: highspy==1.16.1
git show f74e5fdc6:research/erdos-faudree-ordman-clique-partition-ratio/four_square.py > "$dir/four_square.py"
ulimit -v 700000
for mode in plain opt strict; do
  case $mode in plain) flags='-I -B';; opt) flags='-I -O -B';; strict) flags='-I -B -W error';; esac
  "$P" $flags -c 'import runpy,sys
sys.path.insert(0,sys.argv[1])
runpy.run_path(sys.argv[1]+"/four_square.py", run_name="__main__")' "$dir" > "$F/square.$mode.log"
  cmp "$F/square.plain.log" "$F/square.$mode.log"; sha256sum "$F/square.$mode.log"
done
cat "$F/square.plain.log"
