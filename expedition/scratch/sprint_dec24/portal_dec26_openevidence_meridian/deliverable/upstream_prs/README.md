# Replaying the upstream patches

The two folders target public snapshots of [Meridian](https://github.com/openevidence/meridian) and [Fulcrum](https://github.com/openevidence/fulcrum). Each has a full Git revision in `BASE_COMMIT` and the upstream MIT license. Neither pinned tree includes a CONTRIBUTING file. Each project uses pytest on Python 3.12 in CI.

Run in a fresh clone of the chosen project with the matching folder supplied as the first argument to this shell snippet. The Python environment must contain the project's development dependencies. Meridian also used anndata for the optional tests. Fulcrum used pytest-xdist for the final full run.

```sh
set -eu
bundle=$(cd "$1" && pwd)
git checkout --detach "$(cat "$bundle/BASE_COMMIT")"
test -z "$(git status --porcelain)"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$PWD/src"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=2 NUMBA_NUM_THREADS=2
python3 -m pytest -p no:cacheprovider -v --tb=short --durations=10
for patch in "$bundle"/*.patch
do
    git apply --check --whitespace=error "$patch"
    git apply --index --whitespace=error "$patch"
done
git diff --cached --check
git write-tree
if test -f src/fulcrum/looks.py
then
    python3 -m pytest -p no:cacheprovider -v --tb=short --durations=10 -n 4 --dist=load
else
    python3 -m pytest -p no:cacheprovider -v --tb=short --durations=10
fi
```

The numbered diffs include their tests. To reproduce the regression check in another clean checkout, apply only test hunks with `git apply --include='tests/*' "$bundle"/*.patch`. The Meridian selection consists of the four new files and the updated landmark smoke test. Fulcrum uses `tests/test_looks.py`. The finite counterexample already runs on the original Fulcrum code. The new helper tests require the patch.

The JSON receipts give the resulting tree IDs, dependencies and pytest totals. The CPU runs leave hardware-dependent cases untested. Neither bundle has been submitted.
