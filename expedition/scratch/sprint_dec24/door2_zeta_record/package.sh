#!/bin/bash
# Prepare a patch locally without modifying the repository or its worktrees.
set -euo pipefail
cd "$(dirname "$0")"
repo=${MATH0_REPO:-"$HOME/Projects/math0"}
base=27d0fd52aa5b7bcfe675e60fd91d3b743b3dccab
rel=projects/zeta-simple-or-double/full-basis
tree=$PWD/math0
pkg=$tree/$rel
mkdir -p "$pkg"/{sources,live}
cp Moments.lean Hat.lean Certificate.lean Result.lean Targets.lean \
    README.md candidate.json verification.json assemble.py make_weights.py \
    decode.py search_marked_record.py validate.py prepare.sh run_checks.sh run verify "$pkg/"
cp sources/{CandidateSpec.lean,Low.lean,Multiplicity.lean,LICENSE-APACHE-2.0.txt,LICENSE-MIT.txt,compact-runtime.json,lakefile.lean,required-targets.txt} "$pkg/sources"
cp live/{record.log,dry-run.json,nanoda.py,nanoda-release.json,check_pinned,check-export.sh,install-runtime.sh} "$pkg/live/"
cat > "$pkg/.gitignore" <<'IGNORE'
/.build/
/Solution.lean
/Weights.lean
/marked_search_table.json
/sources/Common.lean
/live/decoded/
/live/*.log
!/live/record.log
IGNORE
sed -i '/^dev)/d' "$pkg/verify"
sha256sum Solution.lean candidate.json marked_search_table.json Weights.lean >"$pkg/source.sha256"
echo 'sha256sum -c source.sha256' >>"$pkg/run_checks.sh"
out=$PWD/math0.patch
idx=$(mktemp -d)
trap 'rm -rf "$idx"' EXIT
git init --quiet --bare "$idx/git"
export GIT_DIR="$idx/git" GIT_INDEX_FILE="$idx/index" GIT_WORK_TREE="$tree"
export GIT_ALTERNATE_OBJECT_DIRECTORIES="$repo/.git/objects"
git read-tree "$base"
cd "$tree"
git add -f "$rel"
git diff --cached --check "$base" -- "$rel"
git diff --cached --binary "$base" -- "$rel" >"$out"
git diff --cached --stat "$base" -- "$rel" |tail -1
git read-tree "$base"
git apply --cached --check "$out"
