#!/usr/bin/env bash
source "$(dirname "$0")/env.sh"
cd "$build"
s201=7c61baa9310aa5fe32c48e7dc6404852d48b104e:studies/post-abc-internal-engine
s214=5ef785b77a0ed1cb4634afdb6ade2b16e809f31d:studies/gibbs-sub-8-4-rational-abc/lean
s268=91cd169a4f9befe4294994d179c789a3325bbc6a:studies/sub-7-5-rational-abc-and-threshold-decoupling/lean
s191=f19431067fd71efa4540faccb4a250ad9f1cebfe:studies/abc-curvature-rigidity/lean
test "$(git -C "$A" rev-parse HEAD)" = 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
lean --version
for f in "$s268"/{DiscreteGumbelProjective,Sub74ProjectiveAbc} "$s214"/{GibbsBreakthroughAbc,ParametricRationalAbc} "$s201"/RationalAbcStep{16,32} "$s191"/UniversalCurvatureRigidity; do
  git -C "$M" show "$f.lean" > "${f##*/}.lean"
done
python3 -I -B ../prepare.py steps port
compileSeries() {
  for f in "$@"; do
    echo "Checking $f"
    lean -j3 -o "$f.olean" "$f.lean" > "$f.log" 2>&1 || { head -40 "$f.log"; return 1; }
    echo "$f RC=0"
  done
}
compileSeries DiscreteGumbelProjective Sub74ProjectiveAbc SharpProjective &
p=$!
compileSeries GibbsBreakthroughAbc ParametricRationalAbc &
q=$!
compileSeries RationalAbcStep16 RationalAbcStep32 UniversalCurvatureRigidity &
r=$!
rc=0
for pid in "$p" "$q" "$r"; do wait "$pid" || rc=1; done
exit "$rc"
