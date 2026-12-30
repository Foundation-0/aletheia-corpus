#!/bin/bash
set -euo pipefail
export PYTHON_CPU_COUNT=2 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
base="$PWD"
export QLDPC_BOARD_CACHE="$base/.cli-memo"
py="$base/official/.venv/bin/python"
slug=$1
IFS=- read -r n k d suffix <<< "$slug"
src=$slug
layers=1
extra=()
adjust=0
notefolder="" 
case "$slug" in
9-5-2-b|13-9-2)
 folder=single
 desc="Four checks through a common site with odd groups of peripheral qubits for every pair of opposite checks."
 notes="Common-site construction with a straight-line planar extraction graph."
 if [ "$n" = 9 ]; then notes="Same parameters as codes/9-5-2.json. The maximum check weight decreases from six to five."; fi
 ;;
76-13-5)
 folder=inputs
 notefolder=weight5
 layers=2
 adjust=2
 extra=(--circuit-seconds 20 --peer-audit "$base/receipts/$slug/peer-audit.json")
 desc="Puncture X checks at qubit 25 of codes/77-14-5.json, discard affected Z checks, compact indices and promote three weight-five Z logicals. The parent derives from codes/80-18-5.json."
 notes="One flag per check protects the memory experiments against hook errors."
 ;;
21-9-3-b)
 folder=weight6
 src=${slug}-single
 desc="Vertex stars of the complete graph K7 and cyclic translates of the six-edge walk 1,3,2,6,4,5,1 modulo seven."
 notes="The parameters occur in codes/21-9-3.json on the general stabilizer board. See the related embedding construction in https://arxiv.org/abs/quant-ph/0602063. This CSS incidence complex has singular vertex links."
 ;;
*)
 folder=weight5
 desc="Stars of the $k non-hub vertices in a cycle square with a hub, paired with $k five-edge cycles."
 notes="Distinct nonzero syndrome columns on each side rule out errors of weights one and two."
 ;;
esac
export r="$base/receipts/$slug"
mkdir -p "$r" .runs
"$py" make_memory.py "$folder/$src.json"
read -r w depth < <("$py" -c 'import json,sys;a=json.load(open(sys.argv[1])); print(max(map(len,a["X"]+a["Z"])),len(a["schedule"]))' "$folder/$src.json")
out="$base/inputs/$slug"
if ! [ -d ".runs/$slug" ]; then
 cp -a --reflink=auto upstream_qldpc_challenge ".runs/$slug"
 cd ".runs/$slug"
 git remote set-url --push origin disabled://read-only
 git remote add pin "$base/upstream_qldpc_challenge"
 git fetch -q pin main
 git switch -qc "candidate/$slug"
 cp "$base"/official/verify/gf2_fast*.so verify/
else
 cd ".runs/$slug"
fi
set +e
"$py" -u cli/qldpc.py submit "$out/code.npz" --authors @ahrazzle --model GPT-6 --harness Codex --family other --construction "$desc" --notes "$notes" --layers "$layers" "${extra[@]}" --coords "$out/code.npz" --circuits "$out" --circuit-rounds "$d" --slug "$slug" --note-file "$base/${notefolder:-$folder}/$slug.md" --json --pr-title "Add [[$n,$k,$d]] weight-$w CSS code with $((depth+adjust)) CNOT slots" > "$r/submit.json" 2>"$r/submit.log"
rc=$?
echo "$rc" > "$r/submit.rc"
tail -10 "$r/submit.log"
exit "$rc"
