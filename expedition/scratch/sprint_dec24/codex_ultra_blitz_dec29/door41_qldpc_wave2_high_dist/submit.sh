#!/bin/bash
set -euo pipefail
source env.sh
slug=$1
IFS=- read -r n k d suffix <<< "$slug"
out="$PWD/inputs/$slug"
r=$PWD/receipts/$slug
mkdir -p "$r" .runs
if [ ! -d ".runs/$slug" ]; then
 git -c advice.detachedHead=false clone -qs official ".runs/$slug"
 git -C ".runs/$slug" remote set-url origin https://github.com/$repo.git
 git -C ".runs/$slug" remote set-url --push origin disabled://local
 git -C ".runs/$slug" switch -qc "candidate/$slug"
 git -C ".runs/$slug" update-ref refs/remotes/pin/main HEAD
 git -C ".runs/$slug" update-ref refs/remotes/origin/main HEAD
 cp official/verify/gf2_fast*.so ".runs/$slug/verify/"
fi
if [ ! -f "$out/code.npz" ]; then "$py" geom.py "$slug"; "$py" make_memory.py "designs/$slug.json"; fi
read -r w depth layers flags < <("$py" -c 'import json,sys;a=json.load(open(sys.argv[1]));print(max(map(len,a["X"]+a["Z"])),len(a["schedule"]),a["layers"],a["flags"])' "designs/$slug.json")
family=other
if [ "$slug" = 34-2-7-b ]; then
 desc="Generalized bicycle on the cyclic group of order 17 with shifts {0,1} and {0,1,4,11}. Omit X translate 16 and Z translate 0."
 family=generalized-bicycle
elif [ "$slug" = 44-2-8 ]; then
 desc="Generalized bicycle on the cyclic group of order 22 with shifts {0,1} and {0,4,8,15}. Keep translates 0 through 20 on each side."
 family=generalized-bicycle
elif [ "$slug" = 111-6-8 ]; then
 desc="Contract sites 0 and 56 of codes/112-6-8.json by a binary column operation and deletion. The note gives the precise maps on X and Z."
else
 desc=$("$py" -c 'import json,sys;a=json.load(open("puncture/provenance.json"))[sys.argv[1]];print("Puncture codes/"+a["parent"]+".json in order at "+", then ".join(f"{s} site {q}" for s,q in a["moves"])+". Keep first independent rows after each deletion."+(" Promote the logical operators listed in the note." if any(a["add"].values()) else ""))' "$slug")
fi
wiring=Two
if [ "$w" = 7 ];then wiring=Three;fi
draft=$PWD/drafts/$slug.title.txt
echo "$desc" > "$r/desc"
echo "Add [[$n,$k,$d]] weight-$w CSS code with $depth CNOT slots" > "$draft"
printf '# [[%s,%s,%s]] CSS code\n\n%s\n' "$n" "$k" "$d" "$desc" > "$r/start.md"
cd ".runs/$slug"
ulimit -v 1935000
date -u > "$r/time"
rc=0
"$py" -u cli/qldpc.py submit "$out/code.npz" --authors @ahrazzle --model GPT-6 --harness Codex --family "$family" --construction "$desc" --notes "$wiring planar wiring graphs. Shared schedule with $depth CNOT slots per round and $flags flag ancillas per check." --layers "$layers" --coords "$out/code.npz" --no-circuit --trials 2000 --out "$r/candidate" --slug "$slug" --note-file "$r/start.md" --json --pr-title "$(cat "$draft")" >"$r/submit.json" 2>"$r/submit.log" || rc=$?
echo "$rc" > "$r/submit.rc"
tail -5 "$r/submit.log"
date -u >> "$r/time"
if [ "$rc" != 0 ]; then tail -c 1500 "$r/submit.json"; exit "$rc"; fi
mkdir -p "$r/proof"
cp "$r/candidate/$slug.json" "codes/$slug.json"
rc=0
"$py" verify/sat_certify.py "codes/$slug.json" --proof "$r/proof" --ladder --json > "$r/cert.json" 2>"$r/sat.log" || rc=$?
echo "$rc" > "$r/sat.rc"
date -u >> "$r/time"
