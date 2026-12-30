#!/usr/bin/env bash
# 3x R4 parity for the checker and the mutation suite; seals R4.json and SHA256SUMS.
set -u
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
mkdir -p r4_runs
rm -f r4_runs/*
modes=("-I -B" "-I -O -B" "-I -B -W error")
tags=("IB" "IOB" "IBWerror")
for script in verify_hypergraph_flags.py mutate_hypergraph_flags.py; do
  base="${script%.py}"
  for i in 0 1 2; do
    # shellcheck disable=SC2086
    /usr/bin/python3 ${modes[$i]} "$script" > "r4_runs/${base}.${tags[$i]}.out" 2> "r4_runs/${base}.${tags[$i]}.err"
    echo $? > "r4_runs/${base}.${tags[$i]}.rc"
  done
done
cp r4_runs/verify_hypergraph_flags.IB.out verification_report.json
cp r4_runs/mutate_hypergraph_flags.IB.out mutation_report.json
/usr/bin/python3 -I -B - <<'EOF'
import hashlib, json, os, sys
runs = {}
ok = True
for base in ("verify_hypergraph_flags", "mutate_hypergraph_flags"):
    entry = {}
    hashes = set()
    for tag, flags in (("IB", "-I -B"), ("IOB", "-I -O -B"), ("IBWerror", "-I -B -W error")):
        out = open("r4_runs/%s.%s.out" % (base, tag), "rb").read()
        err = open("r4_runs/%s.%s.err" % (base, tag), "rb").read()
        rc = int(open("r4_runs/%s.%s.rc" % (base, tag)).read().strip())
        h = hashlib.sha256(out).hexdigest()
        hashes.add(h)
        entry[tag] = {"flags": flags, "exit": rc, "stderr_bytes": len(err),
                      "stdout_sha256": h, "stdout_bytes": len(out)}
        ok = ok and rc == 0 and len(err) == 0
    entry["byte_identical_stdout"] = len(hashes) == 1
    ok = ok and len(hashes) == 1
    runs[base + ".py"] = entry
rep = {"environment": {"CUDA_VISIBLE_DEVICES": "", "PYTHONDONTWRITEBYTECODE": "1", "LC_ALL": "C",
                       "python": sys.version.split()[0]},
       "runs": runs, "R4_pass": ok}
open("R4.json", "w").write(json.dumps(rep, indent=1, sort_keys=True) + "\n")
print("R4_pass", ok)
EOF
rm -rf r4_runs
find . -name '*.npy' -o -name '*.npz' -o -name '__pycache__' | xargs -r rm -rf
sha256sum BRIEF_OPUS46_HYPERGRAPH_TURAN_FLAGS.md OPUS46_HYPERGRAPH_TURAN_FLAGS_REPORT.md PRIOR_ART_HYPERGRAPH_FLAGS.md \
  verify_hypergraph_flags.py mutate_hypergraph_flags.py generate_hypergraph_flags.py independent_recheck.py run_r4.sh \
  verification_report.json mutation_report.json independent_recheck_report.json R4.json certificates/*.json > SHA256SUMS
sha256sum -c SHA256SUMS > /dev/null && echo "SHA256SUMS OK"
