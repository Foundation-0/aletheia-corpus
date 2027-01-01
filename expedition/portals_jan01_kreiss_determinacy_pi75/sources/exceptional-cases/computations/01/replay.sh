#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
if [[ "${KEEP_RUN:-0}" == 1 ]]; then
  echo "Working directory: $work"
else
  trap 'rm -rf -- "$work"' EXIT
fi
cp -R "$src"/. "$work"/
cd "$work"
mkdir -p runs
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -c 'import numpy,sys;print(sys.version);print("numpy",numpy.__version__);assert __debug__' > runs/versions.log
if [[ -n "${CHAMP_DB:-}" ]]; then
  python3 select_champ.py "$CHAMP_DB" > runs/champ.log
  (cd rouquier && python3 verify.py "$CHAMP_DB") > runs/champ-full.log
fi
if [[ -n "${GAP_DIR:-}" ]]; then
  function gap3_chevie() {
    "$GAP_DIR/bin/gap.linux" -m 512m -l "$GAP_DIR/lib/" -h "$GAP_DIR/doc/" -q -b
  }
  printf 'Print(VERSION,"\\n");\nquit;\n' | gap3_chevie >> runs/versions.log
  (cd higher && gap3_chevie < higher.g) > runs/summary.log
  grep -q 'All refinement checks passed' runs/summary.log
  (cd higher && gap3_chevie < extract_high.g && python3 export_high.py) > runs/export.log
  (cd g32 && gap3_chevie < extract.g && python3 export_data.py) > runs/export32.log
  printf 'Exported G32 representations, class words, and Adams test partitions.\n' >> runs/export32.log
fi
test -r tables.zip
(cd higher && python3 checkold.py ../tables.zip) > runs/champ-families.log
(cd higher && python3 oldad.py ../tables.zip) > runs/champ-adams.log
(cd binary && python3 binary.py && python3 report.py && python3 sharp.py) > runs/binary.log
(cd binary && python3 pencil.py) > runs/pencil.log
(cd rouquier && python3 schur.py && python3 verify.py ../tables.zip && python3 compare.py) > runs/rouquier.log
(cd higher && python3 certificates.py) > runs/certificates.log
for job in adams moments check_links; do
  (cd coxeter && python3 "$job.py") > "runs/$job.log"
done
(cd coxeter && python3 verify_f4.py weylf4.jl) > runs/verify_f4.log
(cd coxeter && python3 audit_f4.py weylf4.jl) > runs/audit_f4.log
(cd coxeter && python3 audit_e8.py weyle8.jl) > runs/audit_e8.log
for g in 29 31 33 34; do
  (cd higher && python3 moments.py "$g" 3 4) > "runs/z$g.log"
  grep -q "$g done" "runs/z$g.log"
done
(cd g32 && python3 walls.py) > runs/walls.log
grep -q 'resolved 205 generic blocks 79' runs/walls.log
echo 'All tests completed.'
