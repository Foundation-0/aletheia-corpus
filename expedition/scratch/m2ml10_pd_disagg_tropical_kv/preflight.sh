set -euo pipefail
cd "$C"
export TMPDIR="$S"
for f in scripts/check_site.py tests/run_site_corruptions.py scripts/gate.py tests/run_golden.py tests/run_regressions.py tests/run_gate_corruptions.py tests/run_discussions.py tests/run_org.py; do
    python3 "$f"
    echo "$f EXIT=$?"
done
