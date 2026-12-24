set -euo pipefail
python3 -I -B verify_triangle_caustics.py > "$RUNNER_TEMP/plain"
python3 -I -O -B verify_triangle_caustics.py > "$RUNNER_TEMP/optimized"
python3 -I -B -W error verify_triangle_caustics.py > "$RUNNER_TEMP/warnings"
cmp "$RUNNER_TEMP/plain" "$RUNNER_TEMP/optimized"
cmp "$RUNNER_TEMP/plain" "$RUNNER_TEMP/warnings"
cat "$RUNNER_TEMP/plain"
sha256sum -c SHA256SUMS
test -z "$(find . -name __pycache__ -o -name '*.pyc')"
