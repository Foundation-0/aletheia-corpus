set -euo pipefail
source env.sh
cd deliverable
"$PYTHON" -I -B ../../../../scripts/verify_apros_gate.py README.md PROTOCOL.md --dupes --strict | tee ../apros.log
sha256sum -c results/freeze.sha256 > ../binding.log
find . -type f ! -name SHA256SUMS -printf '%P\0' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
sha256sum -c SHA256SUMS > ../manifest.log
for mode in normal opt warnings; do
 opts=(-I -B)
 if [[ $mode == opt ]]; then opts=(-I -O -B); fi
 if [[ $mode == warnings ]]; then opts=(-I -B -W error); fi
 CUDA_VISIBLE_DEVICES='' "$PYTHON" "${opts[@]}" test_cpu.py 2>&1 | tee "../$mode.log"
 CUDA_VISIBLE_DEVICES='' "$PYTHON" "${opts[@]}" test_ridge.py 2>&1 | tee -a "../$mode.log"
done
if grep -riEl '/home/|/tmp/|/mnt/|/Users/|/opt/|shahid|aletheia|astr[aA]|sprint_dec|gpu.strike|SOP[0-9]+|GPU-[a-f0-9]{8}-|__pycache__/|\.venvs/' .; then exit 1; fi
sha256sum SHA256SUMS
wc -l SHA256SUMS
