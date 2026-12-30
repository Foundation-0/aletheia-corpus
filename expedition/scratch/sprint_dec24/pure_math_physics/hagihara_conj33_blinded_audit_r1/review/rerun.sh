#!/usr/bin/env bash
# Call from anywhere. Python source in the snapshot runs only as separate programs.
set -euo pipefail
cd "$(dirname "$0")"
src=$(realpath "${1:-[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hagihara_conj33_complete_blinded_r1}")
mkdir -p logs
(cd "$src" && sha256sum -c SHA256SUMS) >logs/checksums.before
for script in algebra witnesses euler_prefix
do
    python3 -I -B -W error "$script.py" "$src" >"logs/$script.txt"
done
# Always copy out first, as run_r4.sh writes beside itself.
if [[ ! -d suite ]]; then
    mkdir suite
    cp -r "$src"/. suite/
    chmod u+w suite
fi
cmp suite/SHA256SUMS "$src"/SHA256SUMS
(cd suite && sha256sum -c SHA256SUMS) >logs/copy.before
bash suite/run_r4.sh >logs/r4.log 2>logs/r4.err
(cd suite && sha256sum -c SHA256SUMS) >logs/copy.after
python3 -I -B -W error release.py "$src" --summary >logs/probes.txt
(cd "$src" && sha256sum -c SHA256SUMS) >logs/checksums.after
cmp logs/checksums.before logs/checksums.after
cmp logs/copy.before logs/copy.after
cat logs/r4.log logs/probes.txt
