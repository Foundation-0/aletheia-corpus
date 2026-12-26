#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset HF_HUB_OFFLINE
p="$HOME/.venvs/aletheia-gpu/bin/python3"
v="$HOME/hf-releases/Dory-2.0-4B-CrystalSpec-v2"
test -d "$v"
export PATH="$HOME/.venvs/aletheia-gpu/bin:$PATH"
test -z "$(find "$v" \( -type l -o -name __pycache__ -o -name '*.pyc' \) -print -quit)"
grep -Fq 'R4 CPU 3/3 PASS' surgical_r4.log
grep -Fxq 'Bare asserts: 0' surgical_r4.log
grep -Eq '^PASS peak_allocated_bytes=[0-9]+ end_allocated_bytes=0$' verify.log
grep -Eq '^EXIT_VRAM_MIB=([0-9]|[1-4][0-9])$' verify.log
"$p" -I -B card.py
"$p" -I -B ../../../scripts/verify_apros_gate.py --dupes "$v/README.md" 2>&1 | tee apros.log
grep -Fq 'summary: 0 failure(s), 0 warning(s)' apros.log
if rg -l --hidden -g '!*.safetensors' -i \
    '/home/|\b(LPI|SOP|EXP|KG|CS|AUDIT)-[[:alnum:]]+|\btrack[ _-]s[0-9]+|(?:^|[^/[:alnum:]_])#8[0-9]{3}\b' "$v"; then
    echo 'Public release contains an internal reference' >&2
    exit 1
else
    test "$?" -eq 1
fi
(
    cd "$v"
    "$p" -I -B - <<'PY'
import hashlib
import json
from pathlib import Path

root = Path('.')
sums = root / 'SHA256SUMS'
manifest = root / 'quant_manifest.json'
hashes = {}
for path in sorted(root.rglob('*')):
    if path.is_file() and path not in (manifest, sums):
        with path.open('rb') as stream:
            hashes[path.as_posix()] = hashlib.file_digest(stream, 'sha256').hexdigest()
data = json.loads(manifest.read_text())
for filename, key in (('model.safetensors', 'model_sha256'),
                      ('mtp4_sidecar_w8.safetensors', 'sidecar_sha256')):
    if data[key] != hashes[filename]:
        raise RuntimeError(f'{filename} changed since export')
data['file_sha256'] = hashes.copy()
manifest_bytes = (json.dumps(data, indent=2, allow_nan=False) + '\n').encode()
hashes[manifest.as_posix()] = hashlib.sha256(manifest_bytes).hexdigest()
for path, contents in (
    (manifest, manifest_bytes),
    (sums, ''.join(f'{digest}  {name}\n' for name, digest in sorted(hashes.items())).encode()),
):
    temp = path.with_name(path.name + '.tmp')
    temp.write_bytes(contents)
    temp.replace(path)
PY
    sha256sum -c SHA256SUMS
)
"$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" --type model \
    --repo ahrazzle/Dory-2.0-4B-CrystalSpec-v2 --dir "$v" \
    --message "Upload verified Dory 2.0-4B CrystalSpec v2 (V2_PARETO_W8_GAUGE, 3.04 GiB, OpenMDW-1.1)" \
    --dry-run 2>&1 | tee dry_run.log
grep -Fq 'DRY_RUN_COMPLETE=PASS' dry_run.log
