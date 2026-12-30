set -euo pipefail
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""
P=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
C=checks_gpu_v1_1
R=ASTRA_LPI420_STAGE1_C_V1_1_REPORT.md
test ! -e "$R"
sha256sum -c SHA256SUMS_C
sha256sum -c SHA256SUMS_C_v1_1
sha256sum -c "$C/legacy.sha256"
sha256sum -c "$C/original.sha256"
sha256sum -c "$C/artifacts.sha256"
sha256sum -c "$C/recovery.sha256"
"$P" -I -B "$C/metrics.py" | cmp - "$C/metrics.json"
"$P" -I -B "$C/tables.py" > "$C/tables.md"
{
cat "$C/summary.md"
echo
cat "$C/handoff.md"
echo
cat "$C/tables.md"
cat "$C/diagnosis.md"
echo
cat "$C/provenance.md"
echo
cat "$C/evidence.md"
} > "$R"
"$P" -I -B - "$R" <<'PY'
import pathlib,re,json,sys
path=pathlib.Path(sys.argv[1])
s=path.read_text()
if s.splitlines()[0]!='# VERDICT: '+json.loads(pathlib.Path('checks_gpu_v1_1/metrics.json').read_bytes())['verdict']: raise ValueError('title')
for link in re.findall(r'\]\(([^)]+)\)',s):
    if not pathlib.Path(link.split('#')[0]).is_file(): raise ValueError(link)
print('Local report links and verdict PASS')
PY
sha256sum "$R"
