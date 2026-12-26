set -euo pipefail
w=/tmp/wt_strike15_alpha_lru_gpu
python3 -I -B - <<'PY'
from pathlib import Path as P
import json
ci=json.loads(P('receipts/ci.json').read_text())
sha=P('receipts/sha').read_text().strip()
if ci["state"]!='OPEN' or ci["mergeable"]!='MERGEABLE' or ci["headRefOid"]!=sha:raise ValueError('PR state')
if not {'dco','papers','verify','telemetry-browser'} <= {j['name'] for j in ci['statusCheckRollup'] if j.get('conclusion')=='SUCCESS'}:raise ValueError('checks')
tracker=P("receipts/quant_url").read_text().strip()
if not tracker.startswith("https://github.com/Moissanite-Labs/quant/issues/140#issuecomment-"): raise ValueError("tracker")
s=P('summary_base.md').read_text()
s+=f'[weft PR 524]({ci["url"]}) OPEN, MERGEABLE. Required checks 4/4 PASS (verify, telemetry-browser, dco, papers).\nCommit `{sha}`. [Tracker update]({tracker}).\n'
if len(s.splitlines())>30:raise ValueError('summary length')
P('SUMMARY_STRIKE15_GPU.md').write_text(s)
PY
(cd verified && sha256sum -c SHA256SUMS && python3 -I -B verify_results.py)
test "$(git -C "$w" rev-parse HEAD)" = "$(cat receipts/sha)"
test -z "$(git -C "$w" status --porcelain)"
diff -r --exclude=.ruff_cache verified "$w/tools/alpha-lru-layer2"
rm -rf -- "$w"
test ! -e "$w"
mkdir -p work
mv alpha.part build.py check_final.sh ci_base.py compose.py finish.sh grammar.part hygiene.sh inspect.py.tmp pr.md prepare_receipts.sh quant.md stage.sh summary_base.md theory.md title.txt verifier.py __pycache__ conclude.sh work/
wc -l SUMMARY_STRIKE15_GPU.md
cat SUMMARY_STRIKE15_GPU.md
