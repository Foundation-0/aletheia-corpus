set -euo pipefail
d=/tmp/wt_strike15_alpha_lru_gpu/tools/alpha-lru-layer2
p=../strike14_deep_coarse_graining/round2_astra_gpu
(cd "$d" && sha256sum -c "$OLDPWD/receipts/before.sha256" && python3 -I -B verify_results.py --build && python3 -I -B verify_results.py)
python3 compose.py "$d"
python3 - "$d" "$p" <<'PY'
import json,sys,pathlib
d,p=map(pathlib.Path,sys.argv[1:])
for b in json.loads((d/'STAGE1_VERDICT.json').read_text())['budgets']:
 old=json.loads((p/'receipts'/f"width_{b['width']}.json").read_text())
 c=b['corpora']['cpython']
 ref=old['corpora']['cpython']
 for key in ['raw_sha256','bytes','l1','test_escapes','literal_bits','framing_bits']:
  if c[key]!=ref[key]:raise ValueError(key)
 for a,prior in zip(list(c['arms'])[:4], ['l1_baseline','l2_factored_supersymbol','l2_entropy_spike','lhsq_bi_full']):
  aa=c['arms'][a]
  for key,val in aa.items():
   if val!=ref['arms'][prior][key]:raise ValueError(key)
  def series(data,arm):
   return [r['bpb'] for r in data['runs'] if r['corpus']=='cpython' and r['arm']==arm]
  diff=max(abs(x-y) for x,y in zip(series(b,a),series(old,prior),strict=True))
  print(b['width'], a,'max absolute change from prior CPython fit', diff)
PY
cat "$d"/README.md | head -47
cat summary_base.md
bash hygiene.sh "$d"/*.md "$d"/STAGE1_VERDICT.json
