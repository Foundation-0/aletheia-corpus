set -euo pipefail
cd "$R"/erdos_203
if grep -rEni 'LPI-|SOP-|STRIKE-|EXP-|CS-|P702|AUDIT-|Wave |K-(0[6-9]|1[0-5])|/home/|/Users/|\.gemini/|expedition/|Astra|Codex|Gemini|Neon|Claude|GPT|OpenAI|Co-Authored-By|__pycache__|hf_[a-zA-Z0-9]{20}|gh[porsu]_[a-z0-9]{20}|github_pat_|sk-[a-zA-Z0-9_-]{20}|AKIA[A-Z0-9]{16}|PRIVATE KEY' . "$W"/pr.md "$W"/title.txt; then exit 1; fi
python3 -I -B - <<'PY'
import ast, pathlib, json, os
files=list(pathlib.Path('.').rglob('*'))
for p in files:
 if not p.is_file() or p.is_symlink() or (p.suffix not in ['.md','.py','.json'] and p.name!='SHA256SUMS'):raise AssertionError(p)
 if p.suffix=='.py':
  for node in ast.walk(ast.parse(p.read_bytes())):
   if isinstance(node,ast.Assert) or (isinstance(node,ast.BinOp) and isinstance(node.op,ast.Div) and ast.unparse(node.left)!="HERE") or isinstance(node,ast.Constant) and isinstance(node.value,(float,complex)):raise AssertionError((p,node.lineno))
with open(os.environ['W']+'/current.json') as f:listing=json.load(f)
overlap=set('erdos_203/'+p.name for p in files).intersection(i['path'] for pr in listing for i in pr['files'])
if overlap:raise AssertionError(overlap)
print('Files',len(files),'open PRs checked',len(listing),'zero overlap, true division, floats, assertions or bytecode')
PY
sha256sum -c SHA256SUMS
sha256sum -c "$W"/frozen.sha
