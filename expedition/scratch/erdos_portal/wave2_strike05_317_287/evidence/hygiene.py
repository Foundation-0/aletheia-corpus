import ast,json,re,sys
from pathlib import Path
s=Path.cwd()
d=Path(sys.argv[1])
files=list(s.rglob('*'))
banned=re.compile(r'LPI-|SOP-|STRIKE-|EXP-|CS-|P702|AUDIT-|Wave |K-(?:0[6-9]|1[0-5])|/home/|/Users/|\.gemini/|expedition/|Astra|Codex|Gemini|Neon|Claude|GPT|OpenAI|Co-Authored-By|__pycache__|\.py[co]\b|weights|secret|(?:gh[pousr]_|hf_|github_pat_|sk-)[a-z0-9_-]{16,}|AKIA[A-Z0-9]{16}|BEGIN .*PRIVATE KEY',re.I)
for f in files+[d/'title',d/'pr.md']:
 if f.is_symlink() or not f.is_file() or f.name.endswith(('.pyc','.pyo')):raise AssertionError(f)
 raw=f.read_text()
 hit=banned.search(f.name+'\n'+raw)
 if hit: raise AssertionError((f,hit.group()))
 if f.suffix=='.py':
  for n in ast.walk(ast.parse(raw)):
   if isinstance(n,ast.Assert) or isinstance(n,ast.BinOp) and isinstance(n.op,ast.Div) and ast.unparse(n.left) not in ("root","ROOT") or isinstance(n,ast.Constant) and isinstance(n.value,(float,complex)) or isinstance(n,ast.Name) and n.id=='float':raise AssertionError((f,n))
 if f.suffix=='.json':
  def reject(s):
   raise AssertionError(s)
  json.loads(raw,parse_float=reject,parse_constant=reject)
prs=json.loads((d/'preflight.json').read_text())
for pr in prs:
 if len(pr['files'])!=pr['changedFiles']: raise AssertionError(('truncated',pr['number']))
 for row in pr['files']:
  name=row['path']
  if name.startswith('studies/erdos_317_287/') or name in {'studies','studies/erdos_317_287'}:
   raise AssertionError(name)
print('HYGIENE=PASS',len(files),'files',len(prs),'open PRs',sum(p['changedFiles'] for p in prs),'paths')
