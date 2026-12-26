import json, re, sys
from pathlib import Path
folder=Path(sys.argv[1])
rx=re.compile(r'LPI-|SOP-|STRIKE-|EXP-|CS-|P698|P702|AUDIT-|Wave |K-(0[6-9]|1[0-5])|/home/|/Users/|\.gemini/|expedition/|Astra|Codex|Gemini|Neon|Claude|GPT|OpenAI|Co-Authored-By|__pycache__|(?:gh[pousr]_|hf_|github_pat_|sk-)[A-Za-z0-9_\-]{16,}|AKIA[0-9A-Z]{16}|BEGIN .*PRIVATE KEY|\.safetensors|\.gguf|\.pyc\b',re.I)
paths=list(folder.rglob('*'))+[Path('body.md'),Path('title.txt')]
for path in paths:
 if path.is_symlink() or not path.is_file() or path.suffix not in {'.py','.md','.txt','.json'}:raise AssertionError(path.name)
 m=rx.search(path.name+'\n'+path.read_text())
 if m:raise AssertionError((path.name,m.group(0)))
prs=json.load(open('open-latest.json'))
for pr in prs:
 if pr['changedFiles']!=len(pr['files']):raise AssertionError('truncated paths')
 for f in pr['files']:
  if f['path'].split('/')[0]==folder.name:raise AssertionError('overlap')
print('Hygiene PASS',len(paths)-2,'files + PR prose.',len(prs),'other open PRs,',sum(x['changedFiles'] for x in prs),'paths checked, no overlap.')
