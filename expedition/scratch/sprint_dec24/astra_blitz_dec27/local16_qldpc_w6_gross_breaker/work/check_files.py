import ast,hashlib,re,json,sys,pathlib,collections,csv,os
from pathlib import Path
base=Path('deliverable')
paths=list(base.rglob('*'))
def require(t,reason):
 if not t:raise RuntimeError(reason)
for file in paths:
 require(not file.is_symlink() and file.name not in ['.lake','__pycache__'] and file.suffix not in ['.o','.pyc','.html'],file)
 if not file.is_file():continue
 txt=file.read_text()
 require(not re.search('LPI-|SOP-|LOCAL16|sprint_dec24|aletheia|—|/home/|/Users/|openai|anthropic|chatgpt|claude|gemini|gpt-|codex|mistral|grok|llama|deepseek|qwen|astra|blitz',txt,re.I),file)
 if file.suffix=='.py':
  for node in ast.walk(ast.parse(txt)):
   if isinstance(node,ast.Assert) or (isinstance(node,ast.Constant) and isinstance(node.value,(float,complex))):raise ValueError(file)
 if file.suffix=='.md':
  for ref in re.findall(r'\]\(([^)]+)\)',txt):
   if ref.startswith('https://'):continue
   require((file.parent/ref).exists(),ref)
 if file.suffix=='.lean':
  require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|opaque|Mathlib)\b',txt),file)
  require(re.findall('^import (.*)$',txt,re.M)==['Init'],file)
  require(txt.count('\ntheorem ')==txt.count('\n#print axioms ')==491,file)
m={line[66:]:line[:64] for line in (base/'SHA256SUMS').read_text().splitlines()}
actual={str(f.relative_to(base)):hashlib.sha256(f.read_bytes()).hexdigest()for f in paths if f.is_file() and f.name!='SHA256SUMS'}
require(m==actual,'manifest')
compare=list(csv.DictReader((base/'results/comparison.csv').read_text().splitlines()))
found=(base/'FINDINGS.md').read_text()
for row in compare:
 n,k,d,w=(row[t]for t in 'nkdw')
 match=f'| [`[[{n},{k},{d}]]`](data/codes/{n}-{k}-{d}.json) | '+ ' | '.join([row['board_single'],row['prior_sum'],'+'+row['gain'],row['other_sum'],row['score']])+' |'
 require(match in found.split('## Weight '+w)[1].split('##')[0],match)
print('hygiene, links, theorem count, tables and all',len(m),'digests pass')
