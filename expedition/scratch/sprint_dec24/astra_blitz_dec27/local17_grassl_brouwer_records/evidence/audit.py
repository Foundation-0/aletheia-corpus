from pathlib import Path
import ast, re
d=Path("deliverable")
for p in sorted(d.rglob('*')):
 if p.name in ['.lake','__pycache__'] or p.suffix in ['.o','.html','.pyc','.olean'] or p.is_symlink():
  raise ValueError(p)
 if not p.is_file():continue
 t=p.read_text()
 if re.search(r'/home/|LPI-|SOP-|LOCAL17|sprint_dec24|aletheia|—|OpenAI|ChatGPT|Codex|Gemini|Anthropic|Claude|GPT-|DeepSeek|Astra|blitz_dec',t,re.I):
  raise ValueError(('text',p))
 if t!=t.rstrip()+'\n' or any(s.rstrip()!=s for s in t.splitlines()):raise ValueError(('whitespace',p))
 if p.suffix=='.lean':
  if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',t) or re.findall(r'^import (.*)',t,re.M)!=['Init']:raise ValueError('Lean check')
  print('theorems',len(re.findall(r'^(?:private )?theorem ',t,re.M)))
 if p.suffix=='.py':
  for node in ast.walk(ast.parse(t)):
   if isinstance(node,(ast.Assert,ast.Div)) or isinstance(node,ast.Constant) and isinstance(node.value,float):raise ValueError(p)
 print('clean',p)
