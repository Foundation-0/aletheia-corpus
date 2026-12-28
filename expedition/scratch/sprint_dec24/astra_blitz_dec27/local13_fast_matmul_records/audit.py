from pathlib import Path
import ast, hashlib, re, subprocess, shutil
root=Path('deliverable')
dst=Path('negative')
dst.mkdir(exist_ok=True)
for p in root.rglob('*'):
 if not p.is_file() or p.is_symlink() or p.suffix in ['.pyc','.o','.html'] or p.name.startswith('.'):
  raise ValueError(p)
 s=p.read_text()
 if re.search(r'/home/|LPI-|SOP-|LOCAL13|sprint_dec24|aletheia|—|OpenAI|ChatGPT|Codex|Claude|Gemini|AlphaEvolve|AlphaTensor|Google|Anthropic|GPT-|DeepMind|sorry|admit|\baxiom\b|native_decide|unsafe',s,re.I):
  raise ValueError('name or forbidden token '+p.name)
 if p.suffix=='.py':
  if any(isinstance(n,ast.Assert) or isinstance(n,ast.Constant) and isinstance(n.value,float) for n in ast.walk(ast.parse(s))): raise ValueError('code')
  shutil.copy2(p,dst)
 if p.suffix=='.txt':shutil.copy2(p,dst)
print('file and syntax checks passed')
for p,idx in [('factors.txt',2),('reference.txt',0),('ternary.txt',1),('circuit.txt',0)]:
 dest=dst/p
 txt=dest.read_text()
 data=txt.splitlines()
 row=data[1].split()
 val=int(row[idx])
 if not val:raise ValueError(idx)
 row[idx]=str(-val);data[1]=' '.join(row)
 dest.write_text('\n'.join(data)+'\n')
 for tool in ['oracle_a.py','oracle_b.py']:
  rc=subprocess.run(['python3','-I','-B','-O',str(dst/tool)],capture_output=True)
  if rc.returncode==0 or b'Error' not in rc.stderr:raise ValueError(p)
  print(tool,p,'reject',rc.returncode)
 dest.write_text(txt)
for py in ['oracle_a.py','oracle_b.py']:
 for flags in [[],['-O'],['-W','error']]:
  data=subprocess.check_output(['python3','-I','-B',*flags,str(root/py)])
  print(py,flags,hashlib.sha256(data).hexdigest())
