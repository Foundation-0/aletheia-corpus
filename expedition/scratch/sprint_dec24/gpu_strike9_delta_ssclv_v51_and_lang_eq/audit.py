"""Local release audit. Reads the raw and decoded payload of every public file."""
import ast, gzip, json, re
from pathlib import Path
from collections import Counter
root=Path('deliverable')
def inspect():
 stats=Counter()
 pattern=r'(/home/|GPU_STRIKE|STRIKE\d|LPI-|SOP-|Track S\d|EXP-Q|AUDIT-|CS-|codex|astra|claude|opus|gemini|vibe|mistral|nano|flash|nemotron|dory|nvidia|—|cuGraphInstantiateWithFlags)'
 for p in sorted(root.rglob("*")):
  if p.is_dir():continue
  stats[p.suffix]+=1
  data=p.read_bytes() if p.suffix!='.gz' else gzip.decompress(p.read_bytes())
  text=data.decode()
  if found:=re.findall(pattern,text,flags=re.I):
   print(p,Counter(found))
  if p.suffix=='.py':
   tree=ast.parse(text)
   for node in ast.walk(tree):
    if isinstance(node,(ast.For,ast.AsyncFor)):
     def names(x):
      return {v.id for v in ast.walk(x.target) if isinstance(v,ast.Name)}
     for child in ast.walk(node):
      if child!=node and isinstance(child,(ast.For,ast.AsyncFor,ast.comprehension)) and names(node)&names(child):
       print('loop overlap',p,node.lineno,names(node)&names(child))
  if p.name.endswith('.nvml.json'):
   meta=json.loads(text)
   for key in ['energy_j_per_tok','energy_tok_per_j','energy_wh_run','max_sample_gap_s','nvml_avg_power_w','sample_count','disclaimer']:
    if not meta.get(key):raise ValueError((p,key))
 print(stats)
if __name__=='__main__':inspect()
