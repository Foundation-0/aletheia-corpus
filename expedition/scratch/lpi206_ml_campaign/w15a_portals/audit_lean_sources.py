from pathlib import Path
import re,json,collections
base=Path(__file__).parent
root=base/'repos'
patterns=re.compile(r'\b(?:sorry|admit|axiom|opaque|native_decide|classical|theorem|def)\b')
def clean(s):
 out=list(s);i=0;depth=0;string=False
 while i<len(s):
  if depth:
   if s.startswith('/-',i): out[i:i+2]='  ';depth+=1;i+=2
   elif s.startswith('-/',i): out[i:i+2]='  ';depth-=1;i+=2
   else:
    if s[i]!='\n':out[i]=' '
    i+=1
  elif string:
   if s[i]=='\\' and i+1<len(s):out[i:i+2]='  ';i+=2
   elif s[i]=='"':out[i]=' ';string=False;i+=1
   else:
    if s[i]!='\n':out[i]=' '
    i+=1
  elif s.startswith('/-',i):out[i:i+2]='  ';depth=1;i+=2
  elif s.startswith('--',i):
   j=s.find('\n',i);j=len(s) if j<0 else j;out[i:j]=' '*(j-i);i=j
  elif s[i]=='"':out[i]=' ';string=True;i+=1
  else:i+=1
 return ''.join(out)
counts=collections.defaultdict(collections.Counter); files=collections.Counter();hits=[]
for f in sorted(root.rglob('*.lean')):
 if '.git' in f.parts or '.lake' in f.parts:continue
 repo=f.relative_to(root).parts[0];files[repo]+=1
 s=f.read_text(errors='replace'); c=clean(s)
 for m in patterns.finditer(c):
  w=m.group();line=c.count('\n',0,m.start())+1;counts[repo][w]+=1
  if w not in ('theorem','def','classical'):
   src=s.splitlines()[line-1].strip();hits.append(f'{repo}\t{f.relative_to(root)}:{line}\t{w}\t{src}')
(base/'lean_scan_hits.tsv').write_text('\n'.join(hits)+'\n')
(base/'lean_scan_counts.json').write_text(json.dumps({'method':'lexical comment/string stripping; tokens, not Lean AST or dependency closure; #print axioms is a hit','files':dict(files),'counts':{k:dict(v) for k,v in counts.items()}},indent=2)+'\n')
print(json.dumps({'files':dict(files),'counts':{k:dict(v) for k,v in counts.items()}},indent=2))
