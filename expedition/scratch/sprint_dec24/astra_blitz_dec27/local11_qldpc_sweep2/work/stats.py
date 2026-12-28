import os,sys,json,collections,glob,csv
from pathlib import Path
W=Path(os.environ['W'])
def rank(rows):
 b={}
 for r in rows:
  u=sum(1<<i for i in r)
  while u and u.bit_length() in b:u^=b[u.bit_length()]
  if u:b[u.bit_length()]=u
 return len(b)
def info(s):
 n=int(s.split('-')[0])
 h=json.loads((W/'h'/f'{s}.json').read_text())
 print(s,max(map(len,h['X']+h['Z'])),end=' ')
 for t in 'XZ':
  a=h[t];r=rank(a)
  pa=[i for i in range(n) if rank([row for row in a if i not in row])==r-1]
  print(t,len(a)-r,len(pa),end=' ')
 print()
if __name__=='__main__':
 for f in sorted((W/'h').glob('*.json')):
  if int(f.stem.split('-')[2])>=12:info(f.stem)
