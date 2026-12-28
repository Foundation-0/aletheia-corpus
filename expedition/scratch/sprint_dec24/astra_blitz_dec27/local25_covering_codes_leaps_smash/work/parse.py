import re,math
from bs4 import BeautifulSoup
from pathlib import Path
ex={tuple(map(int,x.split())) for x in open('exclude.tsv').read().strip().split('\n')[1:]}
L={}
for a in BeautifulSoup(Path('cc').read_text(),'html.parser').select('a.cell-link'):
 q,n,r=map(int,a['href'].split('-')[-3:])
 v=[int(x.strip('$').replace('{,}','').replace(',','')) for x in a.stripped_strings if '$' in x]
 if len(v)>1:L[q,n,r]=v[:2]
K={}
for file in ['6-21','4-5','3','2','mixed']:
 for x in open(file+'.txt'):
  if m:=re.search('Bounds on K(\\d+)',x):q=int(m[1])
  if m:=re.search(r'R\s*=\s*(\d+)',x):r=int(m[1])
  if not (m:=re.match(r'\s*(\d+)\s+(?:(\d+)\s+)?[a-z] (\d+[–-].*)',x)):continue
  for i,(lo,hi) in enumerate(re.findall(r'(\d+)[–-](\d+)',x)):
   if file=='mixed': key=(int(m[1]),int(m[2]),r+i)
   else:key=(q,int(m[1]),r+i)
   K[file,key]=[int(lo),int(hi)]
M={k:v for (f,k),v in K.items() if f=='mixed'}
P={k:v for (f,k),v in K.items() if f in ('6-21','4-5')}
P.update(L)
for q,n,r,l in re.findall(r'\b([45]) +(\d+) +(\d+) +[0-9]+ +(\d+) +[0-9]+',open("gp.txt").read().split("Table 2:")[-1].split("Table 3:")[0]):
 k=tuple(map(int,[q,n,r]))
 if k in P:P[k][0]=max(int(l),P[k][0])
P={k:v for k,v in P.items() if k not in ex}
if __name__=='__main__':print(len(M),len(L),len(P));print(*[(k,v) for k,v in P.items() if k[0]>=4 and k[2]>1],sep='\n')
