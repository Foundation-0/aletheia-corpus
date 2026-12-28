import sys,os,csv,json
from pathlib import Path
with open('data/board.csv') as f:rows=[(*map(int,r[:4]),*r[4:]) for r in list(csv.reader(f))[1:]]
with open('data/earlier.csv') as f:rows.extend([(*map(int,r),'-','exact') for r in list(csv.reader(f))[1:]])
files=list(sorted(Path(os.environ['W'],'h').glob('*.json')))
for f in sorted(files,key=lambda f: (f.stem not in ('158-44-9','126-42-8-qc','160-44-10','154-22-10-b','176-48-10'),int(f.name.split('-')[2].split('.')[0]))):
 n,k,d=map(int,f.stem.split('-')[:3])
 h=json.loads(f.read_text())
 x,z=h['X'],h['Z']
 w=max(map(len,x+z))
 if w>8 or max(len(x),len(z))>128:continue
 print(f.stem,n,len(x),len(z),w)
 for r in x+z:print(len(r),*r)
 print(k,d,*[max([0]+[K for N,K,D,V,*_ in rows if N<=n-l and D>=d-de and V<=w]) for de in range(3) for l in (1,2,3,4,6,8,10,12)])
