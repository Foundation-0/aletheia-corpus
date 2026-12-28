import csv,os,sys,json,urllib.request as u,time
from pathlib import Path
W=Path(os.environ['W'])
P=Path(os.environ['P'])
S=Path(os.environ['S'])
with open('data/board.csv') as f: rows=[(*map(int,r[:4]),*r[4:]) for r in list(csv.reader(f))[1:]]
previous=[(158,44,9,8),(152,16,11,7),(120,12,11,7),(138,12,11,6),(96,16,9,8),(94,26,7,8),(118,10,10,6),(116,8,11,6),(126,42,8,8)]
def best(N,W,D):
 return max([0]+[k for n,k,d,w,*rest in rows+previous if w<=W and d>=D and n<=N])
def save(slug,h):
 (W/'h'/f'{slug}.json').write_text(json.dumps(h,separators=(',',':'))+'\n')
def get(slug):
 file=slug+'.json'
 if (W/'h'/file).exists():return
 if (P/file).exists():save(slug,json.loads((P/file).read_text()));return
 try:
  resp=u.urlopen('https://qecchallenge.com/codes/'+file,timeout=8)
  obj=json.loads(resp.read())
  save(slug,obj['checks'])
  time.sleep(0.14)
 except Exception as exc:print(slug,exc,flush=True)
if __name__=='__main__':
 a=[[[17,19],[7],[5]],[[9],[3,6],[8]]]
 b=[[[7,20],[10],[3]],[[15],[1,16],[18]]]
 def qc(x,y,t):
  return [[21*j+(i+t*k)%21 for j,r in enumerate(row+other) for k in r] for row,other in zip(x,y) for i in range(21)]
 save('126-42-8-qc',dict(X=qc(a,b,1),Z=qc(b,a,-1)))
 for f in (S/'data/codes').glob('*.json'):save(f.stem,json.loads(f.read_text())['checks'])
 for s in ('154-22-10-b 176-48-10 168-46-10 160-44-10 150-32-6 110-10-7 132-22-12 144-24-12-b 192-32-14 146-18-14 168-24-10 112-28-8 132-44-8-b 128-40-8 120-24-8-b 150-30-8 154-14-8 112-6-8 140-6-10 114-4-11 165-12-14 180-16-14 168-14-14 180-22-14 192-24-11 160-32-11 184-50-10 192-52-10 128-16-9').split():get(s)
 for n,k,d,w,s,t in rows:
  if 45<=n<=192 and 5<=w<=8 and 6<=d<=14 and (best(n-2,w,d-1)<k or (d>=8 and best(n-6,w,d-1)<k) or (d>=7 and best(n-2,w,d)<k)):
   get(s)
