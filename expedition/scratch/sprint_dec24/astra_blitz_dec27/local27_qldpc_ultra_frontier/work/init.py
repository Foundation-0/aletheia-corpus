import json,csv,glob
from pathlib import Path
def pull(i):
 files=glob.glob(f'../local{i}_*qldpc*/deliverable/data/codes/*.json')
 for f in files:
  a=json.load(open(f));yield tuple(a[t] for t in ['n','k','d','w'])
def read(f):
 return [tuple(map(int,x[:4])) for x in list(csv.reader(open(f)))[1:]]
prior=read(glob.glob('../local16_qldpc*/deliverable/data/prior.csv')[0])
print(set(prior)-set(pull(3))-set(pull(11)),set(pull(3))|set(pull(11)) -set(prior))
prior+=list(pull(16))
if len(set(prior))!=92:raise Exception()
with open('deliverable/data/prior.csv','w') as f:
 w=csv.writer(f,lineterminator='\n');w.writerow(['n','k','d','w']);w.writerows(sorted(prior))
entries=prior+read('deliverable/data/board.csv')
for w,m in [(5,22),(6,16),(6,14),(6,12),(6,18),(7,10),(8,10),(8,8),(8,12)]:
 print('w',w,'width',m)
 for d in range({5:8,6:10,7:12,8:14}[w],{5:15,6:19,7:17,8:21}[w]):
  N=500 if w==6 else 450 if w==5 else 480
  best=[0]*(N+1)
  for a,b,c,e in entries:
   if c>=d and e<=w and a<=N and best[a]<b:
    for j in range(a,N+1):best[j]=max(best[j],b+best[j-a])
  print('d',d,' '.join(f'{n}:{2*n//m+4*(m==w==8)-best[n]:+}' for n in range((180+m-1)//m*m,N+1,m) if 2*n//m+4*(m==w==8)>best[n]))
