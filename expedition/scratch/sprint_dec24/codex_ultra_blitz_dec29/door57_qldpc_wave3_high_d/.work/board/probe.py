from pathlib import Path
import csv, subprocess as sp, sys,json
sys.path.insert(0,'.work/board/verify');import check_frontier as F
git=['git','-C','.work/board/base.git']
def run(*x):return sp.check_output(git+list(x),text=True).splitlines()
p=sp.Popen(git+['cat-file','--batch'],stdin=sp.PIPE,stdout=sp.PIPE)
def readrev(rev,slug,prefix):
 p.stdin.write(f'{rev}:{prefix}/{slug}.json\n'.encode());p.stdin.flush()
 head=p.stdout.readline().strip().split()[-1]
 if head==b'missing':return
 body=p.stdout.read(int(head));p.stdout.read(1)
 return json.loads(body)
db=[]
def inspect(rev,slug):
 if not slug[0].isdigit() or int(slug.split('-')[0])>200:return
 d=readrev(rev,slug,'codes')
 r=F.row_of(d,slug)
 cert=readrev(rev,slug,'certs')
 db.append((r['n'],r['k'],r['d'],r['w'],['local-2d-single','local-2d-bilayer','unrestricted'].index(r['locality_class']),r['code_type']=='CSS',F.proved_distance(d,cert)))
for f in run('ls-tree','--name-only','-r','live','codes'):
 inspect('live',Path(f).stem)
for pr in json.load(open('/tmp/door57_pr100.json')):
 h=pr['headRefOid']
 for f in run('diff','--name-only','--no-renames','--diff-filter=AM','live...'+h,'--','codes'):
  inspect(h,Path(f).stem)
print(len(db));p.stdin.close();p.wait()
with open('results/inventory/thresholds.csv','w') as f:
 out=csv.writer(f,lineterminator='\n');out.writerow('locality w d n k css_k_all all_k packed_k'.split())
 for l in range(3):
  for w in range(4,9):
   for d in range(6,17):
    a,b,c,u=[[0]*201 for _ in range(4)]
    for n,k,e,v,r,css,lb in db:
     if v>w or e<d:continue
     c[n]=max(c[n],k)
     if not css:continue
     b[n]=max(b[n],k)
     if r>l:continue
     a[n]=max(a[n],k)
     if lb>=d:u[n]=max(u[n],k)
    for i in range(1,len(a)):
     for ar in a,b,c: ar[i]=max(ar[i],ar[i-1])
     u[i]=max(u[i],u[i-1],max((u[t]+u[i-t] for t in range(1,i//2+1)),default=0))
     out.writerow((l,w,d,i,a[i],b[i],c[i],max(a[i],u[i])))
