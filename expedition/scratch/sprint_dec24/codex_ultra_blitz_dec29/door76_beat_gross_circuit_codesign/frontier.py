"""Recover the pinned published-parameter frontier from a tree and local blob caches."""
from pathlib import Path
import sys,json,re,hashlib,csv
from collections import Counter

def tuple4(c):
    checks=c['checks']
    if 'S' in checks:
        w=max(len(set(h['X'])|set(h['Z'])) for h in checks['S'])
    else:w=max(map(len,checks['X']+checks['Z']))
    return [c['n'],c['k'],c['distance']['d'],w]

def main(work,caches):
    sha,commit,date=(work/'live').read_text().splitlines()
    tree=json.loads((work/'live_tree').read_bytes())
    if tree['truncated'] or tree['sha']!=sha:raise ValueError('tree')
    board={};count=0
    for rec in tree['tree']:
        name=rec['path']
        if not re.match('codes/[0-9]+-.*[.]json$',name) or int(name.split('/')[1].split('-')[0])>180:continue
        for folder in caches:
            path=folder/Path(name).name
            if not path.is_file():continue
            b=path.read_bytes()
            if hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==rec['sha']:break
        else:raise ValueError(name)
        count+=1
        c=json.loads(b)
        if c['distance']['d']<10 or c['k']<4:continue
        params=tuple4(c)
        if params[3]<=6:
            board[Path(name).stem]=dict(nkdw=params,blob=rec['sha'],kind=c['code_type'])
    prs=[]
    for pr in json.loads((work/'live_pulls').read_bytes()):
        m=re.search(r'\[\[(\d+),\s*(\d+),\s*(\d+)\]\]',pr['title'])
        item=dict(number=pr['number'],head=pr['head']['sha'],updated=pr['updated_at'],title_parameters=list(map(int,m.groups())) if m else None)
        if m and int(m[1])<=180 and int(m[2])>=4 and int(m[3])>=10:
            b=(work/('pr'+str(pr['number']))).read_bytes()
            item.update(nkdw=tuple4(json.loads(b)),sha256=hashlib.sha256(b).hexdigest())
        prs.append(item)
    result=Path('results/frontier')
    result.mkdir(exist_ok=True)
    snapshot=dict(repository='unitaryfoundation/qldpc-challenge',commit_utc=commit,read_utc=date,sha=sha,checked_entries=count,main=board,open=prs)
    (result/'snapshot.json').write_text(json.dumps(snapshot,indent=2)+'\n')
    print(count,len(board),len(prs))
    with (result/'comparison.csv').open('w') as handle:
        writer=csv.writer(handle,lineterminator='\n')
        writer.writerow(['row','n','k','d','w','relation','example'])
        counter=Counter()
        with open('results/sweep/filtered.csv') as f:
            for i,r in enumerate(csv.DictReader(f),1):
                params=[int(r[key]) for key in ['n','k','d','w']]
                n,k,d,w=params
                better=[];ties=[]
                for slug,item in list(board.items())+[('PR'+str(pr['number']),pr) for pr in prs if 'nkdw' in pr]:
                    a,b,e,z=item['nkdw']
                    if params==item['nkdw']:ties.append(slug)
                    elif a<=n and b>=k and e>=d and z<=w:better.append(slug)
                relation='dominated' if better else 'tie' if ties else 'review'
                counter[relation]+=1
                writer.writerow([i,*params,relation,(better or ties or [''])[0]])
    print(counter)
if __name__=='__main__':main(Path(sys.argv[1]),list(map(Path,sys.argv[2:])))
