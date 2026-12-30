"""Compare both rolling snapshots and index the intervening PR events."""
from snapshot import *
import gzip
def table(path):
    return {(r['repo'],r['PR']):r for r in rows(path+'open.tsv')}
def stats(path):
    a=table(path)
    targets=collections.defaultdict(set)
    for r in rows(path+'paths.tsv'):
        k=r['repo'],r['PR']
        if a[k]['head']!=r['head']:raise ValueError(k)
        targets[k].add(r['path'])
    if any(len(targets[k])!=int(p['paths']) for k,p in a.items()): raise ValueError(path)
    for r in rows(path+'repositories.tsv'):
        if sum(k[0]==r['repo'] for k in a)!=int(r['open']):raise ValueError(r)
    print(path,'open',len(a),len(set(k[0] for k in a)),sum(bool(r['screen']) for r in a.values()))
    c=collections.Counter()
    for (repo,n),p in a.items():
        c[repo.split('/')[0]]+=int(p['paths'])
    print(c)
    return a
a=stats('')
b=stats('later/')
ks=sorted(k for k in a.keys()|b.keys() if a.get(k,{}).get('head')!=b.get(k,{}).get('head'))
out=[]
for i in range(0,len(ks),15):
    batch=ks[i:i+15]
    q=' '.join('r%d:repository(owner:"%s", name:"%s"){pullRequest(number:%s){state headRefOid mergedAt closedAt mergeCommit{oid}}}'%(i,*repo.split('/'),n) for i,(repo,n) in enumerate(batch))
    info=gql(q)
    for j,k in enumerate(batch):
        p=info['r%d'%j]['pullRequest']
        out.append([*k,a.get(k,{}).get('head',''),b.get(k,{}).get('head',''),p['state'],p['headRefOid'],p['closedAt'],p['mergedAt'],(p['mergeCommit'] or {}).get('oid',''),utc()])
tab('between.tsv','repo PR first second followupState followupHead closedUTC mergedUTC mergeSHA checkedUTC',out)
print('event states',collections.Counter(x[4] for x in out))
tips={p['repo']:p['tip'] for p in rows('later/repositories.tsv')}
base={(r['repo'],r['path']):r['blob'] for r in rows(BASE/'indexes/sources.tsv')}
from urllib.parse import quote
# Two extra default trees for which the original Door 7 core did not give current coverage.
for repo in ('Foundation-0/math0','Foundation-0/aletheia'):
    h=tips[repo]
    tree=api('repos/'+repo+'/git/trees/'+h+'?recursive=1')
    if tree['truncated']:raise ValueError(repo)
    name=repo.split('/')[1]+'_tip.tsv'
    tab(name,'repo commit path blob bytes d7same',([repo,h,r['path'],r['sha'],r.get('size',''),r['sha']==base.get((repo,r['path']))] for r in tree['tree'] if r['type']=='blob'))
    print(name,len(tree['tree']))
    with gzip.GzipFile(name+'.gz','wb',mtime=0) as f:f.write(Path(name).read_bytes())
    Path(name).unlink()
