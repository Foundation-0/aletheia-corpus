"""Collect a time-bounded PR census with read-only gh api queries."""
import csv, json, re, subprocess, time, datetime, collections, sys
from pathlib import Path
BASE=Path(__file__).resolve().parents[2]/'portals_dec29_gln_pnp/shtuka_legs_door/door7_cross_repo_convergence'
owners=['Foundation-0','Moissanite-Labs','siliconcordat','ahrazzle','1337isnot1337']
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
def api(*args):
    for n in range(4):
        r=subprocess.run(['gh','api',*args],capture_output=True)
        if not r.returncode:return json.loads(r.stdout)
        time.sleep(2**n)
    raise ValueError(r.stderr[:400])
def gql(q):
    return api('graphql','-f','query=query {'+q+'}')['data']
def tab(path,head,rows):
    with open(path,'w') as f:
        w=csv.writer(f, delimiter='\t',lineterminator='\n')
        w.writerow(head.split())
        w.writerows(rows)
def rows(path):
    with open(path) as f: yield from csv.DictReader(f,delimiter='\t')
def collect():
    scope={}
    for i,owner in enumerate(owners):
        path=('orgs/'+owner+'/repos?type=all' if i<3 else 'user/repos?affiliation=owner' if i==3 else 'users/'+owner+'/repos?type=owner')
        for page in api('--paginate','--slurp',path+'&per_page=100'):
            for r in page:
                if r['owner']['login']!=owner:raise ValueError(r['full_name'])
                scope[r['full_name']]=r['private']
        print(utc(),owner,len(scope),flush=True)
    for name in ['constantterm/gln','lsernau/abc-lean']:scope[name]=False
    repos=sorted(scope)
    data={}
    def read(batch,cursor=None):
        q=' '.join('r%d:repository(owner:"%s", name:"%s"){defaultBranchRef{name target{oid}} pullRequests(states:OPEN,first:100,after:%s,orderBy:{field:CREATED_AT,direction:DESC}){totalCount pageInfo{endCursor hasNextPage} nodes{number title headRefOid headRefName baseRefOid baseRefName isDraft createdAt updatedAt author{login} changedFiles body}}}'%(i,*r.split('/'),json.dumps(cursor)) for i,r in enumerate(batch))
        result=gql(q)
        for i,r in enumerate(batch):
            x=result['r%d'%i]
            p=x['pullRequests']
            if not cursor:data[r]={'private':scope[r],'base':x['defaultBranchRef'],'prs':[]}
            data[r]['prs'].extend(p['nodes'])
            if p['pageInfo']['hasNextPage']:read([r],p['pageInfo']['endCursor'])
            data[r]['at']=utc()
            if len(set(m['number'] for m in data[r]['prs']))!=p['totalCount'] or len(data[r]['prs'])!=p['totalCount']:raise ValueError(r)
    for i in range(0,len(repos),15):
        read(repos[i:i+15])
        if i%75==0:print(utc(),i,flush=True)
    Path('.live.json').write_text(json.dumps(data))
def inventory():
    data=json.loads(Path('.live.json').read_text())
    files=collections.defaultdict(list)
    prev={(x['repository'],int(x['number'])):x for x in rows(BASE/'indexes/open.tsv') if x['repository'] in data}
    for x in rows(BASE/'indexes/open_files.tsv'):
        files[x['repository'],int(x['pr']),x['head']].append([x['change'],x['path'],x['additions'],x['deletions']])
    tab('repositories.tsv','repo private default tip open checkedUTC',([r,v['private'],(v['base'] or {}).get('name',''),(v['base'] or {'target':{}})['target'].get('oid',''),len(v['prs']),v['at']] for r,v in data.items()))
    ps=[];fs=[];delta=[]
    phrases=[('abc',r'\babc\b|abc[-_ ]?lean|AbcConjecture|AbcInequality|abcImproved|[Hh]all.{0,10}(?:gap|pillai)|deobfus|alp[oö]ge|lsernau|[sS]zpiro|Vojta'),('legs',r'shtu[ck]|chtouca|Jugendtraum|Busemann|heightedplace|langlands|constantterm/gln|2612\.0205|Kempf.{0,4}Ness|biextension|hermitian lattice'),('tensor',r'octonion|\bG2\b|Fano.{0,20}(?:plane|tensor|toric)|bilinear.{0,20}rank|tensor.{0,20}rank|trilinear|Killing form'),('coarse',r'lumpab|equilibri|coarse[-_ ]?grain|refinement defect|tower defect|stationar(y|ity)|nearSpan|Bruhat.Tits|adelic|Krawtchouk|Gumbel|torsion.{0,20}elliptic|gaussian.{0,20}(lattice|theta)|Harder.Narasimhan')]
    for r,v in data.items():
        for m in v['prs']:
            n=m['number'];h=m['headRefOid'];k=(r,n,h)
            a=files[k]
            old=prev.pop((r,n),{})
            status='same-head' if old.get('headSHA')==h else 'new' if not old else 'updated'
            if status!='same-head' or len(a)!=m['changedFiles']:
                print('refresh',r,n,status,m['changedFiles'],flush=True)
                a=[[x['status'].upper(),x['filename'],x['additions'],x['deletions']] for page in api('--paginate','--slurp',f'repos/{r}/pulls/{n}/files?per_page=100') for x in page]
                if api(f'repos/{r}/pulls/{n}')['head']['sha']!=h:raise ValueError(k)
            if len(a)!=m['changedFiles']:raise ValueError(k)
            if status!='same-head':delta.append([r,n,status,old.get('headSHA',''),h])
            terms=' '.join([m['title'],m['headRefName'],m['body'] or '']+[x[1] for x in a])
            flags=','.join(name for name,rx in phrases if re.search(rx,terms,re.I))
            ps.append([*k,m['headRefName'],m['baseRefOid'],m['baseRefName'],(m['author'] or {}).get('login',''),m['createdAt'],m['updatedAt'],m['isDraft'],len(a),status,flags,old.get('target',''),old.get('relation',''),m['title'],f'https://github.com/{r}/pull/{n}'])
            fs.extend([*k,*x] for x in a)
    for (r,n),x in prev.items():delta.append([r,n,'no-longer-open',x['headSHA'],''])
    tab('open.tsv','repo PR head branch baseSHA base author createdUTC updatedUTC draft paths delta screen priorDoor7Target priorDoor7Relation title url',ps)
    tab('paths.tsv','repo PR head status path additions deletions',fs)
    tab('changes.tsv','repo PR status oldHead newHead',delta)
    print(len(data),len(ps),len(fs),len(delta),utc())
if __name__=='__main__':
    if '--cached' not in sys.argv:collect()
    inventory()
