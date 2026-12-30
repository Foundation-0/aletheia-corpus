"""Fill changed Lean and selected text coverage at pinned heads with read-only gh api."""
from snapshot import rows, gql
import csv,gzip,hashlib,json,re,subprocess,collections,io
def packed(name):
    with gzip.open(name+'.tsv.gz','rt') as f:
        yield from csv.DictReader(f,delimiter='\t')
def blob(b):
    return hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()
k=lambda r:(r['repo'],r['PR'],r['head'])
flagged={k(r) for pre in ('','later/') for r in rows(pre+'open.tsv') if r['screen']}
wanted={}
for pre in ('','later/'):
    for r in rows(pre+'paths.tsv'):
        p=r['path']
        if p.lower().endswith('.lean') or (k(r) in flagged and p.lower().endswith(('.md','.rst','.tex','.txt','.org','.py','.wl','.jl','.rs','.js','.ts','.c','.cpp','.sh','.sage','.hs','.toml','.yml','.yaml'))):
            wanted[k(r)+(p,)]=r['status']
prior={(r['repo'],r['pr'],r['head'],r['file']):r for r in packed('pr_source')}
base={(r['repo'],r['path'],r['blob']) for r in packed('d7_sources')}
extra={}
for repo in ('math0','aletheia'):
    for r in packed(repo+'_tip'):
        if r['path'].lower().endswith('.lean') and (r['repo'],r['path'],r['blob']) not in base:
            key=(r['repo'],'tip',r['commit'],r['path'])
            wanted[key]='DEFAULT'
            extra[key]=r['blob']
out={}
for key,change in wanted.items():
    if key in prior:
        r=prior[key]
        out[key]=[r['blob'],'local',r['lines'],r['firstTopicAt'],r['topic'],r['declarations']]
    elif change in ('REMOVED','DELETED'):
        out[key]=['','removed','','','','']
rx=re.compile(r'abc[-_]lean|alp[oö]ge|lsernau|AbcConjecture|AbcInequality|HallPillai|Shtuka|Jugendtraum|2612\.0205|constantterm/gln|Kempf.Ness|octonion|BusemannPairing|WittVanishing|GradedDistance|adelicmodel|ca[tT]zerocone|HeightedPlaceSystem|RefinedDefect|coarse.grain|lumpab|bilinear rank|G2.{0,9}torus|projected swap',re.I)
de=re.compile(r'^\s*(?:@\[.*?\]\s*)?(?:(?:noncomputable|private|protected|partial|unsafe|public)\s+)*(theorem|lemma|structure|class|def|abbrev|inductive|axiom)\s+([^ (\[:{]+)')
def batch(keys):
    q=' '.join('r%d:repository(owner:"%s",name:"%s"){object(expression:%s){oid ... on Blob {text byteSize}}}'%(i,*repo.split('/'),json.dumps(h+':'+p)) for i,(repo,n,h,p) in enumerate(keys))
    try: data=gql(q)
    except Exception:
        if len(keys)==1:raise
        m=len(keys)//2
        batch(keys[:m])
        batch(keys[m:])
        return
    for i,key in enumerate(keys):
        r=data['r%d'%i]['object']
        if not r:raise ValueError(key)
        oid=r['oid']
        if key in extra and extra[key]!=oid:raise ValueError(key)
        b=(r.get('text') or '').encode()
        if blob(b)!=oid:
            b=subprocess.check_output(['gh','api','-H','Accept: application/vnd.github.raw+json','repos/'+key[0]+'/git/blobs/'+oid])
        if blob(b)!=oid:raise ValueError(key)
        ls=b.decode('utf8','replace').split('\n')
        hit=[];ds=[]
        for j,line in enumerate(ls,1):
            if not hit and (m:=rx.search(line)):hit=[j,m[0]]
            if key[-1].lower().endswith('.lean') and (m:=de.match(line)):ds.append('%d:%s:%s'%(j,*m.groups()))
        out[key]=[oid,'remote',len(ls)-int(not ls[-1]),*(hit or ['','']),' '.join(ds)]
todo=sorted(wanted.keys()-out.keys())
print('wanted',len(wanted),'extra',len(extra),'query',len(todo),flush=True)
def save():
    with gzip.GzipFile('lean_screen.tsv.gz','wb',mtime=0) as z:
        buf=io.StringIO()
        writer=csv.writer(buf,delimiter='\t',lineterminator='\n')
        writer.writerow('repo PR head path change blob via lines firstTopicAt topic declarations'.split())
        for key,r in sorted(out.items()):writer.writerow([*key,wanted[key],*r])
        z.write(buf.getvalue().encode())
for i in range(0,len(todo),15):
    batch(todo[i:i+15])
    if i%150==0:save();print(i,flush=True)
save()
print('file groups',collections.Counter((key[1]=='tip',key[-1].lower().endswith('.lean'),r[1]) for key,r in out.items()))
print('extra matches',[(key[0],key[1],key[-1],r[3],r[4]) for key,r in out.items() if r[1]=='remote' and r[3]][:60])
