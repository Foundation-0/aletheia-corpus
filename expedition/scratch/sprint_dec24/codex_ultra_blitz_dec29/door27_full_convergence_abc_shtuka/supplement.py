"""Read-only follow-up for blobs not in the local object store and Atlas PR history."""
from snapshot import *
import hashlib, gzip, base64
sha=lambda b:hashlib.sha256(b).hexdigest()
def oid(b):return hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()
atlas=Path('[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231')
cs=subprocess.check_output(['git','-C',atlas,'log','-n','5','--format=%H']).decode().splitlines()
diff={}
at=[]
for c,parent in reversed(list(zip(cs,cs[1:]))):
    info=api('repos/facebookresearch/atlas-lean/commits/'+c)
    if info['parents'][0]['sha']!=parent:raise ValueError(c)
    for f in info['files']:
        at.append([c,parent,f['filename'],f['sha'],f['status']])
        if f['status']=='removed':diff.pop(f['filename'],None)
        else:diff[f['filename']]=f['sha']
for p,o in diff.items():
    if subprocess.check_output(['git','-C',atlas,'rev-parse',cs[0]+':'+p]).decode().strip()!=o:raise ValueError(p)
tab('atlas_commits.tsv','commit parent file blob status',at)
print('atlas',len(diff),flush=True)
with gzip.open('LOCAL.tsv.gz','rt') as f:
    todo=[row for row in csv.DictReader(f,delimiter='\t') if not row['sha256']]
rs=[]
def batch(rows):
    q=' '.join('r%d:repository(owner:"Foundation-0", name:"%s") { object(expression:%s){oid ... on Blob {byteSize isBinary}}}'%(i,r['repo'],json.dumps(r['commit']+':'+r['path'])) for i,r in enumerate(rows))
    info=gql(q)
    need=[];seen={}
    for i,r in enumerate(rows):
        b=info['r%d'%i]['object']
        if b is None or (r['blob'] and b['oid']!=r['blob']):raise ValueError(r)
        if not b['isBinary'] and b['byteSize']<700000:
            need.append('r%d:repository(owner:"Foundation-0",name:"%s"){object(oid:"%s"){... on Blob {text}}}'%(i,r['repo'],b['oid']))
    if need:seen=gql(' '.join(need))
    for i,r in enumerate(rows):
        b=info['r%d'%i]['object']
        t=seen.get('r%d'%i,{'object':{'text':None}})['object']['text']
        state='metadata';s='';lines=''
        if t is not None and oid(t.encode())==b['oid']:
            state='verified-text';s=sha(t.encode())
            lines=','.join(str(j) for j,l in enumerate(t.split('\n'),1) if re.search('abc-lean|abcconjecture|shtuka|jugendtraum|kempf.ness|coarse.grain|refineddefect|finite.resolution|gln\\b|langlands|deobfus|busemann|octonion|lsernau|alp[oö]ge',l,re.I))
        rs.append([r['repo'],r['ref'],r['commit'],r['path'],b['oid'],b['byteSize'],b['isBinary'],state,s,lines])
for i in range(0,len(todo),20):
    batch(todo[i:i+20])
    tab('supplement.tsv','repo ref head path blob bytes binary check sha256 topicLines',rs)
print(collections.Counter(r[7] for r in rs))
for r in rs:
    if r[7]=='metadata':
        b=subprocess.check_output(['gh','api','-H','Accept: application/vnd.github.raw+json','repos/Foundation-0/'+r[0]+'/git/blobs/'+r[4]])
        if oid(b)!=r[4]:raise ValueError(r[4])
        r[7]='verified-binary' if r[6] else 'verified-text'
        r[8]=sha(b)
        if not r[6]:
            r[9]=','.join(str(j) for j,l in enumerate(b.decode().split('\n'),1) if re.search('abc-lean|abcconjecture|shtuka|jugendtraum|kempf.ness|coarse.grain|refineddefect|finite.resolution|gln\\b|langlands|deobfus|busemann|octonion|lsernau|alp[oö]ge',l,re.I))
        tab('supplement.tsv','repo ref head path blob bytes binary check sha256 topicLines',rs)
