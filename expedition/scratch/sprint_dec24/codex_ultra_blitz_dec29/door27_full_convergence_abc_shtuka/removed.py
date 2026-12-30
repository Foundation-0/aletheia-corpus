"""Pin deleted paths to the blob recorded in GitHub PR files. This is before deletion."""
from snapshot import rows, tab, api, gql
import gzip, csv, re, hashlib, subprocess
with gzip.open('lean_screen.tsv.gz','rt') as f:
    targets=[r for r in csv.DictReader(f,delimiter='\t') if r['via']=='removed']
out=[]
for repo,n,h in sorted({(r['repo'],r['PR'],r['head']) for r in targets}):
    key='repos/'+repo+'/pulls/'+n
    files={r['filename']:r for page in api('--paginate','--slurp',key+'/files?per_page=100') for r in page}
    paths=[r['path'] for r in targets if r['repo']==repo and r['PR']==n]
    for i in range(0,len(paths),20):
        names=paths[i:i+20]
        q='repository(owner:"%s",name:"%s"){'%tuple(repo.split('/'))+' '.join('r%d:object(oid:"%s"){... on Blob{text}}'%(j,files[p]['sha']) for j,p in enumerate(names))+'}'
        data=gql(q)['repository']
        for j,p in enumerate(names):
            oid=files[p]['sha']
            b=((data['r%d'%j] or {}).get('text') or '').encode()
            def check(b):
                return hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()==oid
            if not check(b):
                b=subprocess.check_output(['gh','api','-H','Accept: application/vnd.github.raw+json','repos/'+repo+'/git/blobs/'+oid])
            if files[p]['status']!='removed' or not check(b):raise ValueError(p)
            hits=[];ds=[]
            for t,line in enumerate(b.decode().splitlines(),1):
                m=re.search(r'abc[-_]lean|alp[oö]ge|lsernau|AbcConjecture|AbcInequality|HallPillai|Shtuka|Jugendtraum|2612\.0205|constantterm/gln|Kempf.Ness|octonion|BusemannPairing|WittVanishing|GradedDistance|adelicmodel|catzerocone|HeightedPlaceSystem|RefinedDefect|coarse.grain|lumpab|bilinear rank|G2.{0,9}torus|projected swap',line,re.I)
                if m:hits.append(str(t)+':'+m[0])
                m=re.match(r'^\s*(?:@\[.*?\]\s*)?(?:(?:noncomputable|private|protected|partial|unsafe|public)\s+)*(theorem|lemma|structure|class|def|abbrev|inductive|axiom)\s+([^ (\[:{]+)',line)
                if m:ds.append('%d:%s:%s'%(t,*m.groups()))
            out.append([repo,n,h,p,oid,hashlib.sha256(b).hexdigest(),' '.join(hits),' '.join(ds)])
    if api(key)['head']['sha']!=h:raise ValueError(h)
    print(repo,n,len(paths),flush=True)
tab('removed.tsv','repo PR head path priorBlob sha256 hits declarations',out)
print('matches',[(x[3],x[6][:50]) for x in out if x[6]][:20])
