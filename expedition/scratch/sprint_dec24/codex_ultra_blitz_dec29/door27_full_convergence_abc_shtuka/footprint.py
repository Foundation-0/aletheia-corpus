"""Read available local Git objects at live PR heads with lazy network fetches disabled."""
from snapshot import *
import os,gzip,hashlib
os.environ.update(GIT_NO_LAZY_FETCH='1',GIT_OPTIONAL_LOCKS='0')
def git(d,*args,data=None):
    r=subprocess.run(['git','-C',d,*args],input=data,capture_output=True)
    return r.stdout if r.returncode==0 else b''
roots=collections.defaultdict(dict)
for w in rows('worktrees.tsv'):
    if w['githubOrigin']:
        d=w['directory']
        common=git(d,'rev-parse','--path-format=absolute','--git-common-dir')
        if common:roots[w['githubOrigin']][common]=d
files=collections.defaultdict(dict)
prs={}
for prefix in ('','later/'):
    for row in rows(prefix+'open.tsv'):
        k=row['repo'],row['PR'],row['head']
        prs[k]=row
    for row in rows(prefix+'paths.tsv'):
        k=row['repo'],row['PR'],row['head']
        files[k][row['path']]=row['status']
prior={(x['repo'],x['number'],x['head']):x for x in rows(BASE/'indexes/operator_screen.tsv')}
seen=collections.Counter()
hits=collections.Counter()
records=[]
cache={}
available={}
for repo,ds in sorted(roots.items()):
    heads={k[2] for k in prs if k[0]==repo}
    for d in ds.values():
        if not heads:break
        result=git(d,'cat-file','--batch-check=%(objectname) %(objecttype)',data=('\n'.join(sorted(heads))+'\n').encode())
        for line in result.decode().splitlines():
            oid,kind=line.split()
            if kind=='commit':available[repo,oid]=d;heads.remove(oid)
rx=re.compile(r'abc[-_]lean|alp[oö]ge|lsernau|AbcConjecture|AbcInequality|HallPillai|Shtuka|Jugendtraum|2612\.0205|constantterm/gln|Kempf.Ness|octonion|BusemannPairing|WittVanishing|GradedDistance|adelicmodel|ca[tT]zerocone|HeightedPlaceSystem|RefinedDefect|coarse.grain|lumpab|bilinear rank|G2.{0,9}torus|projected swap',re.I)
de=re.compile(r'^\s*(?:@\[.*?\]\s*)?(?:(?:noncomputable|private|protected|partial|unsafe|public)\s+)*(theorem|lemma|structure|class|def|abbrev|inductive|axiom)\s+([^ (\[:{]+)')
with gzip.GzipFile('pr_source.tsv.gz','wb',mtime=0) as out:
    out.write(b'repo\tpr\thead\tfile\tblob\tlines\tfirstTopicAt\ttopic\tdeclarations\n')
    for k,v in sorted(prs.items()):
        repo,n,h=k;d=available.get((repo,h))
        if not d:continue
        matches={p.decode('utf8','replace'):t.split()[2].decode() for ent in git(d,'ls-tree','-rz',h).split(b'\0') if ent for t,p in [ent.split(b'\t',1)] if p.decode('utf8','replace') in files[k] and b' blob ' in t}
        req={p:o for p,o in matches.items() if p.lower().endswith(('.md','.lean','.txt','.rst','.py','.rs','.tex','.toml','.jl','.c','.cpp','.sh','.sage','.hs','.yml','.yaml','.js','.ts'))}
        if not req:continue
        sizes=git(d,'cat-file','--batch-check=%(objectsize)',data=('\n'.join(req.values())+'\n').encode()).decode().splitlines()
        process=subprocess.Popen(['git','-C',d,'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        for (p,o),sz in zip(req.items(),sizes,strict=True):
            if not sz.isdigit() or int(sz)>8000000:continue
            if o not in cache:
                process.stdin.write((o+'\n').encode());process.stdin.flush()
                header=process.stdout.readline().split()
                if len(header)!=3:continue
                b=process.stdout.read(int(header[-1]));process.stdout.read(1)
                if hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()!=o:raise ValueError(p)
                lines=b.decode('utf8','replace').split('\n')
                decls=[];m=None
                for j,l in enumerate(lines,1):
                    if p.endswith('.lean') and (r:=de.match(l)):decls.append('%d:%s:%s'%(j,*r.groups()))
                    if not m and (r:=rx.search(l)):m=[str(j),r[0]]
                cache[o]=[str(len(lines)-int(not lines[-1])),*(m or ['','']),' '.join(decls)]
            details=cache[o];seen[k]+=1;hits[k]+=int(bool(details[1]))
            out.write(('\t'.join(x.replace('\t',' ') for x in [*k,p,o,*details])+'\n').encode())
        process.stdin.close();process.wait()
def action(k):
    v=prs[k]
    if k[:2] in [('Foundation-0/math0','452'),('Foundation-0/quotient-lp-bounds','31')]:return 'new direct response'
    if k[:2] in [('Foundation-0/continuum','103'),('Foundation-0/continuum','104')]:return 'refinement comparison'
    if k[:2]==('Foundation-0/continuum','102'):return 'physics scope control'
    if v['priorDoor7Target'] not in ('—',''):return 'D7 reference for same head' if v['delta']=='same-head' else 'recheck moved head'
    return 'candidate only' if v['screen'] or hits[k] else 'no operator identified'
tab('pr_scope.tsv','repo PR head paths localHead localTextPaths localHits d7TextPaths screen disposition',([*k,len(files[k]),(k[0],k[2]) in available,seen[k],hits[k],prior.get(k,{}).get('paths_with_text',''),prs[k]['screen'],action(k)] for k in sorted(prs)))
print(len(prs),len(available),len(cache),sum(seen.values()),sum(hits.values()),sum(bool(seen[k]) for k in prs))
