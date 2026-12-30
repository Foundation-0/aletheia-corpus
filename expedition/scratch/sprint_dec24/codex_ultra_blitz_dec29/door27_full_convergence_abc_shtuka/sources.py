"""Index source lines, verify blobs and identify the scope of the live snapshot."""
import collections,hashlib,subprocess,re,gzip
from pathlib import Path
from snapshot import BASE as B, rows, tab
S=B.parent
P=S.parent
E=P.parents[2]
M=E.parent/'math0'
L=P.parent/'portals_dec29_dissection_jihaoliu/raw'
J=S/'scholze_jugendtraum'
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()
def git(*args):return subprocess.check_output(['git','-C',M,*args])
def decl(b):
    for i,line in enumerate(b.decode().split('\n'),1):
        m=re.match(r'^\s*(?:@\[.*?\]\s*)?(?:(?:noncomputable|private|protected|partial|unsafe)\s+)*(theorem|lemma|structure|class|def|abbrev|inductive|axiom)\s+([^ (\[:{]+)',line)
        if m:yield (i,*m.groups())
prs={(r['repo'],r['PR']):r for r in rows('open.tsv')}
h=prs['Foundation-0/math0','452']['head']
index=[];src=[]
for line in git('ls-tree','-r',h,'--','studies/shtuka-g2-tariff-abc/').decode().splitlines():
    hdr,name=line.split('\t');oid=hdr.split()[-1];b=git('cat-file','blob',oid)
    src.append((h,name,oid,len(b),sha(b)))
    if '/ShtukaG2/' in name:
        e=list(decl(b))
        print(name,sum(x[1] in ('lemma','theorem') for x in e),[z for z in b.decode().splitlines() if z.startswith('import ')])
        index.extend((h,name,oid,*x) for x in e)
tab('pack452.tsv','head file blob line kind name',index)
tab('pack452_files.tsv','head file blob bytes sha256',src)
v=dict(l.split('\t') for l in (B/'indexes/gln_paths.tsv').read_text().splitlines())
items=[P/'raw/mit_gln_challenge.lean',P/'raw/mit_gln_index.txt',S/'mit_gln_live_status.md',J/'Jugendtraum.pdf',J/'Jugendtraum_fulltext.txt',L/'2612.0205.pdf',L/'2612.0205_fulltext.txt',L/'jihaoliu_abs_2612.0205.txt',S/'PI_UPLOADED_SHTUKA_EXPOSITION_TRANSCRIPT.md',S/'MATH0_645THM_PR_SHIPPED_RECEIPT.md',S/'OPUS56_ABSOLUTE_SHTUKA_LEGS_AUDIT.md']
for path in ('fetched_gln','raw_shtuka_src'):
    items.extend(sorted((S/path).glob('*.lean')))
gauss=P/'astra_round2_oracle/sources/GaussianModel/Foundations'
for f in ('CostComplexityMeasures/Ladders/Defs.lean','../../ForMathlib/CatZeroCone/Basic.lean','PlanarCrossing/Defs.lean','PlanarCrossing/Main.lean','CostComplexityMeasures/Defs.lean','CostComplexityMeasures/SupportingFunctionalsPrice/Main.lean','Flag/Defs.lean','LinearAlgebra/Lattice.lean','Cube/Main.lean','Cube/Volumes/LatticeSquare.lean'):
    items.append((gauss/f).resolve())
for f in ('PI_IDEAS_LEDGER.md','UNLOCK_FRONTIER.md','frontier_portals.md'):items.append(E/'cartography'/f)
doors=sorted(S.glob('door[0-9]*'))+[P.parent/'continuum_pr101_equilibrium/pr102_wave7_audit']
dd=[];dc=[]
for d in doors:
    if d.name.startswith('door26'):continue
    door=re.search(r'door(\d+[a-z]?)',d.name)
    no=door[1] if door else '20'
    for f in sorted(d.rglob('*') if no not in ('2','7') else d.iterdir()):
        if f.is_symlink() or not f.is_file() or set(f.parts)&{'.lake','.git','__pycache__'}:continue
        if f.suffix not in ('.md','.lean','.txt','.sh','.py','.tsv','.json','.jsonl','.csv','.toml','.inc') and f.name not in ('SHA256SUMS','lean-toolchain'):continue
        b=f.read_bytes()
        rel=str(f.relative_to(E))
        dd.append((no,rel,b.count(b'\n')+int(not b.endswith(b'\n')),sha(b)))
        if f.suffix=='.lean' and f.name!='Challenge.lean':
            dc.extend((no,rel,*z) for z in decl(b))
tab('doors.tsv','door file lines sha256',dd)
tab('door_declarations.tsv','door file line kind name',dc)
ix=[]
for f in items:
    if not f.is_file():print('absent',f);continue
    b=f.read_bytes();o=blob(b)
    ix.append((str(f.relative_to(E)),sha(b),o,v.get(o,'')))
tab('primary.tsv','expeditionPath sha256 gitBlob matchingPathAt9924a35',ix)
print('primary',len(ix),'pinned',sum(bool(x[3]) for x in ix),'doors',len(dd),len(dc))
print('counts',collections.Counter(x[0] for x in dc if x[3] in ('theorem','lemma')))
allfiles=collections.defaultdict(set)
for row in rows('paths.tsv'):
    k=row['repo'],row['PR']
    if prs[k]['head']!=row['head']:raise ValueError(row)
    allfiles[k].add(row['path'])
for k,p in prs.items():
    if len(allfiles[k])!=int(p['paths']):raise ValueError(k)
prior={(x['repo'],x['number'],x['head']):x for x in rows(B/'indexes/operator_screen.tsv')}
print('screen heads',sum((k[0],k[1],x['head']) in prior for k,x in prs.items()))
print(collections.Counter(x['status'] for x in rows('changes.tsv')))
print('utc',min(x['checkedUTC'] for x in rows('repositories.tsv')),max(x['checkedUTC'] for x in rows('repositories.tsv')))
print('origins',collections.Counter(x['repo'].split('/')[0] for x in rows('repositories.tsv')))
print('openpaths',sum(map(len,allfiles.values())))
keep={'Foundation-0/'+n for n in ['math0','definition','continuum','cave-expedition','quotient-lp-bounds','bayt-al-hikma','aletheia','ground0','physics0','gravity']}|{'1337isnot1337/alpoge-lean-deobfuscated','lsernau/abc-lean','constantterm/gln'}
for x in ('all_prs','branches','evidence','operator_screen','pr_declarations','declarations','sources','additional_declarations','mapping'):
    with gzip.GzipFile('d7_'+x+'.tsv.gz','wb',mtime=0,compresslevel=5) as f,open(B/('indexes/'+x+'.tsv'),'rb') as s:
        f.write(next(s))
        for line in s:
            if x=='additional_declarations' or line.split(b'\t')[0].decode() in keep:f.write(line)
