import json,pathlib,re
from collections import Counter
D=pathlib.Path(__file__).parent;root=D.parent
r='Foundation-0/incentre-lattices';n=134
p=json.load(open(D/'Foundation-0__incentre-lattices__134.json'))
sha=p['headRefOid'];url=p['url'];branch=p['headRefName']
base=f'https://github.com/{r}/blob/{sha}/erdos_1084_668/'
dest=root/'MATH0_ERDOS_TRACKER_ISSUE.md'
s=dest.read_text()
content,definitions=s.split('\n[r1]: ',1);definitions='[r1]: '+definitions
refs=dict(re.findall(r'^\[(r\d+)\]: (\S+)',definitions,re.M))
def add(label,url):
 for k,v in refs.items():
  if v==url:return f'[{label}][{k}]'
 k=f'r{max(int(x[1:]) for x in refs)+1}';refs[k]=url
 return f'[{label}][{k}]'
pr=add('incentre-lattices #134',url)
br=add('branch',f'https://github.com/{r}/tree/{branch}')
proof=add('surface.md',base+'surface.md')
plane=add('plane.md',base+'plane.md')
ver=add('verify.py',base+'verify.py')
cert=add('CERT.json',base+'CERT.json')
contact3=add('contact3.md',base+'contact3.md')
lattice=add('lattice.md',base+'lattice.md')
extension=add('extension.md',base+'extension.md')
motion=add('motion.md',base+'motion.md')
amp=add('Alexeev, Mixon and Parshall','https://arxiv.org/pdf/2412.11914v2')
c3prior=add('Bezdek and Reid','https://arxiv.org/abs/1210.5756')
bkprior=add('Bezdek and Khan','https://arxiv.org/pdf/1601.00145')
strachan=add('Strachan','https://arxiv.org/abs/2609.31331')
# preserve direct bridge PR links in both table rows
rows=content.splitlines()
for i,l in enumerate(rows):
 if l.startswith('| [#1084]'):
  rows[i]=f'| [#1084][r20] | Contact numbers of unit-separated points | Partial / Unconditional Bound | $c_dn^{{1-1/d}}<\\tau_dn/2-f_d(n)\\le C_dn^{{1-1/d}}$ for $d=3,4,8,24$ with explicit constants | 78,941 checks jointly with #668, 78,873 cross-checks, 20 mutations | {pr} (OPEN), {br} | {proof}, {contact3}, {ver}, {cert} |'
 if l.startswith('| [#668]'):
  rows[i]=f'| [#668][r30] | Incongruent maximizers of planar unit distances | Partial / Unconditional Bound | Exact congruence counts through 21 using published graph list; 45 degree-three classes at 22; flexible near-maximizers | Shared #1084/#668 count | {pr} (OPEN), {br} | {plane}, {extension}, {motion}, {ver}, {cert} |'
content='\n'.join(rows)
new=f'''### [#1084][r20] · Contact numbers of unit-separated points

{pr} (OPEN), {br}. For $n\\ge1$ and $d\\in\\{{3,4,8,24\\}}$, put $D_d(n)=\\tau_dn/2-f_d(n)$ and $p=1-1/d$. The submitted written arguments give the unconditional two-sided surface-order bound $c_dn^p<D_d(n)\\le C_dn^p$ with the following constants.

| Dimension | Kissing number | $c_d$ | $C_d$ |
|---:|---:|---:|---:|
| 3 | 12 | 7/2 | 30 |
| 4 | 24 | 16/5 | 84 |
| 8 | 240 | 71667/10000 | 1440 |
| 24 | 196560 | 200841/10000 | 2948400 |

The three-dimensional bound improves the earlier unrestricted coefficient 926/1000 of {c3prior}. The spherical cap rotation argument proves the cap ratio in Bezdek's preprint; harmonic variance estimates give $\\liminf D_d(n)/n^p\\ge86016/10000$ at $d=8$ and $323570/10000$ at $d=24$. The lattice cuts bound the other side; root zonotope volumes are 16, 318 and 438191214480 for $A_3,D_4,E_8$, giving sharp *fixed-lattice* asymptotic coefficients $dV^{{1/d}}$ by Barber–Erde. The general surface-order estimate of {bkprior} and {strachan}'s FCC asymptotic coefficient $6\\sqrt[3]2$ are prior work. Harborth's exact planar formula is $\\lfloor3n-\\sqrt{{12n-3}}\\rfloor$ for $n\\ge2$. The unrestricted sharp constants and the existence of their limits remain open.

The joint study reports **78,941** exact checks, **78,873** independent comparisons, **20** rejected mutations, and byte-identical certificates across three isolated Python runs. The geometric arguments are submitted for review. {contact3}, {proof}, {lattice}, {ver}, {cert}.

The supporting kissing atlas is in [ground0 #48][r21] and [#49][r23] (15 and 22 dimensions respectively, sharp classical bounds 240 and 196,560 in dimensions 8 and 24), [#50][r25] (25 Lean theorems for dimensions 17–23, Schoenberg positivity as hypothesis) and [#51][r27] (33 Lean theorems, unconditional 336-vector lattice witness in dimension 10, degree-four and degree-six LP walls, geometric premises explicit). Their full exact files are in the source index.

### [#668][r30] · Incongruent maximizers of planar unit distances

{pr} (OPEN). Using the published extremal graph list of {amp}, the exact lifting procedure classifies congruence classes through 21 points. Let $C(n)$ count maximizers up to all isometries and $\\mathfrak c$ be the continuum cardinality. Then $C(n)=\\mathfrak c$ for $n=6,8,9,10,11,12,21$. The counts at $n=14,17,18,19,20$ are 3, 14, 35, 6 and 2 respectively. The remaining orders through 21 each give one class. In particular the already-known unique four-point maximizer disproves the literal universal clause $C(n)>1$ for $n>3$; the asymptotic clause remains open.

At 18 points the 16 extremal graphs give 35 congruence classes and only 34 distinct distance multisets; per-site squared-distance sums distinguish the remaining pair. Every candidate realization in the table with at least two vertices has infinitesimal motion dimension four for the flexible rows or three otherwise, and the extra motion integrates. The computation takes the published graph list and its edge upper bounds as inputs, and does not re-enumerate the extremal graphs.

Exactly 45 incongruent 22-point sets have 60 unit pairs and a degree-three site (33 have one such site and 12 have two). The subsequent 23- and 24-point construction prefixes have 13 classes with 64 and nine classes with 68 pairs respectively. These are subclass and prefix classifications. Larger unrestricted upper bounds are external.

For any $w(n)\\to\\infty$, there are arbitrarily large $k$ and orders $n_k$ with $k$-vertex-connected graphs admitting $k$-parameter open families of realisations, finite-to-one even by distance multisets, with at least $u(n)(1-\\min(w(n),2\\sqrt n)/n)$ unit pairs, where $u(n)$ is the unrestricted maximum. This establishes flexible near-maximizers. The classification and constructions share the #1084 verification counts. {plane}, {extension}, {motion}, {ver}, {cert}.

'''
content=re.sub(r'### \[#1084\]\[r20\].*?(?=### \[#142\])',lambda _:new,content,flags=re.S)
content=content.replace('- [#1084][r20] — contact-number surface-defect analysis, pending a dedicated public submission.',f'- [#1084][r20] — {pr} gives explicit surface-order bounds. The unrestricted sharp constants remain open.')
content=content.replace('- [#668][r30] — planar unit-distance maximizer uniqueness/congruence analysis, pending a dedicated public submission.',f'- [#668][r30] — {pr} gives finite congruence counts and flexible near-maximizers. The asymptotic number of exact maximizers remains open.')
used=set(re.findall(r'\[r\d+\]',content))
dest.write_text(content+'\n\n'+'\n'.join(f'[{k}]: {v}' for k,v in refs.items() if f'[{k}]' in used)+'\n')
# Files for both new numbered results and external sources explicitly credited in the submitted proofs.
src=root/'MATH0_ERDOS_TRACKER_SOURCE_INDEX.md'
s=src.read_text();prefix,defs=s.split('\n[r1]: ',1);defs='[r1]: '+defs
newsrc='\n\n## [#1084](https://www.erdosproblems.com/1084) and [#668](https://www.erdosproblems.com/668) — new joint submission\n\n'+f'[incentre-lattices #134]({url}), [branch](https://github.com/{r}/tree/{branch}), [commit](https://github.com/{r}/commit/{sha}). The full study reports 78,941 checks, 78,873 independent comparisons and 20 rejected mutations. '+', '.join(f'[{f["path"].split("/")[-1]}]({base+f["path"].split("/")[-1]})' for f in p['files'])+'.\n'
ext=[('Moissanite-Labs/siliquant',1,'experiments/lattice-vs-scalar-rounding-2026-11-15/README.md','Voronoi volume and lattice rounding input'),('Moissanite-Labs/siliquant',80,'studies/hamming-construction-a-lattices/README.md','Hamming Construction A input'),('Moissanite-Labs/siliquant',139,'studies/beehive-e8-bw16-posttrain-kn/README.md','Root and Barnes–Wall arithmetic input'),('Moissanite-Labs/hone',7,'studies/s3_covering_and_hone0_v2/README.md','Four-dimensional root-length and covering input'),('aska-physical/fibral-rigidity',11,'README.md','Prestress and second-order motion certificates')]
newsrc+='\n### Public inputs cited by the geometry and coding submissions\n\n'
for repo,num,path,desc in ext:
 v=json.load(open(D/(repo.replace('/','__')+'__'+str(num)+'.json')))
 newsrc+=f'- [{repo.split("/")[1]} #{num}]({v["url"]}) ({v["state"]}). {desc}. [Source](https://github.com/{repo}/blob/{v["headRefOid"]}/{path}).\n'
src.write_text(prefix+newsrc+'\n'+defs)
# Update revision index with six new live PR metadata records.
rev=root/'MATH0_ERDOS_TRACKER_REVISION_INDEX.md';s=rev.read_text();prefix,defs=s.split('\n[r1]: ',1);defs='[r1]: '+defs
refs=dict(re.findall(r'^\[(r\d+)\]: (\S+)',defs,re.M))
tasks=[(r,n)]+[(repo,num) for repo,num,_,_ in ext]
for repo,num in tasks:
 v=json.load(open(D/(repo.replace('/','__')+'__'+str(num)+'.json')))
 head=add(v['headRefOid'],f'https://github.com/{repo}/commit/{v["headRefOid"]}')
 if v['state']=='OPEN':
  b=add(v['headRefName'],f'https://github.com/{repo}/tree/{v["headRefName"]}')
 else:
  b=add('main',f'https://github.com/{repo}/tree/main')+f' (former head `{v["headRefName"]}`)'
  if v.get('mergeCommit'):
   m=v['mergeCommit']['oid'];b+=', merge '+add(m[:12],f'https://github.com/{repo}/commit/{m}')
 ci=Counter(x.get('conclusion') or x.get('state') or x.get('status') for x in v['statusCheckRollup'])
 c=', '.join(f'{k.lower().replace("_"," ")} {z}' for k,z in sorted(ci.items())) or 'no check runs in PR rollup'
 prefix+=f'\n| {add(repo.split("/")[1]+" #"+str(num),v["url"])} | {v["state"]} | {b} | {head} | {c} |'
used=set(re.findall(r'\[r\d+\]',prefix))
rev.write_text(prefix+'\n\n'+'\n'.join(f'[{k}]: {v}' for k,v in refs.items() if f'[{k}]' in used)+'\n')
c=json.load(open(D/'tracker_counts.json'));c['pr_list']+=list(map(list,tasks));c['prs']=len(c['pr_list']);c['repos']=sorted(set(c['repos'])|{repo for repo,num in tasks});(D/'tracker_counts.json').write_text(json.dumps(c,indent=2))
for f in (dest,src,rev):print(f.name,len(f.read_bytes()))
