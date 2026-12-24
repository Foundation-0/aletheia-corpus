import json,os,collections,hashlib,re
from pathlib import Path
from urllib.parse import quote
C=Path(os.environ['C'])
D=Path.cwd()
def read(file):return json.loads(Path(file).read_text())
def safe(s):return str(s).replace('|','&#124;').replace('<','&lt;').replace('>','&gt;').replace('[','&#91;').replace(']','&#93;').replace('\n',' ').replace(chr(96),"'")
def need(x):
 if not x:raise ValueError('inconsistent snapshot')
repos=list(map(json.loads,open('repos.jsonl')))
ops={int(a.split(' ',1)[0]):a.strip().split(' ',1)[1] for a in open('operators.txt')}
base='https://github.com/jacksonjp0311-gif/'
stats=collections.Counter()
extra={7:'',20:'code/verify.py:7',27:'PAPER.md:1',36:'',42:'app.py:106',55:'src/utils/CircularBuffer.ts:20',66:'cortex/ranker/model.py:276',67:'cortex_lab/cortex_graft_o2.py:385 cortex_lab/cortex_organ_affine.py:308 cortex_lab/xray_v6.py:118',78:'',81:'src/majorization_audit/graph_exact.py:53',84:'code/verify.py:10',94:'code/verify_audit.py:21',96:'CORTEX_ROOT/cortex/ranker/model.py:276',107:'research/reliable-v2-3/cone23.py:31',118:'code/verify_audit.py:19',121:'scripts/phase1_counterexample.py:24',138:'packetlm/archive/engine.py:728',139:'src/pallium/__init__.py:87',142:'src/low_bit.rs:1167',155:'src/lib.rs:278',170:'scripts/build_star_lattice.py:70',178:'examples/gamma_tau_etp_toy.py:5',182:'src/dynamics.py:10 src/chunk_stability.py:17',183:'benchmarks/reference_sources/piezo_4d_floquet_benchmark.py:34',190:'code/verify.py:10',192:'weightbridge/patches/huggingface.py:45',193:'weightcrack/patches/huggingface.py:44'}
xrefs={x['target']['oid']:x['target'] for x in read('api/xerj.crosscheck.json')}
parts=[];rows=[];prs=[];fails=[];licenses=[]
for i,obj in enumerate(repos,1):
 n=obj['name'];repo=base+n;d=C/n
 b,pr,cm=[read('api/'+n+'.'+k+'.json') for k in ('branches','pulls','commits')]
 head=(d/'.snapshot').read_text().strip()
 need(len(b)==len({a['name'] for a in b}) and (bool(head)==bool(b)))
 stats.update(public=1,forks=int(obj['fork']),branches=len(b),other=sum(k['name']!='main' for k in b),pulls=len(pr),recent=len(cm),empty=int(not b))
 if not head:
  parts.append('### '+str(i)+' · '+n+'\n\nEmpty. No heads, commits or open PRs.\n')
  rows.append(f'| {i} | [{n}]({repo}) | {ops[i]} | — |')
  continue
 sv=read('survey/'+n+'.json');cnt=sv['counts'];p=sv['picks']
 for key in ('body','test','doc','data','tree','lines','scored'):stats[key]+=cnt.get(key,0)
 if cnt.get('test') or cnt.get('body'):stats['source_trees']+=1
 if not (d/'.git').exists():stats['api_sample']+=1
 fl=[l.split('\t')[-1] for l in (d/'.tree').read_text().splitlines()]
 license_files=[f for f in fl if '/' not in f and re.match(r'(?i)^(license|copying|notice)(\.|$)',f)]
 licenses.append({'repo':n,'root_indicators':license_files})
 refs=[];detail=[]
 for key in ('body','test','check','param','doc','data'):
  for a,fn,num,fnc,*rest in p.get(key,[])[:4]:
   path=d/fn
   if not path.is_file():continue
   ent=fn+':'+str(num)
   if key=='data' and num==1 and path.stat().st_size==0:continue
   if ent not in refs:
    refs.append(ent)
    detail.append((key,ent,fnc))
   if len([v for v in detail if v[0]==key])>=(2 if key in ('body','test') else 1):break
 def link(v):
  fn,num=v.rsplit(':',1)
  need((d/fn).is_file())
  return '[<code>'+safe(v)+'</code>]('+repo+'/blob/'+head+'/'+quote(fn)+'#L'+num+')'
 focus=extra.get(i,'').split()
 if i==99:focus=[]
 for v in focus:
  if not (d/v.rsplit(':',1)[0]).is_file():print("Bad extra",n,v)
 primary=' · '.join(link(v) for v in (focus or refs[:1]))
 rows.append(f'| {i} | [{n}]({repo}/tree/{head})'+(' ↳' if obj['fork'] else '')+f' | {ops[i]} | {primary or "document only"} |')
 frag=[f'### {i} · {n}',f'[{obj["default_branch"]} snapshot]({repo}/tree/{head}) <code>{head}</code> · {obj["language"] or "untyped"} · '+('fork' if obj['fork'] else 'non-fork')+f' · {len(fl)} tracked entries · scan categories {cnt.get("body",0)} source / {cnt.get("test",0)} test or demo / {cnt.get("doc",0)} documents · root license indicators {", ".join(license_files) or "none observed"}.']
 if n=='agent-colony':frag.append('The REST snapshot predates the clone. Only main moved between the two enumerations. Source links use the later SHA.')
 if i==55:frag.append('HTTPS clone unavailable. The public Git tree and three utility files were read via GitHub REST, with no invocation of this package.')
 if detail:frag.append(' · '.join(k+' '+link(v)+(' ('+safe(f)+')' if f else '') for k,v,f in detail))
 frag.append(f'**{len(b)} heads including {sum(x["name"]!="main" for x in b)} outside main**')
 lines=[]
 for a in b:
  sha=a['sha'];label=a['name'];desc=''
  if label!='main':
   if n=='xerj':
    t=xrefs[sha];desc=t['messageHeadline']
   else:
    t=read('tips/'+sha+'.json');need(t['sha']==sha);desc=t['subject']
    if t['paths']:desc+=' · '+t['paths'][0]
  lines.append('- <code>'+safe(label)+'</code> ['+sha[:12]+']('+repo+'/commit/'+sha+') '+safe(desc[:144]))
 frag.append('\n'.join(lines))
 frag.append('**Open PRs '+str(len(pr))+'**')
 for z in pr:
  num=z['number'];files=read('tips/'+n+'.pr'+str(num)+'.json')
  prline=f'[{n} #{num}]({repo}/pull/{num}) '+safe(z['title'])+' · '+safe(z['head'])+' → '+safe(z['base'])+' · ['+z['sha'][:12]+']('+repo+'/commit/'+z['sha']+') · '+str(len(files))+' changed files'
  prs.append('- '+prline);frag.append(prline)
 frag.append('**Recent default-branch commits**')
 frag.append('\n'.join('- '+a['date']+' ['+a['sha'][:12]+']('+repo+'/commit/'+a['sha']+') '+safe(a['subject'][:130]) for a in cm))
 parts.append('\n\n'.join(frag))
need(len(ops)==len(repos)==read('profile.json')['public_repos']==195)
need(len(prs)==7 and stats['other']==1135)
for n in ('xerj','agent-colony'):
 git={x.split('\t')[1].removeprefix('refs/heads/'):x.split('\t')[0] for x in Path('api/'+n+'.heads').read_text().splitlines()}
 api={x['name']:x['sha'] for x in read('api/'+n+'.branches.json')}
 need(git.keys()==api.keys() and all(git[k]==v for k,v in api.items() if k!='main'))
 if n=='xerj':need({x['name']:x['target']['oid'] for x in read('api/xerj.crosscheck.json')}==api)
stats.update(gists=len(read('api/gists.json')),stars=len(read('api/starred.json')),orgs=len(read('api/orgs.json')))
Path('counts.json').write_text(json.dumps(stats,indent=2)+'\n')
Path('root_license_indicators.json').write_text(json.dumps(licenses,indent=1)+'\n')
text=f"""# Public author graph · jacksonjp0311-gif

Collected 2026-12-16 UTC. [Profile](https://github.com/jacksonjp0311-gif) · {stats['public']} public repositories, {stats['forks']} forks, one empty repository, {stats['branches']} heads including {stats['other']} literally outside main, {stats['pulls']} open PRs, {stats['recent']} recent commit records. This is an interval snapshot. Repositories can move during collection. A fork does not establish original authorship.

The profile bio describes recursive systems and scientific modules. Blog field empty. The REST listings give {stats['orgs']} public orgs, {stats['gists']} public gists and {stats['stars']} stars. [Gist metadata](api/gists.json) covers 306 files. The [star list](api/starred.json) includes Cortex, Perci, AutoProof and tau-scaling alongside external projects. Neither stars nor third-party owners count as owned repos. Four targeted public gist reads add these distinctions.

- [Operator structured transformation](https://gist.github.com/jacksonjp0311-gif/46373d635b965ddc0b5240a143ed8139) line 294 adds a learned residual to a typed map.
- [Grassmann hypothesis](https://gist.github.com/jacksonjp0311-gif/d26c127e34e8e6e933eb2f95b1d16801) lines 94–118 contrast scaled dot products with spans of two vectors. Collinear pairs require a rank guard.
- [Boundary excess](https://gist.github.com/jacksonjp0311-gif/ba9e73dc824c41588c7fa0c2e5241640) lines 102–138 use a polygon angle defect.
- [Continuity prompt](https://gist.github.com/jacksonjp0311-gif/40e4370b0648aba89dd995fc16620e45) lines 36 and 113 specify a projection and an authority flag. These texts supply no extra benchmark replications.

## Scope and audit trail

The paginated REST user endpoint was filtered to public records. For every repository the catalog uses all REST branches, paginated open pulls and up to five most recent default commits. Non-main includes the four non-main defaults. The 784 xerj heads match both GraphQL and git, and the 100 agent-colony names match git. Full REST SHAs and PR file lists live under [api](api/) and [tips](tips/). For heads outside main the notes use the tip subject and, where available, the first changed path. A subject is a locator, not proof. Distinct head tips were checked, with targeted inspection of branch deltas and PR heads. No exhaustive line-by-line branch diff is implied.

There were 194 successful shallow HTTPS clone operations including the empty repo and one REST fallback. Source collection used depth one and filtered blobs under 360 KiB, with a 1 MiB initial filter and additional objects for the primary repo. Binary weights were never executed. The static screen visited {stats['lines']:,} lines across {stats['source_trees']} trees with source or test-like files and the document trees. The source, test/demo and document counts are filename heuristics. Documentation and test locators may include generators, example harnesses or UI code. The table gives a representative operation per repository. Only the report and probe adjudicate mathematical claims. Source selection excluded readmes, large missing blobs, common dependency trees, bundled/minified files and unsupported file types. Review of sensitive domains was limited to non-operational structure. There was no third-party suite execution. Root license filenames are indicators only. Keep third-party code quarantined.

## Open pull requests

"""+'\n'.join(prs)+"""

Details of the changed mechanisms and the five separately inspected non-PR heads appear in the [report](PORTAL_JACKSONJP0311_REPORT.md).

## Source and operator register

↳ denotes a fork. Each entry is N0 unless the report explicitly upgrades it. Line links use the source snapshot. Document-only entries can lack a code locator.

| No. | Repository | Operation or boundary | Primary locator |
|---|---|---|---|
"""+'\n'.join(rows)+'\n\n## Branches, pull requests, activity and further evidence\n\n'+'\n\n'.join(parts)+'\n'
Path('AUTHOR_GRAPH_JACKSONJP0311.md').write_text(text)
