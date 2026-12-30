#!/usr/bin/env python3
"""Render only the reviewed status, pinned sources and verbatim Lean quotations."""
import hashlib,html,json,re,os
from pathlib import Path
D=Path(__file__).resolve().parent
os.chdir(D)
E=Path('evidence')
def read(p): return Path(p).read_text(encoding='utf8')
def data(key): return json.loads(read(E/(key+'.json')))
def check(ok,why):
    if not ok: raise ValueError(why)
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
mit=read(E/'mit.html')
check(sha(E/'mit.html')==sha('../../raw/mit_gln_index.html')=='7cfa169ac92a43e403f2feed979a3bcbf15d118feadf5bd6b38e2dda66fef515','Recheck MIT status')
check(sha(E/'patch.diff')=='4138d1873468988411e2552de8611be188ee36fc1279856037753cd3b4934312','Recheck patch')
check(sha('Challenge.lean')==sha('../../raw/mit_gln_challenge.lean') and all(sha(p) in mit for p in ['Challenge.lean','../../raw/mit_gln_comparator.json']),'MIT input mismatch')
check(all(x['lean_kind']=='theorem' for x in json.loads(read('comparator_3858.json'))),'expected theorem constants')
tree={x['path']:x['sha'] for x in data('root-tree')['tree']}
for name,path in [('Challenge.lean','Challenge.lean'),('comparator.json','../../raw/mit_gln_comparator.json')]:
    raw=Path(path).read_bytes()
    check(hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()==tree[name],name)
blobs=read(E/'blobs.txt').splitlines()
for entry in blobs:
    digest,name=entry.split(' ',1)
    raw=(E/'src'/name).read_bytes()
    check(digest==hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest(),name)
check(len(blobs)==len(list((E/'src').rglob('*.lean'))),'extra blob')
line=mit.splitlines()[72]
def plain(s): return html.unescape(re.sub('<[^>]*>','',s))
head=[plain(x) for x in re.findall(r'<th>(.*?)</th>',line)][1:]
cells=[list(map(plain,x.split('<br>'))) for x in re.findall(r'<td>(.*?)</td>',line)][1:]
check(len(cells)==len(head)==8,'score size')
when=read(E/'mit.time').splitlines()[0]
score=[f'Fetched [MIT](https://math.mit.edu/~drew/gln/) at **{when}** ([HTTP headers](evidence/mit.headers)). Its page timestamp is **2026-12-29 06:34 UTC**. The page matches the local baseline byte for byte. **4 passes, 2 running, 2 without verdict, 0 rejected.** Times below are MIT’s December 2026 UTC times. The two running checks started 28 Dec 19:22 UTC according to the page. No completion time is listed.',
       '', '| Check | Version reported | Status as displayed | Exit and time |','|---|---|---|---|']
for n,ver,cell in zip(head,['4.34.1 challenge','4.36.0','4.37.0-rc2','4.37.0-rc2','4.36.0','4.36.0','4.37.0-rc2','4.37.0-rc2'],cells):
    score.append('| '+' | '.join([n,ver,cell[0],cell[1] if len(cell)>1 else '—'])+' |')
commits=data('commits')
head_id='9924a353b78b2920c20fdf585ae0e302d6206451'
check(len(commits)==2 and commits[0]['sha']==head_id and data('branches')[0]['commit']['sha']==head_id and len(data('branches'))==1,'Review source delta')
check([f['filename'] for f in data('head')['files']]==['README.md'],'Unexpected changes')
issues=data('issues')
comments=data('comments')
check(not data('pulls') and 0<len(issues)<100 and all('pull_request' not in i and i['created_at']>'2026-12-29T06:34:00Z' for i in issues),'review issues')
check(sum(i['comments'] for i in issues)==len(comments)<30,'incomplete comment count')
open_count=sum(i['state']=='open' for i in issues)
times=read(E/'github.time').splitlines()
base='https://github.com/constantterm/gln'
def escape(s): return html.escape(s.replace('|','∣').replace('\n',' ')).replace('`','′').replace('[','〔').replace(']','〕')
rows=['# Repository issue inventory','',f'Captured between {times[0]} and {times[1]}. Titles are GitHub metadata.','',
       '| Issue | Created UTC | Updated UTC | State | Comments | Title |','|---|---|---|---|---:|---|']
for item in sorted(issues,key=lambda x:x['number']):
    rows.append('| '+' | '.join([f"[{item['number']}]({item['html_url']})",item['created_at'],item['updated_at'],item['state'],str(item['comments']),escape(item['title'])])+' |')
Path('ISSUES.md').write_text('\n'.join(rows)+'\n',encoding='utf8')
github=f"""**Repository delta.** Read-only GitHub API observation from {times[0]} to {times[1]}, cutoff 2026-12-29T06:34:00Z. [One branch](evidence/branches.json), [two total commits](evidence/commits.json). The source commit [2e2c0bf]({base}/commit/{commits[1]['sha']}) predates the cutoff at 00:00:00Z. The only newer commit [9924a35]({base}/commit/{head_id}) at 06:49:26Z adds [three README lines](evidence/head.json). No Lean or configuration delta there.

All **{len(issues)} [issues](ISSUES.md)** were opened after the cutoff, {open_count} open at observation. [Issue 2]({base}/issues/2) requests process and provenance details. [Issue 4]({base}/issues/4) links MIT. The [raw issues](evidence/issues.json), [{len(comments)} comments](evidence/comments.json) and [zero PRs, all states](evidence/pulls.json) supplied no new explanation of the patch. Both [earlier](evidence/initial/patch.diff) and [later](evidence/patch.diff) copies match, SHA-256 `{sha(E/'patch.diff')}`. MIT's explanation is on the unchanged baseline page. This conclusion is limited to the observed repository history, public issue and PR endpoints, and MIT record."""
patch=[s for s in read(E/'patch.diff').splitlines() if s.startswith('-') and not s.startswith('---')]
check(len(patch)==5,'patch commands')
def fence(code,lang): return '```'+lang+'\n'+code+'\n```'
blocks={'score':'\n'.join(score),'github':github,'layers':read('layers.md').rstrip(),'graph':read('graph.md').rstrip(),'patch':fence('\n'.join(patch),'diff')}
template=read('report.in.md').replace('## 4 · Functoriality',read('variants.md')+'\n## 4 · Functoriality')
for k,s in blocks.items():
    check(template.count('@@'+k+'@@')==1,k)
    template=template.replace('@@'+k+'@@',s)
def quote(m):
    src,lo,hi=m.groups()
    p={'C':Path('Challenge.lean'),'stand':Path('Standalone.lean'),'off':Path('OffList.lean')}.get(src,E/'src'/src[4:])
    lines=read(p).split('\n')
    i,j=int(lo),int(hi)
    check(1<=i<=j<=len(lines),m.group())
    return f'[{p.name} L{i}–{j}]({p}#L{i})\n\n'+fence('\n'.join(lines[i-1:j]),'lean')
report=re.sub(r'@@(C|stand|off|src:[^:@]+):(\d+)-(\d+)@@',quote,template)
check('@@' not in report and report.rstrip().endswith('# VERDICT: DOOR2_HARVEST_AND_UNLOCK_MAP_COMPLETE'),'unresolved token')
for target in re.findall(r'\]\(([^)\n]+)\)',report):
    if target.startswith(('https:','http:','#')): continue
    check(Path(target.split('#')[0]).exists(),target)
path=Path('DOOR2_516_TARGETS_AND_CLOSED_DOORS_REPORT.md')
path.write_text(report,encoding='utf8')
print('Pinned sources',len(blobs),'Lean quotes',report.count('```lean'),'reviewed MIT time',when,'issues',len(issues),'report',sha(path))

