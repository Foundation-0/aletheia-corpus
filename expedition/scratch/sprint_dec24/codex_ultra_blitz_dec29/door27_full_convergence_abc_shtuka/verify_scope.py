"""Offline consistency checks of the pinned inventory. No Git objects or network needed."""
from pathlib import Path
from collections import Counter
import csv
import gzip
import re

csv.field_size_limit(10000000)


def need(ok, what):
    if not ok:
        raise ValueError(what)


def rows(path):
    with (gzip.open if path.endswith('.gz') else open)(path,'rt',encoding='utf-8',newline='') as f:
        yield from csv.DictReader(f, delimiter='\t')


def key(r):
    return (r['repo'],r['PR'],r['head'])


def file_key(r):
    return (*key(r),r['path'])


def lean(k):
    return k[-1].lower().endswith('.lean')


owners={'Foundation-0':210, 'Moissanite-Labs':140, 'siliconcordat':6,
        'ahrazzle':106, '1337isnot1337':56,'constantterm':1,'lsernau':1}
heads = set()
all_lean = set()
observed = []
for pre, n, count, flags in [('',1378,33619,86),('later/',1338,33385,83)]:
    repos=list(rows(pre+'repositories.tsv'))
    need(Counter(r['repo'].split('/')[0] for r in repos)==owners,'owner coverage')
    prs=list(rows(pre+'open.tsv'))
    paths=list(rows(pre+'paths.tsv'))
    need(len(prs)==n and sum(bool(r['screen']) for r in prs)==flags,'PR list')
    need(len(paths)==len({file_key(r) for r in paths})==count,'path counts')
    need(Counter(map(key,paths))==Counter({key(r):int(r['paths']) for r in prs}),'PR paths')
    need(Counter(r['repo'] for r in prs)==Counter({r['repo']:int(r['open']) for r in repos}),
         'per-repo counts')
    state={key(r)[:2]:r['head'] for r in prs}
    need(len(state)==n,'duplicate PR number')
    observed.append(state)
    heads.update(map(key,prs))
    all_lean.update(k for k in map(file_key,paths) if lean(k))
a,b=observed
events=list(rows('between.tsv'))
changes={(r['repo'],r['PR']):(r['first'],r['second']) for r in events}
need(changes=={k:(a.get(k,''),b.get(k,'')) for k in a.keys()|b.keys() if a.get(k)!=b.get(k)},'delta')
need(len(events)==45 and sum(r['followupState']=='MERGED' and bool(r['mergeSHA']) for r in events)==42,'merges')
need({key(r) for r in rows('pr_scope.tsv')}==heads and len(heads)==1381,'scope union')
screen=list(rows('lean_screen.tsv.gz'))
pr_files={file_key(r) for r in screen if r['PR']!='tip'}
need({k for k in pr_files if lean(k)}==all_lean and len(all_lean)==2739,'Lean path coverage')
removed={file_key(r) for r in rows('removed.tsv') if len(r['priorBlob'])==40 and len(r['sha256'])==64}
need(removed=={file_key(r) for r in screen if r['via']=='removed'} and len(removed)==152,'deletions')
need(Counter((r['PR']=='tip',lean(file_key(r)),r['via']) for r in screen)==
     {(False,True,'local'):1554,(False,True,'remote'):1035,(False,True,'removed'):150,
      (False,False,'local'):572,(False,False,'remote'):402,(False,False,'removed'):2,
      (True,True,'remote'):61},'screen partitions')
need(all(len(r['blob'])==40 or file_key(r) in removed for r in screen),'missing blob')
local=list(rows('LOCAL.tsv.gz'))
missing={(r['repo'],r['ref'],r['commit'],r['path']) for r in local if not r['sha256']}
extra={(r['repo'],r['ref'],r['head'],r['path']) for r in rows('supplement.tsv')
       if len(r['sha256'])==64 and r['check'].startswith('verified-')}
need(len(local)==4926 and missing==extra and len(extra)==462,'supplement join')
for no,totals in [('452',[49,82,125,154,235]),('453',[10,16,23,31,51])]:
    fs={r['file']:r for r in rows('pack'+no+'_files.tsv')}
    decls=list(rows('pack'+no+'.tsv'))
    need(all((r['head'],r['blob'])==(fs[r['file']]['head'],fs[r['file']]['blob']) for r in decls),'pack join')
    counts=Counter(r['file'] for r in decls if r['kind'] in ('theorem','lemma'))
    need(sorted(counts.values())==totals,'pack '+no)
    if no=='453':
        need(len(fs)==13 and sum(p.endswith('.lean') and r['equalsDoor22']=='True'
                                for p,r in fs.items())==7,'D22')
guides=[r for r in rows('ABC_registry.tsv') if r['repository']=='1337isnot1337/alpoge-lean-deobfuscated'
        and r['author']=='ahrazzle' and r['state']=='MERGED']
need(len(guides)==36,'guide count')
paths=[r['path'] for r in rows('ABC_sources.tsv') if r['repository']=='1337isnot1337/alpoge-lean-deobfuscated'
       and r['head_sha'] in {g['head_sha'] for g in guides}]
need(len(paths)==36 and len(set(paths))==24 and all(p.startswith('Guides/') for p in paths),'guide paths')
for path,size in [('ABC_registry.tsv',103),('ABC_sources.tsv',2092),('worktrees.tsv',1616),
                  ('doors.tsv',475),('door_declarations.tsv',2821),('local_hits.tsv',10241)]:
    need(sum(1 for r in rows(path))==size,path)
atlas=list(rows('atlas_trees.tsv'))
need(len(atlas)==7 and atlas[1]['tree']==atlas[2]['tree'] and
     atlas[1]['commit']!=atlas[2]['commit'] and atlas[0]['commit'] in atlas[1]['historyQuery'],
     'Atlas historical trees')
for prior,current in zip(atlas[2:-1],atlas[3:],strict=True):
    need(prior['commit']==current['parents'],'four Atlas parent links')
events=list(rows('atlas_commits.tsv'))
ending={e['file']:e['blob'] for e in events}
archived={e['path']:e['blob_sha1'] for e in rows('ABC_sources.tsv')
          if e['number']=='59231' and e['head_sha']==atlas[-1]['commit']}
need(len(events)==15 and len(ending)==9 and ending==archived,'Atlas four-commit recovery')
for p in Path('.').glob('*.md'):
    for url in re.findall(r'\]\(([^)\n]+)\)',p.read_text()):
        if '://' not in url:
            need(Path(url.split('#')[0]).exists(),(p,url))
print('INDEX PASS | 520 repositories including controls, 1381 head records, 2739 Lean paths')
print('INDEX PASS | 4926 core paths, 36 guides, 645 + 131 explicit theorem/lemma sites')
