import copy
import hashlib
import json
from pathlib import Path
from census import BASE, USERS, save, utc


def read(path):
    return json.loads(Path(path).read_text())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_manifest(repo, label, predicate):
    root=Path('source')/repo/label
    return [record | {'snapshot':str(root/record['path'])}
            for record in read(root/'manifest.json') if predicate(record['path'])]


def semantic_read_ledger():
    read_full=[]
    read_full.extend(read_manifest('solved-conjectures','main',
                                   lambda path: path.startswith('results/extraspecial-davenport/')))
    read_full.extend(read_manifest('solved-conjectures','research',lambda path: True))
    names={'WINDINGS.md','PERIOD.md','NORM.md','CAPACITIES.md','check.py'}
    for pr in (2574,2575,2576,2577):
        read_full.extend(read_manifest('solved-conjectures',f'pr_{pr}',lambda path:Path(path).name in names))
    read_full.extend(read_manifest('alpoge-lean-deobfuscated','main_review_sources', lambda path: True))
    read_full.extend(read_manifest('alpoge-lean-deobfuscated','pr_1073',
                                   lambda path:Path(path).name=='SpanningMinorsAndSizeMonotonicity.lean'))
    for name in ('main.tex','independent31.py'):
        path=Path('source/rank31')/name
        read_full.append({'snapshot':str(path),'path':name,'sha256':digest(path),'source':'Zenodo 25222814'})
    return read_full


start=Path('census_start.txt').read_text().strip()
baseline_path=Path('../../cartography/collaborator_portals_state.json')
if digest(baseline_path)!=Path('baseline.sha256').read_text().split()[0]:
    raise RuntimeError('Baseline changed during capture')
state=copy.deepcopy(BASE)
state['snapshot_utc']=start
commit_deltas={}
for p in sorted(Path('activity').glob('*/*.json')):
    if p.stem.endswith('_commit_files'):
        continue
    full=f'{p.parent.name}/{p.stem}'
    d=read(p)
    commit_deltas[full]={'unique_new':len(d['unique_new']),'refs':d['refs'],
                         'evidence':f'scratch/collab_pulse_iter4/{p}'}
replies=read('maintainer_delta.json')
reads=semantic_read_ledger()
save('k11_full_reads.json',reads)
links={
 'report':'scratch/collab_pulse_iter4/COLLAB_PULSE_ITER4_REPORT.md',
 'maintainer_replies':'scratch/collab_pulse_iter4/maintainer_delta.json',
 'operator_queries':'scratch/collab_pulse_iter4/operators.tsv',
 'interposition':'scratch/collab_pulse_iter4/interposition/summary.json',
 'k11_full_reads':'scratch/collab_pulse_iter4/k11_full_reads.json',
 'stage1_transcript':'scratch/collab_pulse_iter4/exact_checks/isolated.out',
}
pulse={
    'utc':start,'prior_snapshot':BASE['snapshot_utc'],
    'baseline_sha256':digest(baseline_path),
    'scope':list(USERS),
    'method':'Paginated, explicitly public owner repository census with per-repository observation times, full branch and open PR listings, exact pinned SHA reachability and date-based API reconciliation, and review/discussion/inline reads of known-author PRs.',
    'commits':commit_deltas,
    'new_open_prs':{},
    'no_longer_open_prs':{},
    'changed_open_pr_heads':{},
    'reviews':[row['url'] for row in replies],
    'k11':{'status':'PARTIAL','semantic_full_reads':len(reads),'maintainer_bodies_read':len(replies),
           'scope_note':'Full semantic coverage of the selected sources in the evidence manifest. Alpoge long-tail touched-file and historical revision coverage is mechanical only.'},
    'stage1_check_3x_i':'PASS',
    'evidence':links,
    'constraints':{'priv':0,'lake_builds':0,'gpu_runs':0,'spend_usd':0,'third_party_prs':0,'bare_asserts':0},
}
known_authors={'ahrazzle','orda-aska','43therean'}
for owner in USERS:
    collab=state['collaborators'][owner]
    prior={row['name']:row for row in collab['repos']}
    captured=read(f'repos_{owner}.json')
    next_rows=[]
    for row in captured:
        if row['private'] is not False:
            raise ValueError('Nonpublic repo')
        name=row['name']
        full=row['full_name']
        live=read(f'census/{full}.json')
        branches=live['branches']
        prs=live['pulls']
        old=prior.get(name,{})
        old_prs={r[0]:r for r in old.get('open_pr_details',[])}
        live_prs={r['number']:r for r in prs}
        new=sorted(live_prs.keys()-old_prs.keys())
        removed=sorted(old_prs.keys()-live_prs.keys())
        changed=sorted(n for n in old_prs.keys()&live_prs.keys() if old_prs[n][2]!=live_prs[n]['head_sha'])
        for key,numbers in [('new_open_prs',new),('no_longer_open_prs',removed),('changed_open_pr_heads',changed)]:
            if numbers:
                pulse[key][full]=numbers
        default=row['default_branch']
        next_rows.append(old | {
            'name':name,'is_fork':row['fork'],'is_archived':row['archived'],'pushed_at':row['pushed_at'],
            'stars':row['stargazers_count'],'license':(row.get('license') or {}).get('spdx_id'),'default_branch':default,
            'head_sha':branches.get(default),'branch_count':len(branches),
            'non_default_branches':{name:sha for name,sha in branches.items() if name!=default},
            'open_prs':len(prs),
            'open_issues':max(0,row['open_issues_count']-len(prs)),
            'branches_observed':live['branches_observed'],'prs_observed':live['prs_observed'],
            'open_pr_details':[[p['number'],p['author'],p['head_sha'],p['created_at'],p['updated_at']] for p in prs],
        })
    collab['repos']=sorted(next_rows,key=lambda o:o['name'].casefold())
    collab['public_repo_count']=len(next_rows)
    collab['non_fork_count']=sum(not r['is_fork'] for r in next_rows)
    for full,portal in collab['primary_portals'].items():
        if full in commit_deltas:
            portal['main_sha']=commit_deltas[full]['refs']['main']['after']
            portal['pulse4']={'utc':start,'refs':{ref:v['after'] for ref,v in commit_deltas[full]['refs'].items()},
                              'unique_new_commits':commit_deltas[full]['unique_new'],'report':links['report']}
    tracker=collab.setdefault('our_pr_tracker',{})
    tracker['open_prs_awaiting_review']=[
        {'repo':f'{owner}/{row["name"]}','pr':pr[0],'author':pr[1],'status':'open','new_maintainer_reply':any(
            r['repo']==f'{owner}/{row["name"]}' and r['pr']==pr[0] for r in replies)}
        for row in collab['repos'] for pr in row['open_pr_details'] if pr[1] in known_authors
    ]
    tracker['pulse4_new_maintainer_replies']=sum(row['repo'].startswith(owner+'/') for row in replies)
    tracker['pulse4_captured_thread_count']=len(list(Path('threads',owner).glob('*/*.json')))
    tracker['pulse4_statuses']={}
    for full, ids in pulse['no_longer_open_prs'].items():
        if not full.startswith(owner+'/'):
            continue
        for pr in ids:
            evidence=Path(f'threads/{full}/{pr}.json')
            if evidence.exists():
                result=read(evidence)['pull']
                tracker['pulse4_statuses'][f'{full}#{pr}']={'state':'merged' if result['merged_at'] else result['state'],
                                                            'merged_at':result['merged_at']}
    if owner=='mgpai22':
        tracker['pulse4_statuses'][f'{owner}/math#1']={'state':'merged','merged_at':read('threads/mgpai22/math/1.json')['pull']['merged_at']}
        tracker['pulse4_statuses'][f'{owner}/math#2']={'state':'open','new_maintainer_reply':False}
    tracker['unaddressed_maintainer_requests']=sum(r['state']=='CHANGES_REQUESTED' and r['repo'].startswith(owner+'/')
                                                for r in replies)
pulse['capture_complete_utc']=utc()
state['pulse4']=pulse
if state['collaborators']['dcherrera']!=BASE['collaborators']['dcherrera']:
    raise RuntimeError('Out-of-scope record changed')
save('UPDATED_STATE_PROPOSAL.json',state)
print('K-11 full reads',len(reads))
print('Newly open PRs',pulse['new_open_prs'])
print('Changed open PR heads',pulse['changed_open_pr_heads'])
print('No longer open PRs',pulse['no_longer_open_prs'])
