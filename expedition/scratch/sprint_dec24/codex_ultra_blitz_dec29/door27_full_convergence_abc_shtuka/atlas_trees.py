"""Locate an ancestor of the observed Atlas base with the original pre-change tree."""
from snapshot import api, tab, rows, utc
repo='repos/facebookresearch/atlas-lean'
pr=api(repo+'/pulls/59231')
h=pr['head']['sha']
base=pr['base']['sha']
start='696b1189bef69016b9ea711fa068979f635f58c8'
def record(sha):
    c=api(repo+'/git/commits/'+sha)
    return [sha,c['tree']['sha'],c['committer']['date'],' '.join(p['sha'] for p in c['parents'])]
pre=record(start)
endpoint=repo+'/commits?sha='+base+'&until=2026-12-20T17%3A57%3A35Z&per_page=60'
matching=[(i,c['sha']) for i,c in enumerate(api(endpoint),1) if c['commit']['tree']['sha']==pre[1]]
if not matching:raise ValueError('no exact tree in history')
i,sha=matching[0]
w=record(sha)
if w[1]!=pre[1]:raise ValueError(w)
cs=list(dict.fromkeys(r['commit'] for r in rows('atlas_commits.tsv')))
out=[['base',*record(base)],['reachable-'+str(i),*w],['prior',*pre]]
last=start
for c in cs:
    x=record(c)
    if x[-1]!=last:raise ValueError('nonlinear')
    out.append(['authored',*x]);last=c
if last!=h:raise ValueError(h)
tab('atlas_trees.tsv','role commit tree committedUTC parents historyQuery checkedUTC',([*r,endpoint,utc()] for r in out))
print(matching,pre,w,base,h)
