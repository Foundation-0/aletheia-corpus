from pathlib import Path
from hashlib import sha256
import subprocess,json
root=Path('.audit')
def git(*args):
    return subprocess.check_output(['git','-C','repo_ref',*args]).decode().strip()
def sha(b):return sha256(b).hexdigest()
def h(s):return sha(s.encode())
def read(path):return json.loads((root/path).read_bytes())
data={}
for p in ('101','102','104','106'):
    m=read(f'{p}-{p}.json')
    head=git('rev-parse','pr'+p)
    b=m['base']['sha']
    raw=read(p+'-commits.json')
    ids=[x['sha'] for x in raw]
    if not (m['head']['sha']==head==ids[-1] and len(ids)==m['commits']):raise ValueError(p)
    files={s:sha((root/p/s).read_bytes()) for s in (root/(p+'-paths')).read_text().splitlines()}
    if len(files)!=m['changed_files']: raise ValueError('files')
    info=dict(head=head,base=b,fork=git('merge-base',b,head),state=m['state'],draft=m['draft'],body=h(m['body']),files=files)
    commits=[]
    parts=(root/(p+'.patch')).read_bytes().split(b'\ncommit ')
    if len(parts)!=len(ids):raise ValueError('patches')
    for j,q in enumerate(raw):
        section=parts[j] if not j else b'commit '+parts[j]
        if not section.startswith(('commit '+q['sha']).encode()): raise ValueError('order')
        commits.append([q['sha'],q['commit']['committer']['date'],q['commit']['message'].splitlines()[0],sha(section)])
    info['commits']=commits
    for section,count in [('issue',m['comments']),('comments',m['review_comments']),('reviews',0)]:
        rows=read(f'{p}-{section}.json')
        if len(rows)!=count:raise ValueError('thread')
        info[section]=[[r['id'],r['user']['login'],r['created_at'],r['updated_at'],h(r['body'])] for r in rows]
    data[p]=info
Path('sources.json').write_text(json.dumps(data,ensure_ascii=False,indent=1)+'\n')
