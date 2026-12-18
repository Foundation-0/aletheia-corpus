"""Recover every tree entry in the truncated GitHub search, pinned to the original revision."""
from urllib.request import urlopen, Request
from pathlib import Path
import hashlib
import json
import re
from datetime import datetime,timezone

repo='0thernes/open-math-agents'
rev=json.loads(Path('metadata.json').read_text())[repo]['sha']
records=[]
matches=[]
def visit(sha,prefix='',recursive=True):
    url='https://api.github.com/repos/'+repo+'/git/trees/'+sha+('?recursive=1' if recursive else '')
    with urlopen(Request(url,headers={'User-Agent':'curl/8.18.0'}),timeout=45) as response:
        buf=response.read()
        obj=json.loads(buf)
    if obj['sha']!=sha: raise ValueError('revision mismatch')
    if obj['truncated'] and recursive:
        return visit(sha,prefix,False)
    if obj['truncated']: raise ValueError('shallow tree truncated')
    entries=obj['tree']
    records.append(dict(path=prefix,url=url,sha256=hashlib.sha256(buf).hexdigest(),
                        count=len(entries),truncated=False))
    for v in entries:
        name=prefix+v['path']
        if re.search(r'(?<!\d)1073(?!\d)|256519',name,re.I):
            matches.append((name,v['sha']))
        if v['type']=='tree' and not recursive:
            visit(v['sha'],name+'/')

visit(rev,recursive=False)
results=dict(repo=repo,rev=rev,retrieved=datetime.now(timezone.utc).isoformat(timespec='seconds'),
             entries=sum(v['count'] for v in records),matches=matches,requests=records)
Path('subtrees.json').write_text(json.dumps(results,indent=2)+'\n')
print(results['entries'],len(records),len(matches))
for name,sha in matches[:25]: print(name,sha)

