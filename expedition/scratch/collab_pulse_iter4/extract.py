import collections
import hashlib
import json
from pathlib import Path
import subprocess
from collect_activity import CACHE, git
from census import save

EXTENSIONS = {'.lean','.py','.tex','.md'}
def cache_path(repo): return str(CACHE / f'{repo}.git')
def extract(repo, label, head, paths):
    target=Path('source')/repo/label
    tree=git(repo,'ls-tree','-r',head)
    chosen={}
    for line in tree.splitlines():
        field, path=line.split('\t',1)
        _,kind,sha=field.split(' ')
        if kind=='blob' and path in paths:
            chosen[path]=sha
    shas=list(dict.fromkeys(chosen.values()))
    if not shas:
        return []
    meta=subprocess.check_output(['git','--git-dir',cache_path(repo),'cat-file','--batch-check'],
                                 input=('\n'.join(shas)+'\n').encode())
    missing=[line.split()[0] for line in meta.splitlines() if line.endswith(b' missing')]
    if missing:
        subprocess.run(['git','--git-dir',cache_path(repo),'-c','fetch.negotiationAlgorithm=noop',
                         'fetch','--no-tags','--no-write-fetch-head','--recurse-submodules=no',
                         '--filter=blob:none','origin','--stdin'],input=b'\n'.join(missing)+b'\n',check=True)
    proc=subprocess.Popen(['git','--git-dir',cache_path(repo),'cat-file','--batch'],
                          stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    by_sha=collections.defaultdict(list)
    for path,sha in chosen.items(): by_sha[sha].append(path)
    evidence=[]
    for sha, names in by_sha.items():
        proc.stdin.write((sha+'\n').encode())
        proc.stdin.flush()
        fields=proc.stdout.readline().split()
        if len(fields)!=3 or fields[1]!=b'blob':
            raise RuntimeError(fields)
        data=proc.stdout.read(int(fields[2]))
        if proc.stdout.read(1)!=b'\n':
            raise RuntimeError(sha)
        for name in names:
            dest=target/name
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(data)
            evidence.append({'path':name,'blob':sha,'head':head,'sha256':hashlib.sha256(data).hexdigest(),
                             'bytes':len(data),'lines':len(data.splitlines())})
    proc.stdin.close()
    if proc.wait():
        raise RuntimeError(repo)
    save(f'source/{repo}/{label}/manifest.json',evidence)
    print(repo,label,len(evidence),sum(r['lines'] for r in evidence),flush=True)

if __name__=='__main__':
    import sys
    mode=sys.argv[1]
    for p in sorted(Path('activity').glob('*/*.json')):
        for ref,d in json.loads(p.read_text())['refs'].items():
            name=ref.replace('/','_')
            if (mode=='large') != (name=='review_remaining-identifiers'):
                continue
            paths={path.split('\t')[-1] for path in Path(f'{p.stem}_{name}_paths.tsv').read_text().splitlines()
                   if Path(path.split('\t')[-1]).suffix.lower() in EXTENSIONS}
            extract(p.stem,name,d['after'],paths)
