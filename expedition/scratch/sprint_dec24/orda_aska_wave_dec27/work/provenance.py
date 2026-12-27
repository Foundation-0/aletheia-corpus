"""Check read-only snapshots against the five pinned manifests and local controls."""
import hashlib,json,os
from collections import Counter
from pathlib import Path
here=Path(__file__).resolve().parent
src=here/'src'
base=here.parent
sprint=base.parent
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
assert os.environ.get('CUDA_VISIBLE_DEVICES')=='' and os.environ['PYTHONDONTWRITEBYTECODE']=='1'
def read(f): return json.loads(f.read_bytes())
footer='> Automated posting by agentic team with human oversight.'
for f in sorted((base/'pr_raw').glob('*.json')):
    d=read(f)
    live=read(here/f"live_{d['number']}.json")
    r=d['url'].split('/')[4]
    rev=d['commits'][-1]['oid']
    assert rev==live['headRefOid'] and d['body']==live['body']
    assert d['body'].rstrip().endswith(footer)
    manifest=src/(r+'_SHA256SUMS')
    sums={Path(p).name:dig for dig,p in (s.split(maxsplit=1) for s in manifest.read_text().splitlines())}
    subset=sorted(set(src.glob(r+'_*'))-{manifest})
    for path in subset:
        assert sums[path.name[len(r)+1:]]==sha(path),path
    print(f.name,sha(f),rev,len(d['files']),'files',dict(Counter(run['conclusion'] for run in d['statusCheckRollup'])),
          'manifest',sha(manifest),'subset verified',len(subset))
assert sha(base/'pr_raw/math0_theorems.md')==sha(src/'math0_THEOREM_AND_PROOFS.md')
thread=read(here/'thread.json')
assert thread['body'].rstrip().endswith(footer)
print(thread['url'],thread['state'],len(thread['comments']),'comments, last',thread['comments'][-1]['url'])
for n in [*range(51,59),*range(73,77)]:
    d=read(src/f'pr{n}.json')
    p=next(sprint.glob((f'v{n-40}_*' if n<=58 else f'lpi{n+332}_*')+'/deliverable/FINDINGS.md'))
    assert sha(p)==sha(src/f'pr{n}_FINDINGS.md')
    print(d['url'],d['state'],d['headRefOid'],p.relative_to(sprint),sha(p))
assert sha(src/'pr76_samplers.csv')==sha(p.with_name('samplers.csv'))
for p in [base/'ORDA_ASKA_WAVE_FULL_DIGEST.md',sprint/'dory2_4b_lut4_rtx3080/dory_lut4.py',
          sprint/'dory2_4b_lut4_rtx3080/FINDINGS.md',sprint/'POST_DORY_FRONTIER_BLUEPRINT.md',
          sprint/'wd_csd_triton_decode/v5_1_gqa_union/V5_1_FINDINGS.md',src/'pr76_samplers.csv']:
    print(p.relative_to(sprint),sha(p))
