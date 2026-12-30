"""Check the deliverable set and produce a portable archive of proof materials."""
import hashlib,zipfile,re,json
from pathlib import Path
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def require(x,m):
    if not x: raise ValueError(m)
report=Path('DOOR41_QLDPC_WAVE2_HIGH_DIST_REPORT.md')
items={report,Path('SUBMISSION_SHA256SUMS'),Path('submission_pack.zip')}
for line in Path('SUBMISSION_SHA256SUMS').read_text().splitlines():
    h,name=line.split('  ',1)
    require(h==digest(Path(name)),name)
    items.add(Path(name))
for token in """
verify_door41_qldpc.py independent.sh selection.txt r4.log checks.sh submit.sh stage.sh env.sh integrate.sh
milp.sh assemble.py geom.py make_memory.py three.py hook.py cyclic.py high.py high.log long.log pairs.py pairtest.cpp product_scan.py products.csv products.log
routing/*.json rotations/*.json designs/*.json
audit/*.py audit/refresh.sh audit/full.log audit/weight.log audit/benchmarks.csv audit/grassl/bounds.csv audit/final.log audit/final-compare.log
audit/final/*.csv audit/final/*.tsv audit/final/*.txt audit/final/metrics-diff.json audit/final/wave1.json audit/final/summary.json audit/final/pack.json audit/final/pr-*/files.tsv
audit/initial/head.txt audit/initial/board.csv audit/weight.cpp
puncture/*.py puncture/*.json puncture/*.md puncture/*.cpp puncture/*.log
scheduling/*.py scheduling/*.cpp
groupsearch/*.cpp groupsearch/*.py groupsearch/*.md groupsearch/*.csv groupsearch/weight_counts.log groupsearch/independent.jsonl groupsearch/groups groupsearch/thresholds
receipts/*.log receipts/*.rc receipts/*.csv receipts/*.diff receipts/*.base receipts/*.commit receipts/*.txt receipts/isolated.cmd receipts/optimized.cmd receipts/warnings.cmd
receipts/*/*.log receipts/*/*.rc receipts/*/paths.txt receipts/*/commit receipts/*/*.rss_kb receipts/*/proof/*.cnf receipts/*/proof/*.drat
""".split():
    for f in Path().glob(token):
        if f.is_file() and f.name not in ('submit.log','single.log'):
            items.add(f)
for path in re.findall(r'\]\(([^)]+)\)',report.read_text()):
    if path.startswith('https://') or path=='SHA256SUMS':continue
    f=Path(path)
    require(f in items or f.is_dir() and any(f in p.parents for p in items),path)
for ext in ['cnf','drat']:
    require(sum(p.suffix=='.'+ext for p in items)==130,ext)
require(len([p for p in items if p.suffix=='.stim'])==24,'stim')
manifest=Path('SHA256SUMS')
manifest.write_text(''.join(f'{digest(p)}  {p}\n' for p in sorted(items)))
items.add(manifest)
review=Path('review_evidence.zip')
with zipfile.ZipFile(review,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
    for p in sorted(items):z.write(p)
with zipfile.ZipFile(review) as z:
    require(z.testzip() is None,'CRC')
    for p in items:
        require(z.read(str(p))==p.read_bytes(),str(p))
print('archive and links verified',len(items),'files',review.stat().st_size,'bytes')
Path('ARCHIVES_SHA256SUMS').write_text(''.join(f'{digest(p)}  {p}\n' for p in (report,manifest,Path('SUBMISSION_SHA256SUMS'),Path('submission_pack.zip'),review)))
