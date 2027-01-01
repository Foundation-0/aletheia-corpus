"""Check indexed zstd frames. Requires E7 and ./verify in the current directory."""
import csv, hashlib, subprocess, sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
assert __debug__
file=Path(sys.argv[1])
ranges=Path(sys.argv[2])
threads=int(sys.argv[3])
rows=list(csv.DictReader(ranges.open(),delimiter='\t'))
assert len(rows)==256
if len(sys.argv)>4:
    selected={a for a in sys.argv[4:]}
    rows=[r for r in rows if r['chunk'] in selected]
    assert len(rows)==len(selected)
def test(r):
    with file.open('rb') as f:
        if file.name==r['chunk']+'.zst':
            assert len(rows)==1 and file.stat().st_size==int(r['bytes'])
        else:
            f.seek(int(r['offset']))
        data=f.read(int(r['bytes']))
    assert hashlib.sha256(data).hexdigest()==r['sha256']
    binary=subprocess.run(['zstd','-qdc'],input=data,stdout=subprocess.PIPE,check=True).stdout
    assert len(binary)==42*int(r['rows'])
    got=subprocess.run(['./verify'],input=binary,stdout=subprocess.PIPE,check=True)
    actual=got.stdout.decode().split()
    assert actual==[r[j] for j in ('rows','boundary','decompositions','exception')]
    return r['chunk'],actual
with ThreadPoolExecutor(threads) as pool:
    for name,counts in pool.map(test,rows):print(name,*counts,flush=True)
