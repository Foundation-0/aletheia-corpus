from pathlib import Path
from collections import Counter
import hashlib,csv,json,re,sys,subprocess,zipfile,os
D=Path('deliverable')
W=Path('work')
def need(t,message):
 if not t:raise ValueError(message)
def digest(path):
 return hashlib.sha256(path.read_bytes()).hexdigest()
formal=(W/'formal.log').read_text()
need('fresh replay RC=0' in formal and 'lake build --wfail RC=0' in formal and '491 theorems checked' in formal, 'formal status')
lines=[r for r in formal.splitlines() if r.startswith('info: Frontier.lean:') and 'axiom' in r]
need(len(lines)==491 and sum('does not depend' in r for r in lines)==48,'axiom audit')
need(sum('[propext, Classical.choice]' in r for r in lines)==336,'standard')
need(sum('[propext, Classical.choice, Quot.sound]' in r for r in lines)==107,'quotient')
(D/'results/formal.txt').write_text('Lean 4.37.1\n'+'\n'.join(lines)+'\n491 theorems checked\nlake build --wfail RC=0\nfresh replay RC=0\n')
need((D/'results/roots.txt').read_text().count(' logical ')==96,'roots')
need((D/'results/roots.txt').read_text().endswith('144 invalid C++ inputs rejected\n'),'negative')
for side in 'ab':
 for i in range(1,4):
  need((W/f'{side}.all.{i}').read_bytes()==(D/f'results/oracle_{side}.jsonl').read_bytes(),'modes')
need((W/'gates.log').read_text().count('summary: 0 failure(s), 0 warning(s)')==3,'prose')
subprocess.run(['bash','work/hash.sh'],check=True)
subprocess.run([sys.executable,'-I','-B','work/check_files.py'],check=True)
target='studies/qldpc-weight6-and-high-efficiency-records/'
archive=Path('qldpc-weight6-and-high-efficiency-records.zip')
with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for f in sorted(D.rglob('*')):
  if f.is_file():
   info=zipfile.ZipInfo(target+str(f.relative_to(D)),date_time=(2026,12,27,0,0,0))
   info.external_attr=(0o100755 if f.suffix=='.sh' else 0o100644)<<16
   z.writestr(info,f.read_bytes(),compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
with zipfile.ZipFile(archive) as z:
 need(z.testzip() is None,'zip')
 for f in D.rglob('*'):
  if f.is_file():need(z.read(target+str(f.relative_to(D)))==f.read_bytes(),'archive mismatch')
count=len((D/'SHA256SUMS').read_text().splitlines())
with (D/'results/comparison.csv').open() as f:records=list(csv.DictReader(f))
need(len(records)==48 and all(int(r['k'])>int(r['other_sum']) for r in records),'capacity')
text="""# Local 16 | 48 exact CSS capacity records

The [study](deliverable/README.md) contains five weight-five, fifteen weight-six, six weight-seven and twenty-two weight-eight codes. The [PR archive](qldpc-weight6-and-high-efficiency-records.zip) uses `studies/qldpc-weight6-and-high-efficiency-records/` for `Foundation-0/math0`. No changes were published.

The highest weight-six score is 49/2 for `[[384,48,14]]`. The 216-qubit code stores 36 at distance 10. At weight eight, `[[336,88,14]]` scores 154/3 and gains 26 logical qubits. The weight-six search did not exceed 25. The successful shortenings retained weight eight.

Prior k includes both distance tiers of the 8,910-entry [QEC Challenge](https://qecchallenge.com/) snapshot of 27 December 2026, all 44 earlier codes and arbitrary direct sums. Each comparison fixes maximum n and w and minimum d. The [second comparison](deliverable/results/comparison.csv) also allows every other new code. Worldwide priority remains unverified.

| Code | w | Prior k | Gain | kd²/n |
|:--|--:|--:|--:|--:|
"""
for r in records:
 n,k,d,w=[r[t]for t in 'nkdw']
 text+=f"| [`[[{n},{k},{d}]]`](deliverable/data/codes/{n}-{k}-{d}.json) | {w} | {r['prior_sum']} | +{r['gain']} | {r['score']} |\n"
text+="""
## Verification

* C++17 at `-O3` excluded all 1,062 smaller weight limits and produced 96 minimum witnesses. A second pass repeated all 96 proofs without symmetry reduction. All 48 codes have dX = dZ.
* Both independent Python oracles agreed with C++ and rejected all 126 mutations in each mode. The C++ negative tests rejected 144 invalid inputs. Each Python transcript below covers 43 cyclic codes and five shortened codes in filename order.
* Lean 4.37.1 used only `Init`. All 491 theorems passed the axiom audit. The 48 rational score proofs use no axioms. The rest use only standard axioms. Both `lake build --wfail` and the fresh verbose `leanchecker` run on `Frontier` returned RC=0. Lean proves the algebra and witnesses. The executable searches prove the lower bounds.
"""
text+=f"* The strict apros gate with duplicate checks passed on all three documents with zero failures and zero warnings. All {count} entries in [SHA256SUMS](deliverable/SHA256SUMS) passed. The archive matches the directory byte for byte.\n\n"
text+="| Oracle | Modes with identical output | SHA-256 |\n|:--|:--|:--|\n"
for side in 'ab':
 text+=f"| {side.upper()} | `-I -B`, `-I -O -B`, `-I -B -W error` | `{digest(D/f'results/oracle_{side}.jsonl')}` |\n"
text+=f"\nArchive SHA-256 is `{digest(archive)}`. The [mechanism note](WHY_PEEL.md) gives the deletion bound, the block experiment and the common-kernel calculation.\n"
Path('ASTRA_LOCAL16_RECEIPT.md').write_text(text)
print('archive',archive.stat().st_size,'bytes',digest(archive))
