import json, collections
from pathlib import Path
from hashlib import sha256
digest=lambda s:sha256(Path(s).read_bytes()).hexdigest()
rows=json.loads(Path("deliverable/evidence/results.json").read_text())
groups=collections.defaultdict(list)
for i in rows:
 q,n,d,w,old,b=[i[k] for k in ("q","n","d","w","upper","proved")]
 groups[(0,d,0) if w else (q,0,0)].append((f'({n},{d},{w})' if w else f'({n},{d})')+f' {old}→{b}')
lines=['# Upper bounds for codes, 27 December 2026','',
'The [study](deliverable/README.md) improves 67 upper bounds among 658 open entries. The 32 earlier improvements concern 31 distinct cells because both ends changed at (46,8,7). The search excluded those cells and three neighbours.','',
'The [constant weight table](https://aeb.win.tue.nl/codes/Andw.html) accounts for 32. The other 35 are [binary](https://aeb.win.tue.nl/codes/binary-1.html), [ternary](https://aeb.win.tue.nl/codes/ternary-1.html), [quaternary](https://aeb.win.tue.nl/codes/quaternary-1.html) and [quinary](https://aeb.win.tue.nl/codes/5ary-1.html). Two downloads matched on every page.','',
'[Earlier work](deliverable/RESULTS.md) gives 30 stronger and five equal unrestricted bounds. Priority beyond the sources checked remains open. No lower bound or optimum is claimed.','',
'| Family | Parameters in the stated order and upper bound (table → proved) |','|:---|:---|']
for (q,d,w),entries in sorted(groups.items()):
 family=f'$A_{{{q}}}(n,d)$' if q else '$A(n,d,w)$'
 width=5 if q else 4
 for i in range(0,len(entries),width):
  lines.append('| '+family+' | '+' · '.join(entries[i:i+width])+' |')
lines+=['',
'* Lean 4.37.1 with Init alone passed `lake build --wfail` and seven fresh kernel replays with RC=0. The audit covers 67 bounds and 60 supporting theorems. Each bound uses only `propext`, `Classical.choice` and `Quot.sound`. Peak sampled group memory was 933,896 KiB.','',
'* Independent C++17 at `-O3` and Python in `-I -B`, `-I -O -B` and `-I -B -W error` modes agreed byte for byte. All four rejected all 16 corruptions. The checks passed again after extraction.','',
'* The strict `verify_apros_gate.py` check with duplicate detection returned zero failures and zero warnings on all four study documents. All 35 files passed SHA256 verification in place and after extraction.','',
'* SHA256 of `SHA256SUMS` is `'+digest('deliverable/SHA256SUMS')+'`.',
'* SHA256 of [the archive](deliverable.tar.gz) is `'+digest('deliverable.tar.gz')+'`.']
assert len(lines)<=40,len(lines)
assert sum(z.count('→') for z in lines)==68
Path('ASTRA_LOCAL26_RECEIPT.md').write_text('\n'.join(lines)+'\n')
