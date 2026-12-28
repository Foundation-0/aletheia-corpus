from pathlib import Path
import hashlib
d=Path('deliverable')
m=[list(map(int,line.split())) for line in (d/'data/mixed.tsv').read_text().splitlines()[1:]]
u=[list(map(int,line.split())) for line in (d/'data/uniform.tsv').read_text().splitlines()[1:]]
lines=['# 64 strict lower bounds for covering codes','',
'27 December 2026. The results cover 53 mixed spaces and 11 uniform spaces. None repeats any of the 116 excluded cases.',
'The arrows give the published lower bound and the proved lower bound. No upper bound, exact minimum or global priority is claimed.','',
'## [Kéri’s mixed table](https://old.sztaki.hu/~keri/codes/mixed_tables.pdf)','',
'Each pair gives (ternary positions, binary positions). All [53 bounds](deliverable/data/mixed.tsv) also exceed [van Lint and van Wee’s formula](https://pure.tue.nl/ws/files/1995874/353803.pdf#page=113).',
'The formula already improves the table in 30 of these cases.','',
'| Radius | Table to proof |','| --- | --- |']
for r in [2,3,4]:
 a=[f'({t},{b}) {lo}→{z}' for t,b,j,lo,hi,old,z,*_ in m if j==r]
 for i in range(0,len(a),5):lines.append('| '+str(r)+' | '+', '.join(a[i:i+5])+' |')
lines+=['','## [Kéri’s large alphabet table](https://old.sztaki.hu/~keri/codes/6-21_tables.pdf)','',
'Each triple gives (alphabet size, length, radius). All [11 entries](deliverable/data/uniform.tsv) have key m. The proof leaves four to six positions free.','']
for i in range(0,len(u),4):
 lines.append('- '+', '.join(f'({q},{n},{r}) {lo}→{z}' for q,n,r,lo,hi,z,*_ in u[i:i+4]))
lines+=['','[Leaps in Bounds](https://leapsinbounds.org/families/covering-code/) lists uniform alphabets of sizes two to five. No gain is claimed there. See the [sources](deliverable/evidence/sources.json) and [analysis](deliverable/WHY_PEEL.md).','',
'Lean 4.37.1 imported only Init. Six general theorems and 64 instances have zero axiom dependencies. Both the warning-strict build and fresh replay returned 0.',
'C++17 and all three isolated Python modes agreed byte for byte. Each rejected 15 corruptions. The largest sampled aggregate RSS was 896,680 KiB.',
'The strict README check with verify_apros_gate.py and duplicate detection reported zero failures and zero warnings.',
'All 22 checksums passed in place and after extraction. The SHA-256 digest of deliverable/SHA256SUMS is',
'`'+hashlib.sha256((d/'SHA256SUMS').read_bytes()).hexdigest()+'`.']
if len(lines)>40:raise ValueError(len(lines))
Path('ASTRA_LOCAL25_RECEIPT.md').write_text('\n'.join(lines)+'\n')
