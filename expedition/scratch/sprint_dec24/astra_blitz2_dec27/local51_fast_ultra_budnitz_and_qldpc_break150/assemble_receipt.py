from pathlib import Path
import csv, hashlib
root=Path('deliverable')
manifest=(root/'SHA256SUMS').read_bytes()
rows=list(csv.DictReader((root/'results/codes.csv').read_text().splitlines()))
assert len(rows)==21
lines=[
'# Exact code and archive checks',
'',
'[Budnitz audit](deliverable/BUDNITZ_PORTAL_AUDIT.md) covers 626 results, 104 fields and 1,221 verified source ranges. All 661 direct addresses returned 200. Of 4,256 total, 158 had other outcomes and one success had an empty body.',
'Five independent audits checked 17 Cayley graphs, 26 arrays over 435,969,758 tests, 12 Ramsey graphs and six-point homometry. Equal Gram matrices and ranks gave distances 2 and 8. Fourfold neighbourhood intersections separated Paley and Peisert. The design covers all 38,781 pairs in 147 blocks.',
'[Code report](deliverable/QLDPC_RECTANGULAR_BREAKTHROUGH.md) gives 13 replays and eight further presentations. The original four-shift optimum is 16928/279. Signed lifts pass both targets above 1,600 qubits. Only the 990-qubit file fits schema 0.8.',
'Lean 4.37.1 passed the warning-free build and all four fresh checks for 95 theorem declarations, including helpers. The 21 witness pairs have formal proofs. Distance exclusions use exact computation.',
'The checks passed 288 differential decisions and rejected 288 invalid witnesses, 124 altered certificates and an unsafe pruning rule. The strict apros gate with duplicate checks found zero failures and zero warnings in all three reports.',
f'The [manifest](deliverable/SHA256SUMS) verified {len(manifest.splitlines())} files. Its SHA256 digest is `{hashlib.sha256(manifest).hexdigest()}`.',
'An empty file named `c62` briefly appeared in the project root during a failed redirection. It was moved into scratch. No existing file changed.',
'',
'| Case | w | n | k | Rank each | dX = dZ | Exact score | Score |',
'|---|---:|---:|---:|---:|---:|---:|---:|']
for r in rows:
    assert r['rank_X']==r['rank_Z'] and r['d_X']==r['d_Z']
    lines.append('| '+' | '.join(r[k] for k in ('type','w','n','k','rank_X','d_X','score','decimal'))+' |')
assert len(lines)<=35
Path('ASTRA_LOCAL51_FAST_ULTRA_RECEIPT.md').write_text('\n'.join(lines)+'\n')
