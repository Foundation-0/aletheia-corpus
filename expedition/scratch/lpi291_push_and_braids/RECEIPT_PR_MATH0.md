# RECEIPT PR math0
PR: https://github.com/Foundation-0/math0/pull/314 (branch feat/uniform-odd-girth-spectral-turan-union-closed, base origin/main 321577c)
Commit: d2d908205cc2e9b2cd1b8fae379a0400d1eac8f2 (pushed, remote == local)
R4 (SHA-256 of verifier stdout):
- odd-girth-uniform-bound-and-cut-redundancy: ff6d30a03e5970ff7e0c8550a87d8f4b8b5a0ddea4c3528f0b7e7792948fb387
- weighted-spectral-turan-rank3 (exact): ddae0cc0511a34b250561326586d994b2b99609f264f3a5e78b6393825d5c6cd
- weighted-spectral-turan-rank3 (sturm 11-vertex): c736b6e10423afa6746ca4303648e5f199f07ebf4f8e7f55620252598274ecd1
- union-closed-three-sets-classification: 34a4097d0c9a3494b172d03c51ddcea2ec15b9a0a2c447b3e9dd2bf506a7e8e4
Python: 6 scripts x 3 modes (-I -B, -I -O -B, -I -B -W error): identical stdout, rc=0. fibre_pricing.py is a library, empty stdout.
Lean: 5 files rc=0, 0 sorry (WeightedSpectralTuranCounterexample, UnionClosedTriples{Bounds,6A,6B,6C}).
Hygiene: audit_hygiene.py ok=True on all 16 md/py/lean/c files (dash=0, home=[], id=[], priv=[]); 0 __pycache__; 0 edits to site/.
Added 3 README.md files (hashes the REPORTs refer to); git add --sparse was needed (sparse checkout).
Caveat: no `apros` binary on PATH, so the apros audit was NOT run; audit_hygiene.py was used instead.
Worktree removed after push confirmed.
