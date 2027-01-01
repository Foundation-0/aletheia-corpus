# Complete multipartite global rigidity

Lean 4.37.1 verified 33 theorems with no explicit imports.
Both wall times include the resource guard (lean pool, 6 GiB minimum).

- PASS in 8.749 s for `lean -M 4096 -DwarningAsError=true -o CompleteMultipartiteGlobalRigidity.olean CompleteMultipartiteGlobalRigidity.lean`
- PASS in 40.787 s for `env LEAN_PATH=. leanchecker --fresh CompleteMultipartiteGlobalRigidity`

All 33 `#print axioms` reports matched the declared theorems.
One used no axioms, 13 used `propext` and `Classical.choice`, and 19 also used `Quot.sound`.

## R4 stdout SHA-256

Each script produced identical bytes under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.

- `verify_rigidity_formula.py`  `ec017a35b47236b6df1917514380115edb55b345f6b9d69caa0c5cf1915cb67e`
- `verify_gale_duality.py`  `6ba9ac9dbfb2c8a16462678e4477732509f2427f42b286d5f8c8221c805219a1`

## File checks

- `sha256sum -c SHA256SUMS.txt` PASS for all five files.
- Strict apros with duplicate checks PASS for README.md, PR_BODY.md and PROOF.md. Each had 0 failures and 0 warnings.
