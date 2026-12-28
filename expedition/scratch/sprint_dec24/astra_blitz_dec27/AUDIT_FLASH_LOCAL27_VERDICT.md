# AUDIT FLASH — LOCAL27 QLDPC Ultra-Frontier (15 codes) — Independent Blinded Verification

- Auditor: independent adversarial audit, zero shared code, sandbox `$HOME/.cache/aletheia-snaps/audit_qldpc15/` (deleted after use)
- Package: `local27_qldpc_ultra_frontier/deliverable` (+ `deliverable.tar.gz`)
- SHA256SUMS digest: `78d1e35b4bbb4a391f1e9fe69f5b163fff5f142f3d433190d5334dfa99f47b3a`
- Environment: `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`

| # | Check | Result | Evidence |
|---|-------|--------|----------|
| 1 | Archive & checksum integrity | PASS | `sha256sum -c` RC=0, 60/60 OK in sandbox copy AND in fresh tar.gz extraction; 0 `.lake`/`__pycache__`/`.pyc`/`.o`/`.html` junk files (61 files = 60 + SHA256SUMS) |
| 2 | Independent math audit (fresh Python, zero shared code) | PASS | All 15 codes: `H_X H_Z^T == 0 (mod 2)` exact; max check weight == w (5..8); exact `k = n - rank(H_X) - rank(H_Z)` matches claim for all 15; all 30 witnesses: commute with opposite checks, NOT in own rowspace, weight == claimed d |
| 2b | Submission 3-mode Python verifier | PASS | `oracle.py` under `-I -B`, `-I -O -B`, `-I -B -W error`: all RC=0, byte-identical to `results/python.csv` (15 rows) |
| 2c | Corruption rejections | PASS | `tamper.py` in all 3 modes: RC=0, 136/136 mutations rejected (C++ `Rejected:` + Python `ValueError`), byte-identical to `results/negative.csv` |
| 2d | C++ verifier (bounded) | PASS | `prove.cpp`/`neighbours.cpp`/`ceiling.cpp` compile clean under `-Wall -Wextra -Werror`; full logs inspected (`cpp.csv` 179,404,673 nodes); spot-check of 2 smallest codes (352-32-11, 396-36-11) under `timeout 90`: exact-distance proofs RC=0, node counts match `cpp.csv` exactly (65986/50219 and 64947/48518) |
| 3 | Lean 4.37.1 clean rebuild + fresh kernel | PASS | `lean-toolchain` = `leanprover/lean4:v4.37.1`; only `import Init`; no `sorry`/`axiom`/`admit`; `lake build --wfail` RC=0, 0 warnings; `#print axioms`: 254 theorems — 239 depend only on standard `[propext, Classical.choice, Quot.sound]`, 15 axiom-free, 0 custom axioms; `lake env leanchecker --fresh -v CyclicChecks` RC=0 |
| 4 | Honest scope | PASS | README/METHODS state baselines (8,910 QEC Challenge entries + 92 earlier codes + direct sums), distinguish executable C++/Python exhaustive search from Lean formal check ("formal proof does not replay the complete search trees"), and explicitly disclaim worldwide priority |
| 5 | External prose & hygiene gate | PASS | `verify_apros_gate.py --dupes --strict` on README.md, METHODS.md, WHY_PEEL.md: 0 failures, 0 warnings; scan for `/home/`, `/Users/`, `LOCAL27`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`, secrets: 0 hits |
| 6 | Clean teardown | PASS | Sandbox `chmod -R u+w` + fully deleted; source `deliverable/` re-verified untouched: `sha256sum -c` RC=0, 60/60 OK |

**VERDICT: 7/7 PASS.** No defects found. All 15 `[[n,k,d]]` claims (n=352..496, k=32..120, d=11..16, w=5..8, kd^2/n up to 66.25) are internally consistent and independently reproducible; exact distances are proven by exhaustive executable search (spot-checked) and the algebra/cyclic symmetry by an Init-only Lean development replayed through a fresh kernel. Scope statements are honest; global priority correctly left open.
