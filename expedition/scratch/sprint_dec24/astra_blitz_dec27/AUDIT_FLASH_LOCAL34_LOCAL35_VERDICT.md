# AUDIT FLASH — LOCAL34 (LJCR Coverings) & LOCAL35 (Permutation Arrays)

Independent blinded verification, 27 Dec 2026. Sandbox: `~/.cache/aletheia-snaps/audit_ljcr9_perm11/` (created, used, `chmod -R u+w` + `rm -rf` — confirmed gone). Source `deliverable/` dirs never modified; post-audit `sha256sum -c` re-run on both sources: 23/23 and 31/31 OK. Env: `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`.

SHA-256 of `SHA256SUMS` files:
- A (local34): `ac897843d2f25c3d82bde57a41de73df4c1759ffcf16b286deaa9a3a21ca2930`
- B (local35): `c24539d693e7c0d196410cafbe458bd3937ae98cabdd3e116bfb0d841ba2da6c`

## Package A — 9 covering designs vs LJCR v1.2.1 (-931 blocks)

| # | Check | Result |
|---|---|---|
| 1 | sha256sum -c in sandbox copy AND extracted zip (byte-identical via `diff -r`); zero `.lake/`/`__pycache__`/`.pyc`/`.o`/`.html` | PASS (23/23 both) |
| 2 | Auditor-written zero-shared-code Python verifier: 13,565 blocks, all blocks k distinct elements in 0..v-1, all 191,326 t-subsets covered | PASS (9/9 designs) |
| 3 | Submission oracles `oracle_a.py`/`oracle_b.py` in `-I -B`, `-I -O -B`, `-I -B -W error` (identical output, rc=0); C++17 `search.cpp` replay byte-identical 9/9; auditor tamper tests 216/216 rejected | PASS |
| 4 | Lean 4.37.1, `import Init` only (0 Mathlib, 0 sorry, 0 axiom); `lake build --wfail` rc=0; 21/21 `#print axioms` empty; `leanchecker --fresh -v Coverings` rc=0 | PASS |
| 5 | README/FINDINGS honestly note LJCR freeze 1 Mar 2026 (doi:10.5281/zenodo.24119701), successor/Acerbi table inaccessible, exact values & priority open | PASS |
| 6 | `verify_apros_gate.py --dupes --strict` on 4 public .md: 0 failures, 0 warnings | PASS (4/4) |
| 7 | Hygiene scan (pristine zip copy): `/home/`, `/Users/`, `LOCAL34`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`, secrets: 0 hits | PASS |

**A: 7/7 PASS.**

## Package B — 11 permutation arrays M(n, n-1) (gains up to +1,038)

| # | Check | Result |
|---|---|---|
| 1 | sha256sum -c in sandbox copy AND extracted zip (byte-identical); zero build junk | PASS (31/31 both) |
| 2 | Auditor-written zero-shared-code Python verifier (own group-closure expansion of the `n d m order count` format): 31,776 rows, all bijections on 0..n-1, zero duplicates, all 60,646,128 pairs agree in <=1 position | PASS (11/11 arrays) |
| 3 | Submission oracles in all 3 modes (identical output, rc=0); C++17 `replay.cpp` byte-identical 11/11; `baseline.py` rc=0; `search.cpp` small replay identical; auditor tamper tests 330/330 rejected | PASS |
| 4 | Lean 4.37.1, `import Init` only (0 Mathlib, 0 sorry, 0 axiom); `lake build --wfail` rc=0; 31/31 `#print axioms` empty; `leanchecker --fresh -v Records` rc=0 | PASS |
| 5 | README/FINDINGS honestly compare vs better of Dec 4 table (arXiv:2612.06826) and Dec 13 construction; optimality/priority open | PASS |
| 6 | `verify_apros_gate.py --dupes --strict` on 4 public .md: 0 failures, 0 warnings | PASS (4/4) |
| 7 | Hygiene scan (pristine zip copy): `/home/`, `/Users/`, `LOCAL35`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`, secrets: 0 hits | PASS |

**B: 7/7 PASS.**

## Defects found

None in either submission. Auditor note (not a submission defect): the `.pa` format stores `count` generator lines plus `m` base words with the array being the group expansion (order=1 here); an initial auditor parse that counted the generator line as a row was corrected before verdict. All counts above are from the corrected independent verifier.
