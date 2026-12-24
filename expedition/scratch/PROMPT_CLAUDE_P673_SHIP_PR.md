# Task: Finalize & Ship QEDistFarkasCertificates (Pure-Init Lean 4.36.0) PR to Foundation-0/gfq-codes

## Already Completed & On Disk (Do NOT rewrite from scratch!)
1. `/tmp/qed_lean/T2.lean` (718 lines, Pure-Init Lean 4.36.0!): Already proves `NoZeroDiv` (`2,3,5,7` + `not_noZeroDiv_4`), `no_singleton_scalar`, `coupling`, `row_holds`, `agg_holds`, `checkLeaf_sound`, `checkTree_sound`, `checkAll_sound`, and `DistCert.sound`!
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p673_qedist_gfq_farkas/verify_p673_qedist_gfq.py` (`1,947,845` exact checks PASS!) & `P673_QEDIST_GFQ_CERT.json` (SHA-256 `df8f4f2ea9b64a7f80947be2ebd57124f467e08ee97a4d4096ea4c982ab28aeb`).
3. `/tmp/gfq_codes_qedist_v0/` already cloned from `Foundation-0/gfq-codes` on branch `feat/qedist-gfq-farkas-certificates`!

## Exact Finishing Steps (Time Budget: 420s — Keep it Crisp & Fast!)
1. **Stage `projects/qedist-gfq-farkas/` inside `/tmp/gfq_codes_qedist_v0/`:**
   - `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`)
   - `lean/lakefile.lean` (Pure-Init library `QEDistFarkasCertificates`, matching `/tmp/gfq_codes_qudit_v0/projects/qudit-macwilliams-rains-lp/lean/lakefile.lean`)
   - `lean/QEDistFarkasCertificates.lean`: copy `/tmp/qed_lean/T2.lean`, remove `#print axioms` lines from the library file (put them in `lean/VerifyAxioms.lean` or run via `lean --stdin`), and ADD:
     - **Sharp Odd-$q$ Binary-Parity-Cut Obstruction Theorems** (Pure-Init, `[]` axioms):
       - For $q=2$, any triple $(e_0, e_1, e_2)$ with `rem 2 (e_0 + e_1 + e_2) = 0` satisfies `ind 2 e_0 + ind 2 e_1 + ind 2 e_2 ≤ 2` (`binary_parity_cut_q2`).
       - For $q=3$ (`[1,1,1]`), $q=5$ (`[1,1,3]`), $q=7$ (`[1,1,5]`), explicit weight-3 vectors satisfy the unit weight-3 parity check `rem q (e_0 + e_1 + e_2) = 0` while achieving `ind q e_0 + ind q e_1 + ind q e_2 = 3 > 2`, refuting the binary parity cut for odd $q$ (`binary_parity_cut_fails_q3`, `_q5`, `_q7`).
     - **Concrete Certified CSS Code Distance Theorems** (instantiating `DistCert.sound` via `rfl` / kernel reduction, ZERO `native_decide`!): export compact certified `DistCert` instances directly from `P673_QEDIST_GFQ_CERT.json` for a fast-reducing suite (e.g. `toric2_q2/q3/q5` `[[8,2,2]]_{2,3,5}`, `steane_q2` `[[7,1,3]]_2`, `shor9_q2/q3/q5` `[[9,1,3]]_{2,3,5}`, `hgp_rep3_q3/q5` `[[13,1,3]]_{3,5}`, and `toric3_q2/q3/q5` `[[18,2,3]]_{2,3,5}` — include every one whose kernel check completes cleanly in <3s each so total `lake build` stays fast!).
   - **Serialize Lean build with `flock /tmp/lean_build.lock`** (NO `-j 1` on Lean 4.36.0!):
     ```bash
     flock /tmp/lean_build.lock bash -lc 'cd /tmp/gfq_codes_qedist_v0/projects/qedist-gfq-farkas/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh QEDistFarkasCertificates'
     ```
   - Verify `#print axioms` prints **ZERO axioms** (`does not depend on any axioms`) on EVERY top-level theorem (`coupling`, `checkLeaf_sound`, `checkTree_sound`, `checkAll_sound`, `DistCert.sound`, `not_noZeroDiv_4`, `binary_parity_cut_q2`, `binary_parity_cut_fails_q3/q5/q7`, and every concrete CSS distance theorem!).
2. **Clean Python Verifier & Cert (`audit-check` 0 failures!):**
   - Copy `verify_p673_qedist_gfq.py` -> `projects/qedist-gfq-farkas/verify_qedist_gfq_farkas.py`, replacing ANY hardcoded `[REDACTED_SECRET:unix_home_path]` path with `Path(__file__).resolve().parent / "QEDIST_GFQ_FARKAS_CERT.json"`, and stripping ALL internal IDs (`P673`, `SOP-*`, `LPI-*`, `Track *`, `EXP-*`).
   - Run `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) inside `projects/qedist-gfq-farkas/` and confirm bit-identical SHA-256 of `QEDIST_GFQ_FARKAS_CERT.json` with `"all_checks_passed": true`.
3. **Clean `README.md` (`apros` voice, 0 internal IDs, 0 AI/vendor/model mentions, 0 host paths):**
   - Direct, concise mathematical prose explaining: (a) field-independent satisfied-check coupling over any integral-domain modulus `NoZeroDiv q` (plus the composite-ring failure at `q = 4`), (b) exact-$\mathbb{Q}$ Farkas + branch-and-bound soundness (`DistCert.sound`) and concrete certified CSS distances over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5$, and (c) the sharp odd-$q$ binary-parity-cut obstruction (`q=2` vs `q=3,5,7`).
4. **Audit, Commit, Push & Open PR:**
   - Run `"$HOME/.local/bin/aletheia" audit-check <file> --safety-scan` on EVERY staged file (`0` failures, `0` personal path leaks!).
   - Commit cleanly on `feat/qedist-gfq-farkas-certificates`, push standalone (`git -C /tmp/gfq_codes_qedist_v0 push -u origin feat/qedist-gfq-farkas-certificates`), and open PR on `Foundation-0/gfq-codes` (`gh pr create --repo Foundation-0/gfq-codes ...`).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p673_qedist_gfq_farkas/FINDINGS.md` (`<=25L`) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p673_qedist_gfq_lean_receipt.txt` with PR URL, commit SHA, theorem count, axiom check `[]`, `leanchecker` RC, `3x -I` SHA-256, and `audit-check` verdict.
