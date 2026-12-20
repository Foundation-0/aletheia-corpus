# Blinded Independent Mathematical & Lean Audit: Steinke–Zakynthinou CMI Sharpening

Perform a strict, adversarial, independent mathematical & Lean verification of the staged PR at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_steinke_cmi_sharp`
(branch `feat/threshold-cmi-private-tag-sharpening-and-kl-walls`, commit `f6d4ec136e9607df4e4f851e8702b29c8fa06989`).

## Adversarial Checks Required (ZERO Rubber-Stamping!)
1. **Cross-Check Every One of the 4 Sharpening Steps Against the Original Proof!**
   - Read the actual original Steinke–Zakynthinou written proof and `SteinkeZakynthinou.lean` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/repo` (`git show origin/main:...` or find the exact paths under `results/` and `lean/Conjectures/` — do NOT modify anything in `solved_conjectured_1337/repo`!).
   - Read all files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_steinke_cmi_sharp/studies/threshold-cmi-private-tag-sharpening/`.
   - **Check each of the 4 claimed sharpenings mathematically from first principles** against the original proof's exact inequalities (checking for ANY dropped factor of 2, invalid Cauchy–Schwarz re-indexing, wrong leaf/node charge counting, wrong $\exp(D_0)$ transport bound, or unproved gap):
     1. Tight Cauchy–Schwarz: `(r+1)/(r-1)` vs `r^2/(r-1)^2`
     2. Leaf-cost `3` vs `4`
     3. Node charge `4` vs `8`
     4. Transport `exp(D_0)` vs `e` (`D_0 <= 15/32`)
     5. Method floor `>= 3.00` nats
   - State for EACH of (1)–(5): **SOUND** or **FLAWED** (with exact counterexample or line-level fix if flawed!).
2. **Check Lean Formalization Depth, Soundness & Scope Honesty:**
   - Inspect all Lean files in `studies/threshold-cmi-private-tag-sharpening/`: check whether theorems are purely arithmetic rational evaluations (`decide`) or include structural algebraic lemmas, whether any theorem is vacuous, and whether the README/docstrings honestly report the exact scope (what Lean certifies vs what is proved in the accompanying analysis).
   - Independently run `PATH="$HOME/.elan/bin:$PATH" lake build --wfail` (or check toolchain + build cleanly), `$HOME/.local/bin/leanchecker --fresh` on all 4 modules, `#print axioms`, and `3× R4` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) on the Python verifier, confirming exact stdout SHA-256 and `0` bare asserts / `0` floats!
   - Check leak scan (`rg -n '/home/|Co-Authored-By|sorry|admit|axiom |native_decide|LPI-|EXP-|SOP-'` on added files, `RG_EXIT=1`) and author/committer (`Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`).
3. **Verdict Receipt (`<=30L`):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/RECEIPT_BLINDED_AUDIT_STEINKE_CMI.md` with:
   - `VERDICT=PASS`, `VERDICT=PASS_WITH_CAVEATS`, or `VERDICT=FAIL`
   - Line-by-line audit verdict (SOUND / FLAWED + brief math reason) for ALL FIVE items: (1) Tight CS, (2) Leaf-cost 3, (3) Node charge 4, (4) Transport `exp(D_0)`, (5) Method floor `>= 3.00`
   - Confirmed sharpest valid CMI constant (nats)
   - `lake build`, `leanchecker --fresh`, `#print axioms`, `3× R4` SHA-256, `RG_EXIT=1`, and whether `SteinkeZakynthinou.lean:81` can be directly tightened upstream in `solved-conjectures`.
