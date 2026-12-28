# Independent Blinded Verification Audit — 5 Checked Ramsey Inequalities & 14 LJCR Covering Design Improvements (Wave 2)

You are an independent adversarial auditor verifying TWO untrusted submission packages before repository publication (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Do NOT modify any file inside either source directory! Copy them to `$HOME/.cache/aletheia-snaps/audit_ramsey5_ljcr14/` (`chmod -R u+w` on cleanup, delete completely before finishing!).

## Package A: 5 Checked Ramsey Inequalities
- Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local38_ramsey_ds1_final_sprint/deliverable`
- Archive: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local38_ramsey_ds1_final_sprint/ramsey-ds1-wave2.tar.gz`

## Package B: 14 LJCR Covering Design Improvements (Wave 2)
- Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local39_covering_designs_ljcr_wave2/deliverable`
- Archive: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local39_covering_designs_ljcr_wave2/covering-designs-wave2.zip`

## Mandatory 7-Point Adversarial Audit Checklist (For BOTH Package A AND Package B!)
1. **Archive & Checksum Integrity:** Verify `sha256sum -c SHA256SUMS` exits 0 in BOTH sandboxes (`19/19` for A, `48/48` for B) AND after extracting BOTH archives (`tar.gz` for A, `zip` for B). Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, or build junk in either `deliverable/`.
2. **Independent Zero-Shared-Code Mathematical & Computational Audit:**
   - **Package A:** Write a fresh short independent Python script verifying ALL 5 Ramsey witness colorings (`R(J_6,K_6)>=59`, `R(C_4,C_4,J_6)>=26`, `R(K_3,K_3,J_5)>=31`, `R(C_4,C_4,K_5)>=25`, `R(C_4,C_4,K_6)>=31`) — confirm exact vertex counts, symmetry, color bounds, and zero forbidden monochromatic subgraphs! Also run the package's C++17 & 3-mode Python oracles and confirm tamper rejections.
   - **Package B:** Write a fresh short independent Python script spot-checking at least 5 of the 14 covering designs (including `C(19,9,6)<=550`, `C(35,6,4)<=4390`, `C(55,9,3)<=368`, `C(45,14,3)<=58`, `C(47,8,3)<=344`): verify exact block sizes, block counts, and 100% exhaustive t-subset coverage! Also run the package's C++17 replay, 3-mode Python oracles, and tamper rejections.
3. **Lean 4.37.1 Clean Rebuild & Fresh Kernel Check (`Init`-only):**
   - For BOTH A (`Bounds`, 5 zero-axiom proofs) and B (all 8 Lean modules, 28 zero-axiom declarations): confirm `lean-toolchain` is `v4.37.1`, ONLY `Init` imported (NO Mathlib, NO `sorry`, NO custom `axiom`), run `lake build --wfail` (`RC=0`), inspect `#print axioms` (`0` axioms!), and run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` (`RC=0`) on EVERY module!
   - **CRITICAL RAM SAFETY RULE:** NEVER invoke bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` inside each sandbox's `lean/` directory!
4. **Honest Scope Check:**
   - Confirm Package A honestly attributes `R(J_6,K_6)>=59` to Exoo's construction, discloses the missed 5-record target, and keeps priority unclaimed.
   - Confirm Package B honestly separates the 5 strict post-LJCR wins, 2 later-report ties, and 7 LJCR-only cuts, and keeps global priority open.
5. **External Prose & Hygiene Gate:** Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py"` with `--dupes --strict` on all public Markdown docs of BOTH packages (`0` failures, `0` warnings). Scan all files in both `deliverable/` trees for `/home/`, `/Users/`, internal IDs (`LOCAL38`, `LOCAL39`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), or secrets (`0` hits).
6. **Clean Teardown:** Remove `$HOME/.cache/aletheia-snaps/audit_ramsey5_ljcr14/` completely (`chmod -R u+w` first) and confirm BOTH source `deliverable/` trees still pass `sha256sum -c SHA256SUMS` untouched.
7. **Verdict Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/AUDIT_FLASH_LOCAL38_LOCAL39_VERDICT.md` (`<= 40 lines`) with explicit `7/7 PASS` or `FAIL` tables for BOTH Package A and Package B, exact counts, both `SHA256SUMS` digests, and any defects found.
