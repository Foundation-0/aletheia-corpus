# Rescue, Verify & Ship Strike 6: Pure-Init Lean Witt/Golay Rank-23 Tensor Rigidity + F4 [98,16]_4 Trichotomy Audit

## Current State on Disk (`opus_strike06_witt_golay_f4_lean/`)
The previous worker reached its wall-clock timeout right after compiling `Strike06Core/Bits.olean` and `Strike06Core/Sums.olean`, writing `WittGolay/Rank23.lean` (35.8 KB), and generating exact Farkas certificates in `scratch/find_certs.py` + `scratch/trichotomy_certs.json` (showing `R0`, `R1`, `R2` certificates for `[98,16]_4 d=61` and `[116,7]_4 d=83`).

## Mission (Rigorous Verification First — Zero Smuggling, Zero Hype)
1. **Audit & Finish `WittGolay/Rank23.lean` (Pure-`Init` Lean 4.37.1):**
   - Inspect `Strike06Core/Bits.lean`, `Strike06Core/Sums.lean`, `WittGolay/Rank23.lean`, and `lakefile.toml` (and tail of `opus56_strike06.log` if helpful to see the exact last step).
   - Verify `WittGolay/Rank23.lean` uses ONLY `import Init` (plus `Strike06Core.*`), ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`partial`.
   - Ensure a clean root module `WittGolayDualityCert.lean` re-exports the proved theorems (update `lakefile.toml` if needed so `defaultTargets` builds cleanly without missing empty stubs like `F4Herm` unless we populate `F4Herm` cleanly!).
   - Under `flock -w 1800 "$HOME/.cache/aletheia-pools/lean.lock"` (after checking `$HOME/.cache/aletheia-pools/heavy_model_loader.lock` is idle), run:
     - `lake build` (RC=0)
     - `$HOME/.local/bin/leanchecker --fresh <RootModule>` (RC=0)
     - `#print axioms` on all main theorems (only standard axioms `[propext, Classical.choice, Quot.sound]` or subset).
   - If `WittGolay/Rank23.lean` has minor compilation errors or unfinished final lines, repair them cleanly without weakening any theorem statement!
2. **Audit `scratch/find_certs.py` & `scratch/trichotomy_certs.json` (Critical Law-3/Law-4 Check on `[98,16]_4`):**
   - Inspect `scratch/find_certs.py` and `scratch/trichotomy_certs.json` carefully!
   - Determine with 100% mathematical honesty whether the three branches `R0, R1, R2` for `[98,16]_4 d=61` constitute a COMPLETE **UNCONDITIONAL** proof of `d_UB(98, 16)_4 <= 60` (eliminating the extension-license dependency from `Foundation-0/quotient-lp-bounds#50`), OR whether any branch still assumes a table cell or unproved case split!
   - Note: `[116,7]_4 d=83` is ALREADY KNOWN (`N0`, Sambale `lp_dual/changes.csv`), so label `[116,7]_4` strictly `N0` if included at all!
   - Write a standalone zero-float exact rational verifier `verify_strike06.py` verifying:
     (a) the exact rank-23 symmetric 3-tensor / Witt/Golay invariants & finite witness checks, and
     (b) the exact Farkas dual inequalities for `[98,16]_4 d=61` (`R0, R1, R2`) with explicit mathematical justification of case completeness (or explicit caveat if conditional!).
   - Verify 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, zero bare `assert`s) with identical output & SHA-256!
   - If `R0/R1/R2` is mathematically complete and unconditional for `[98,16]_4 d=61`, ALSO check whether `F4HermitianCodeBounds.lean` can certify those 3 Farkas vectors in pure-`Init` Lean (optional if quick & clean, otherwise keep Lean scope strictly to what builds & passes `leanchecker --fresh RC=0`!).
3. **Ship Verified PR to `Foundation-0/math0`:**
   - Stage clone strictly in `$HOME/.cache/pr_stage/math0_witt_golay_rank23` (NEVER `/tmp`!).
   - Create branch `feat/witt-golay-rank23-duality-cert` and study directory `studies/witt-golay-rank23-duality-cert/` containing:
     - Clean `lakefile.toml`, `lean-toolchain`, `Strike06Core/`, `WittGolay/`, root `.lean` module(s)
     - `verify_witt_golay_rank23.py` (3x R4 zero-float) + `trichotomy_certs.json` (if audited & clean)
     - `README.md` (honest Law-4 novelty tags, exact theorem statements, `apros` prose!)
     - `SHA256SUMS` covering every non-`SHA256SUMS` file in the study dir.
   - Read `$HOME/.agents/skills/apros/SKILL.md` and run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` on `README.md` AND staged PR body (`0/0` PASS; ZERO em dashes, ZERO `@`-mentions, ZERO internal IDs like `Strike 6`/`Opus`/`OPUS-*`/`LPI-*`/`SOP-*`/`Door *`/`META-*`/`READY-*`, ZERO `/home/<user>` paths, ZERO model/vendor/CLI names; end PR body with `Posted via an automated research workflow on behalf of ahrazzle.`).
   - Push branch and open PR on `Foundation-0/math0`.
   - Fresh-clone verify the pushed commit in `$HOME/.cache/pr_stage/math0_witt_golay_rank23_verify`: `sha256sum -c SHA256SUMS`, 3x R4 parity, locked `lake build` + `leanchecker --fresh RC=0`, `#print axioms`.
   - Re-fetch live PR body via `gh pr view <NUM> -R Foundation-0/math0 --json body --jq .body` and run `verify_apros_gate.py --dupes --strict` (`0/0` PASS).
   - Delete both staging dirs cleanly!
4. **Receipt:**
   - Write a concise receipt (<= 60 lines) to:
     `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike06_witt_golay_f4_lean/MATH0_OPUS_S06_PR_RECEIPT.md`
     with live PR URL, commit SHA, exact Lean theorem count, `leanchecker --fresh` status, 3x R4 SHA-256, honest verdict on `[98,16]_4 d=61` trichotomy (`UNCONDITIONAL` vs `CONDITIONAL`), and `apros` `0/0` confirmation.
