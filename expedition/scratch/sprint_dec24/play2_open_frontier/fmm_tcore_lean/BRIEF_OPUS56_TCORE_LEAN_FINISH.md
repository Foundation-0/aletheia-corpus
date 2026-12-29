# Resume & Finalize `TcoreRank` (`Init`-Only Lean 4.37.1 Formalization)

Your previous run built 100% of the Lean source in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/deliverable/` (`Basic.lean`, `Data.lean`, `Model.lean`, `Field.lean`, `SNF.lean`, `Witness.lean`, `Lower.lean`, `TcoreRank.lean`, `1,036` lines, ZERO `sorry`) and hit timeout right after replacing `List.getD` with choice-free `lget` in `TcoreRank/Lower.lean`.

**DO NOT restart exploration in `work/`.** Your sole mission (should take ~5–10 minutes) is to finish compiling, purge all `Classical.choice` taint, run full kernel + `leanchecker --fresh` verification, write clean `README.md` + `SHA256SUMS`, and write the final report.

## Exact Steps
1. **Verify Build & Zero `Classical.choice`:**
   - Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/deliverable/`.
   - Remove the temporary scratch `Taint.lean` (or move it out of `deliverable/` once done) and create a clean `AxiomAudit.lean` that imports `TcoreRank` and mechanically sweeps EVERY constant in namespace `TcoreRank` using `Lean.collectAxioms`, asserting:
     - ZERO `sorryAx`, ZERO `Classical.choice`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms — ONLY `propext` and `Quot.sound` (or empty `[]`)!
   - If any declaration still depends on `Classical.choice` (e.g., another `List.getD` or `Decidable` instance), replace it cleanly so the ENTIRE `TcoreRank` namespace is 100% choice-free.
   - Add a clean headline summary theorem in `TcoreRank.lean` (or `TcoreRank/Summary.lean` imported by `TcoreRank.lean`) bundling the exact verified bounds:
     - `T444_split` (`T444 = TA + TB`)
     - `snf_rank_equiv_int` & `snf_dyadic_equiv` (`TB ≅ Tcore` over `ℤ`, `𝔽₂`, and `ℤ[1/2]`)
     - `tcore_dyadic_rank_le_16` & `tb_dyadic_rank_le_16` (`R_{ℤ[1/2]} ≤ 16`, with `dyadic16_odd`)
     - `tcore_int_rank_le_17`, `tb_int_rank_le_17`, `tcore_f2_rank_le_17`, `fmm444_int_rank_le_49`
     - `coreBin_rank_ge_14`, `tcore_f2_rank_ge_14`, `tcore_int_rank_ge_14`, `tb_f2_rank_ge_14`, `tb_int_rank_ge_14`
2. **Full Guarded Clean Build & `leanchecker --fresh`:**
   - Wrap ALL Lean builds/checks via:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --wait-seconds 600 --timeout-seconds 900 -- bash -lc 'cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/deliverable && lake build --wfail && lake env lean AxiomAudit.lean && lake env "$HOME/.local/bin/leanchecker" --fresh TcoreRank'`
   - Confirm `BUILD_RC=0`, `AUDIT_RC=0`, `LEANCHECKER_RC=0`, ZERO warnings, ZERO `sorry`, ZERO `native_decide`, ZERO `Classical.choice`.
3. **Honest Law-4 Documentation & `apros` Gate:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/deliverable/README.md` with exact honest scope:
     - State clearly what is unconditionally proved in `Init`-only Lean 4.37.1 (`T444 = TA + TB`, exact SNF rank equivalence `TB ≅ Tcore`, `R_{ℤ[1/2]}(Tcore) ≤ 16` with genuinely odd dyadic factors, `R_ℤ(Tcore) ≤ 17`, `R_{𝔽₂}(Tcore) ≤ 17`, `R_ℤ(T444) ≤ 49`, and the unconditional pure-algebraic binary/integral lower bound `14 ≤ R_{𝔽₂}(Tcore) ≤ R_ℤ(Tcore)` via the 7-slice rank-8 3-plane `span{3, 20, 165}` where `7 · 8 ≤ 4 k`).
     - State explicitly and honestly why `14` is the exact algebraic slice-rank boundary (documenting the single-mode LP/subspace ceiling found during formalization) and note that closing `15, 16` to exact `R_{𝔽₂}(Tcore) = 17` belongs to the companion exact SAT/Z3 refutation in the parent study (`studies/fmm-444-remainder-rank17/`), NOT this Lean kernel proof.
     - ZERO em dashes, ZERO internal IDs (`Track S*`, `LPI-*`, `SOP-*`, `EXP-*`, `PLAY*`, `OPUS`, `ASTRA`, `CLAUDE`), ZERO `/home/` host paths.
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/deliverable/README.md` returns **`0` failures, `0` warnings**.
4. **Checksum Seal & Report:**
   - Remove `.lake/` ONLY? NO — keep `.lake/` in `deliverable/` for fast audit, just EXCLUDE `.lake/` and `SHA256SUMS` when generating `deliverable/SHA256SUMS` (`LC_ALL=C` sorted), and verify `sha256sum -c SHA256SUMS` = 100% OK.
   - Write concise report (`<= 45` lines) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_lean/OPUS56_PLAY2_TCORE_LEAN_REPORT.md` with exact theorem/declaration counts, axiom sweep summary, `lake build --wfail` + `leanchecker --fresh` timings/RC, `apros` 0/0, `SHA256SUMS` count, and honest scope note (`14 ≤ R_{𝔽₂} ≤ 17` purely algebraic in Lean + `R_{ℤ[1/2]} ≤ 16`).
