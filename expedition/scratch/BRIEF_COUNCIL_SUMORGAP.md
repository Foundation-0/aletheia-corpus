# Brief: Blinded 2-Arch H4 Audit — `EXP-DEC05-MATH-1` (`|P|+|Q|=154 < 157` `SumOrGap.lean` + `UlasStern18.lean`, `331/331` Pure-`Init` Lean `4.36.0`) (`council-sumorgap`)

## Mission
Run an independent **2-architecture blinded external-CLI audit** (`SOP-11`, strict **H4 0-Claude**, `$0.00` spend, `<350 MiB` RAM) of `$HOME/Projects/expedition/studies/dec05-sum-or-gap-lean/` (`SumOrGap.lean` `204` thms + `UlasStern18.lean` `127` thms = `331/331` public thms, receipt `ASTRA_SUM_OR_GAP_LEAN_RECEIPT.md` `a5e8666a`), specifically scrutinizing the **`N1` tighter `|P|+|Q| = 154 < 157` (`forall prime q >= 154`)** Find et al. `arXiv:1304.0513` Q1 disproof claim and `UlasStern18` (`forall n >= 4`) for vacuity, hidden side-conditions, or axiom smuggling!

## Protocol (SOP-11, SOP-20, Strict H4 0-Claude)
1. **Clean Read-Only Snapshot (`$HOME/.cache/aletheia-snaps/sumorgap_audit/`):**
   - Copy ONLY source/manifest/script files (`.lean`, `.py`, `.json`, `lakefile.toml`, `lean-toolchain`, `STAGE1_REPORT.md` — ZERO `.lake/`, ZERO `.pyc`, ZERO host paths!) and `chmod -R a-w`.
   - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in external reviewer prompts!
2. **2-Architecture Independent External-CLI Panel via `scripts/ext_worker_run.py`:**
   - Reviewer 1: **`vibe`** (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Reviewer 2: **`hermes`** (`deepseek-v4.1-flash-1017`, skip `opencode-go` due to monthly 429)
   - Ask each reviewer to adversarially audit ONLY real P0/P1/P2 defects across:
     - **Statement fidelity of `SumOrGap.lean`:** Does the Lean formalization genuinely prove `rank_SUM(watsonB) = 5`, an exact valid 24-rectangle partition of `B ⊗ B` with `|P| = 89, |Q| = 65, |P|+|Q| = 154 < 157`, the `PG(2, q)` incidence / `cylinder_cut_lower_bound`, and the 3-layer DAG Q1 separation for all primes `q >= 154` (and exact `q = 157` gaps `99,228` & `2,461,548,996` -> `615,387,249`) without vacuous definitions, missing non-overlap/cover conditions, or tautological hypotheses?
     - **Statement fidelity of `UlasStern18.lean`:** Does it genuinely prove `forall n >= 4, B_{p_{18,n}}(-2/3) < B_{p_{18,n}}(-4/5)` (matching the exact Stern/Ulas polynomial definition!) and the sharp `n = 3` reversal?
     - **Axiom & Kernel Soundness + Python Verifiers:** Confirm `331/331` coverage in `VerifyAxioms.lean` (`0` `Classical.choice`/`sorryAx`/`Lean.ofReduceBool`/custom axioms), zero bare `assert`s, domain-valid R5 adversarial controls, clean-room integrity (`0` copied `lic=null` code).
3. **Independent Local Verification:**
   - Build & run live `lake build` (`0`w) + **`leanchecker --fresh`** on all `3/3` modules (`SumOrGap`, `UlasStern18`, `VerifyAxioms`), then clean `.lake/` back out so workspace matches original hygiene.
   - Run `3x python3 -I -B`, `-I -O -B`, `-I -B -W error` across all 3 zero-float Python scripts (`0` bare `assert`s, `0 B` stderr, `18/18` R5).
   - Run `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors`.
4. **Teardown & Report:**
   - Delete `$HOME/.cache/aletheia-snaps/sumorgap_audit/` (`SNAP_GONE=1`, `PYCACHE=0`).
   - Write report: `$HOME/Projects/expedition/verification/reports/AUDIT_ASTRA_SUM_OR_GAP_DEC05.md`
   - Write raw critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SUM_OR_GAP_CRITIQUES.md`
   - Tail-append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.

## Exit (SOP-17, SOP-20)
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, verdict `BLINDED_PASS` or `HOLD`, P0/P1/P2 counts, reviewer statuses, whether the `N1` `|P|+|Q|=154<157` witness survives blinded adversarial scrutiny, report path + `sha256`, `SNAP_GONE=1`) + `swarm_wait(since=<head>, mentions_only=True)`.
