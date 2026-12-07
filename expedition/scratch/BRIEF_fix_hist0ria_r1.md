# Mission: Close ALL `7/7` R1 Audit Findings (`P1=3, P2=4`) in `EXP-HIST0RIA-AB-FUSION`

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (bounded read `<=120L`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HIST0RIA_AB_R1.md` (`170L`, read in two bounded `<=100L` slices) and close **EVERY SINGLE ONE** of the `3` P1 + `4` P2 findings in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/hist0ria_ab_fusion/` cleanly and non-vacuously!

## Findings to Close 100% (Verify Exact Details in `AUDIT_HIST0RIA_AB_R1.md`)
1. **P1-1 (Static Lean & `lakefile.toml` Scan):**
   - Include `Hist0riaAB.lean` (and ALL `.lean` files under `lean/`, transitive local imports) in the static scanner.
   - Enforce bans on `opaque`, `Classical.choice`, `Quot.sound`, `propext`, `Lean.ofReduceBool`, `Lean.reduceBool`, `#eval`, `set_option`, `import Lean*`, `unsafe`, `elab`, `syntax`, `run_cmd`, `addDecl`, `attribute`, `instance`, `export`, etc. (outside legitimate `VerifyAxioms.lean` / `FullEnvAudit` scoped allowlist — NEVER blind-skip `VerifyAxioms.lean` either: validate its exact expected structure!).
   - Whitelist `lakefile.toml` strictly (dict-typed, zero arbitrary `[[lean_exe]]` smuggling, `len(packages) == 0`).
2. **P1-2 (`FullEnvAudit` Strict Accounting):**
   - Fix `FullEnvAudit` so `Quot.sound` is NOT whitelisted in `bad` (or fail-closed unless `fe_quot == 0`), AND make `validate_live_lean_outputs` strictly enforce `fe_quot == 0`, `fe_choice == 0`, `fe_bad_other == 0`, exact `fe_total == fe_zero + fe_propext` (`fe_pub + fe_priv == fe_total`), and exact non-zero counts matching the live `131` public theorems!
3. **P1-3 (`validate_live_lean_outputs` Dup-Key, Keyset & `stderr` Checks):**
   - Never let `PRINT_AXIOMS_NONE_RE` overwrite a prior `LIST_RE` entry!
   - Reject duplicate theorem keys in `#print axioms` output, enforce exact `set(observed_theorems) == set(expected_131_theorems)` with `[]` axioms for every single one, AND fail closed if `stderr.strip() != ""` (or any unexpected warning/output line).
4. **P2-1 (Nested/String/Char-Aware Lean Lexer):**
   - Harden comment/string/char stripping to handle `'...'` (incl. `'\''`), `r"..."`/`r#"..."#`, `s!"{...}"` / `ident!"{...}"`, and nested `/- ... -/` cleanly (per AGENTS.md Rule 11).
5. **P2-2 (Zero Hardcoded Kill-Gates `KG1–4`):**
   - Compute every kill-gate boolean dynamically from actual verified oracle results (zero hardcoded `True`!).
6. **P2-3 (Strict JSON / Subprocess Guard Wrapping):**
   - Enforce strict JSON parsing (`object_pairs_hook` dup-key rejection, `allow_nan=False`, `type(x) is int`, wrap `KeyError`/`TypeError`/`AttributeError`/`TimeoutExpired`/`SubprocessError`).
7. **P2-4 (`STAGE1_REPORT.md:22` Phrasing):**
   - Fix splitter/report wording accurately so every prose sentence matches exact verified code & receipts.

## Mandatory R5 Controls & Full Re-Verification
- Add dedicated **R5 negative controls** inside `verify_hist0ria_ab.py` & `test_hist0ria_ab.py` proving that every newly closed P1/P2 catch fails closed (e.g., forged duplicate `#print axioms` line, non-empty `stderr`, non-zero `fe_quot`, smuggled `opaque`/`#eval` in `Hist0riaAB.lean`, smuggled `[[lean_exe]]` in `lakefile.toml`).
- Re-run cold:
  - `lake build` + `VerifyAxioms -DwarningAsError` + `lake env leanchecker --fresh Hist0riaAB/VerifyAxioms` (`RC=0`)
  - `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `--check`, `--test`, `--static-lean`, `test_hist0ria_ab.py` (bit-identical output)
  - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate --guards require` (`100.0%`, `0` survivors!)
  - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/hist0ria_ab_fusion --lean-audit --safety-scan --strict-ancestors` (`PASS`, `0` findings!)
- Regenerate `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` `OK`).

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, `7/7` closure status, Lean/FullEnvAudit/`leanchecker RC`, mutate kill rate, `3x -I` + `audit-check` status, `SHA256SUMS` hash) AND `swarm_wait` in the same turn.
