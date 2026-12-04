# Mission: Blinded External CLI R1 Audit of `EXP-HIST0RIA-AB-FUSION` (`studies/hist0ria_ab_fusion/`)

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (bounded read `<=120L`).
Run an independent, adversarial, blinded R1 audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/hist0ria_ab_fusion/` via **`scripts/ext_worker_run.py`** using **`hermes`** (`tencent/hy4`, flat-rate Tier-1 sub, `$0` cloud credits; fallback `qwen` `qwen4-max` or `vibe` `mistral-large-4-0` if `hermes` fails; **ZERO Claude**).

## Exact Procedure (`SOP-11` Clean-Prompt & Snapshot Discipline)
1. Stage an isolated read-only snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hist0ria_ab_audit/r1/` (exclude `.lake` build cache if huge, or include `.lean`/`lakefile.toml`/`lean-toolchain`/`*.py`/`*.json`/`*.md`/`SHA256SUMS` cleanly; `chmod -R u+w` any prior `r0` before replacing).
2. Construct a **100% clean, neutral adversarial audit prompt** (ZERO model/vendor/tier/CLI names, ZERO internal coordination history, ZERO hints to pass!):
   - Instruct the external auditor to inspect ALL files in the snapshot (`lean/Hist0riaAB/*.lean`, `lean/Hist0riaAB/VerifyAxioms.lean`, `lean/lakefile.toml`, `verify_hist0ria_ab.py`, `test_hist0ria_ab.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `HIST0RIA_PR_REVIEW_PATCHES.md`, `AB_HISTORICAL_EXCAVATION_PROTOCOL.md`, `SHA256SUMS`).
   - Specifically hunt for:
     - **Lean 4 soundness / vacuity / tautologies:** Are any of the `131` public theorems vacuous, definitional tautologies (`x = x`), weakened hypotheses, hidden `Classical.choice` / `sorry` / `native_decide` / `grind` / `set_option`, or mismatched against the actual historical/mathematical claims (Nine Chapters 9.16 `t*=2-sqrt(2)` & `(n+1)(r+1)^2=2n`, Liu Hui / al-Kashi `k=13` / Seki-Aitken / Tusi cubic, Bamana `RM(1,4)` = Post `A_1` ↔ `FWHT_16` / `bent_4` spectral duality, Hipparchus `s(9)=103,049` & Law 2b Liu Hui rescue vs Shen Kuo `52` refusal)?
     - **Python verifier (`verify_hist0ria_ab.py`) rigor:** Any AST/float/bare-assert leaks, fail-open `.get()`, tautological R5 controls, bypassed `VerifyAxioms.lean` / `leanchecker` parsing, weak `STAGE1_VERDICT.json` rederivation, or `--static-lean` claiming live status?
     - **Documentation & PR patches accuracy:** Are `STAGE1_REPORT.md`, `HIST0RIA_PR_REVIEW_PATCHES.md`, and `AB_HISTORICAL_EXCAVATION_PROTOCOL.md` completely truthful, free of host paths/leaks/overclaims?
   - Require exact verdict line (`PASS` or `FAIL`) with strict `P0 | P1 | P2` counts and concrete file:line evidence for every finding.
3. Run via `scripts/ext_worker_run.py` (fail-closed `rc=2`, `PYTHONDONTWRITEBYTECODE=1`).
4. Write the full verbatim audit report (with header noting audited SHA-256, auditor CLI/model, command receipt, and P0/P1/P2 summary) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HIST0RIA_AB_R1.md`.
5. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hist0ria_ab_audit/r1/` (`chmod -R u+w` + delete + `rmdir`) post-verdict per SOP-11.

## Hard Rules
- **DO NOT edit** anything inside `studies/hist0ria_ab_fusion/` or `verification/AUDIT_LOG.md`.
- Keep `@council-router` context `<200K` (`rg -n`, `<=120L` slices).
- Zero GPU / zero cloud spend.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, auditor CLI/model, verdict `PASS`/`FAIL`, `P0|P1|P2` counts, and top findings if any) AND `swarm_wait` in the same turn.
