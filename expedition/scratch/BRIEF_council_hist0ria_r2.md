# Mission: Cross-Architecture Blinded External CLI R2 Audit of `EXP-HIST0RIA-AB-FUSION` (`studies/hist0ria_ab_fusion/`)

Load `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (bounded read `<=120L`).
R1 was run by `hermes (tencent/hy4)` (`FAIL P0=0 | P1=3 | P2=4`), and all `7/7` findings have been fixed (`SHA256SUMS=967d5506abb9c8d5ca2e4f74cdb53151559a9eba1261873b9b0d64652f920725`).
Run an independent **cross-architecture blinded R2 audit** via **`scripts/ext_worker_run.py`** using **`qwen`** (`qwen4-max`, `--max-session-turns 40 --max-wall-time 1200`; fallback `vibe` `mistral-large-4-0` if `qwen` fails; **ZERO Claude**, flat-rate Tier-1 sub, `$0` cloud credits).

## Exact Procedure (`SOP-11` Clean-Prompt & Snapshot Discipline)
1. Stage a fresh isolated read-only snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hist0ria_ab_audit/r2/` (`chmod -R u+w` any prior dir first; exclude `.lake/build` binary cache, include ALL `.lean`, `lakefile.toml`, `lean-toolchain`, `*.py`, `*.json`, `*.md`, `SHA256SUMS`).
2. Construct a **100% clean, neutral, blinded adversarial audit prompt** (ZERO model/vendor/tier/CLI names, ZERO mention of R1 or prior fixes, ZERO hints to pass!):
   - Instruct the auditor to read ALL snapshot files in `<=500L` slices (`qwen` truncation discipline!) and independently verify:
     - All `131` public Pure-`Init` Lean `4.36.0` theorems (`IntRingNorm`, `NineChaptersQ2`, `PolygonAcceleration`, `BamanaWalshDuality`, `HipparchusLaw2b`), `Hist0riaAB.lean`, `VerifyAxioms.lean`, `lakefile.toml` for soundness, non-vacuity, zero Choice/Quot/sorry/native_decide/grind/opaque/metaprogramming bypasses.
     - `verify_hist0ria_ab.py` & `test_hist0ria_ab.py`: static Lean scanner, `lakefile.toml` whitelist, `FullEnvAudit` accounting, single-pass `#print axioms` + empty-stderr validation, nested/char/raw/interp Lean lexer, dynamic kill gates `KG1..KG6`, `20` R5 negative controls, strict JSON/subprocess/IO guard wrapping, zero floats/bare asserts.
     - `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `HIST0RIA_PR_REVIEW_PATCHES.md`, `AB_HISTORICAL_EXCAVATION_PROTOCOL.md`, `SHA256SUMS` for truthfulness, exact parity, and zero leaks.
   - Require explicit `VERDICT: PASS` or `VERDICT: FAIL` with `P0 | P1 | P2` counts and file:line evidence.
3. Also independently run host verification gates (`cold lake build`, `VerifyAxioms -DwarningAsError`, `leanchecker --fresh`, `3x -I`, `mutate --guards require`, `audit-check --lean-audit --safety-scan --strict-ancestors`, `sha256sum -c SHA256SUMS`) and record exact receipts.
4. Write the full verbatim R2 report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HIST0RIA_AB_R2.md`.
5. Delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hist0ria_ab_audit/r2/` and `rmdir` parent post-verdict per SOP-11.

## Hard Rules
- **DO NOT edit** anything in `studies/hist0ria_ab_fusion/` or `verification/AUDIT_LOG.md`.
- Keep `@council-router` context `<200K`.
- Zero GPU / zero cloud spend.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, report path + `sha256sum`, auditor CLI/model, verdict `PASS`/`FAIL`, `P0|P1|P2` counts, host gate status, and top findings if any) AND `swarm_wait` in the same turn.
