# Brief: Blinded R2 Multi-Architecture External Verification (`SOP-11` / `SOP-11b`) — Wave A (`wc-opti@b13265b3` & `wc-spec@99f48450`)

## Mission
Run a strict **blinded multi-architecture external R2 audit (`SOP-11`)** of the R2-hardened Wave A commits:
- `Foundation-0/wc-opti`: `main @ b13265b3759143f60bcbc73ab6535d618c713a4a`
- `Foundation-0/wc-spec`: `main @ 99f4845030afe5c004c1653b4433149040ac3c5e`
Verifying closure of ALL `2/2 P0` and `11/11 P1` findings from `verification/reports/AUDIT_WAVE_A_DEC04.md` (see `$HOME/Projects/expedition/scratch/WAVE_A_PRIV_R2_FIX_RECEIPT.md`) to issue `[BLINDED PASS]` (or report any residual `P0`/`P1`).

## Hard Guardrails (`SOP-11` + `H4` + `SOP-20`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`!
- **STRICTLY READ-ONLY ON REPOS (`0` edits, `0` pushes).**
- **HARD `H4` NO-CLAUDE RULE:** ZERO Claude (`claude`, Anthropic, hosted, or aggregators)!
- **External CLI Routing (2–3 non-Gemini architectures, `$0` flat-rate, fail-closed `rc=2` `scripts/ext_worker_run.py`):**
  1. `vibe` CLI (`$HOME/.local/bin/vibe`, `mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `qwen` CLI (`qwen4-max`, `<=500L` slices, `--max-session-turns 36..48 --max-wall-time 600..900s`)
  3. `hermes` CLI (`tencent/hy4`) if needed as tie-breaker / 3rd verifier.
- **CLEAN-PROMPT & SNAPSHOT DISCIPLINE:**
  - Create ONE isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/wave_a_r2_audit/` with the changed/added Wave A files from `wc-opti` & `wc-spec` (`chmod -R a-w` during audit; `chmod -R u+w` + delete + `rmdir` cleanly AFTER verdict!).
  - **ZERO model/vendor/tier/CLI names inside audit prompts!**
- **Verify Closure of ALL R1 P0/P1s:**
  - `P0-1`: `--live-lean --self-test` executes BOTH self-test AND live Lean (`leanchecker --fresh RC=0`).
  - `P0-2`: Zero-peeking primary-only selection (`0..4` -> `3_InitPrePTQ_KN`) + fresh blind `20..24` (`0.4917×`, `2.03×` vs `S0`) + honest `SharedMoE NoKN` vs `PostTrain-KN` attribution.
  - `P1 (11/11)`: deep verifiers (`70` R5 controls), non-tautological Gate-0 + `NaN`/`Q<-60`/`int64` + portable `L20`, decoupled `beta=0.55` Mod-5 + Wilson-Hilferty `z_chi2` + Snitz buckets, bio ablations/wild parity, spec-only Airlock & CPU-oracle Gate-0, `7/7` `SHA256SUMS`, `0` host paths/leaks/pycache/.lake.
- **Deliverable & Handoff:**
  - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_A_R2_DEC04.md` + run `audit-check --safety-scan --include-host-hygiene` (`PASS`) + confirm snapshot deleted.
  - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report path, SHA-256, auditor count, and exact R2 verdict (`PASS` or residual `P0`/`P1`), then call `swarm_wait`.
