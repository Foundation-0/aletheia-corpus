# Brief: `spec-modal-day2` — Frugal Live Modal `H100` Day-2 `R_lex` + `OfflineGRPO` + `P4` LoRA + `Riccati K=2` REPL Run on `Foundation-0/wc-spec`

## Mandate
`spec-synth-v2` landed Day-2 `P3` (`PrefixHoistCache`), `P4` (`gauge_whitened_lora.py`: `W_white` + `L15` Henrici + POST-NS Double-GS QR + `Weft` clamp), and `P5` (live Lean 4.36.0 `R_lex` + server-free `OfflineGRPO` + `Riccati K=2` halt) in **`Foundation-0/wc-spec`** (`main@203c16b1f5c6`, `isPrivate == true`).
On Day-1 (`$0.83`), 70 steps of `0`-leak `ground0` SFT on `google/gemma-4-E4B-it` eliminated syntax/cheat errors (`sorry 4->0`, `Mathlib 46->0`, `prose 199->0`, `omega 0->86`) leaving `479` compile errors (`pass@4=1/120`).
Now run a **frugal live Modal `1x H100 80GB` Day-2 `OfflineGRPO` + `P4` + `Riccati K=2` REPL experiment** (`<= $4.00` strict spend cap, reusing the warm persistent `wc-spec-hf-uv-cache` Modal Volume + `halo:hopper-1.3.0`!) to convert those compile errors into verified Lean 4.36.0 passes!

## Load Profiles First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.

## Strict Rules & Cost Guardrails
- **0 Local GPU (`CUDA_VISIBLE_DEVICES=""` locally!)**, `PYTHONDONTWRITEBYTECODE=1`.
- **Frugal Modal Cap (`mlabs` profile, `[REDACTED_SECRET:unix_home_path]/.local/bin/modal`):**
  - Strictly **`<= $4.00`** total spend (`<= 2` GPU container runs max, hard container timeout `<= 1800s` per run!).
  - Reuse existing persistent `modal.Volume` `wc-spec-hf-uv-cache` (`/wc_cache` — already holds `google/gemma-4-E4B-it` + `halo:hopper-1.3.0` + Lean 4.36.0 setup!). Remember Day-1 fix: `Gemma4AudioModel` SDPA (`text=sdpa, audio=eager`) and `BOS=2` guard!
- **ZERO Contamination / Anti-Cheat:**
  - Train rollouts strictly on the `0`-leak `ground0` train split (`0` AST & `0` 13-gram overlap vs the `120`-task held-out eval benchmark!).
  - Score EVERY rollout & EVERY eval proof LIVE with Lean 4.36.0 + `R1–R5` anti-reward-hacking (`0.0%` false-pass on `sorryAx`/`Classical.choice`/`native_decide`/axiom smuggling).
- **Verify `isPrivate == true`** on `Foundation-0/wc-spec`; standalone `git push` & `gh` commands; `0` internal IDs, `0` `/home/` leaks, `0` secrets, `WEIGHTS=0` (save LoRA checkpoints ONLY on the Modal persistent volume `/wc_cache`, NEVER commit weights to git!).

## Exact Day-2 Modal Pipeline (Single Bundled `1x H100` Run + At Most 1 Fix Retry)
1. **Inspect `$HOME/Projects/wc-spec`** (`main@203c16b1f5c6`, existing Day-1 Modal runner, `src/wc_spec/{r_lex_oracle,offline_grpo,riccati_halt,gauge_whitened_lora,prefix_hoist_cache}.py`, `scratch/WC_SPEC_MODAL_DAY1_RECEIPT.md`).
2. **Stage-1 Warm SFT → Stage-2 Live Rollout + `R_lex` Lean 4.36.0 Scoring → Server-Free `OfflineGRPO` + `P4` LoRA:**
   - Reuse Day-1 SFT LoRA adapter on `/wc_cache` (or run quick warm `BOS=2`-guarded SFT if not persisted on `/wc_cache`, saving checkpoint to `/wc_cache`!).
   - Sample `G=8` rollouts on a stratified `ground0` train batch (batched generation, fast!), score every rollout LIVE with Lean 4.36.0 `R_lex` (`[0.05, 0.20]` partial compile/tactic tie-break `< 1.0` verified proof, `R1–R5` enforced!), and build the server-free `OfflineGRPO` group-advantage dataset (dropping degenerate all-same-reward groups!).
   - Run Stage-2 **`OfflineGRPO` + `P4` Gauge-Whitened Tangent-Nullspace LoRA (`W_white` + POST-NS Double-GS QR + `Weft` RMSNorm radial clamp)** on H100 (measure `tok/s`, VRAM, loss/advantage trajectory, QR orth error, and `P3` `PrefixHoistCache` live H100 `Δ=0` & speedup check!).
3. **Live Held-Out `120`-Task Lean 4.36.0 Eval (`seeds [42,1337,2026]`, T1–T4):**
   - Evaluate Post-`OfflineGRPO` (`pass@1`, `pass@4` single-turn) AND **multi-turn Lean 4.36.0 REPL (`K=2` with `Riccati < phi^-1` adaptive halt)** feeding real Lean compiler diagnostics back to the model!
   - Log full behavioral breakdown (`sorry`, `decl`, `Mathlib`, `prose`, `omega`, compile error categories, exact `pass@1`/`pass@4`/`pass@K=2_REPL` by tier `T1..T4`, `0` forbidden axioms, exact `R5` check)!
4. **Update Repo, Gates, & Issues:**
   - Save clean Modal Day-2 runner & JSON benchmark results (`WEIGHTS=0`, `<100 KB`) in `$HOME/Projects/wc-spec`, run `3x -I -B` local tests + `scripts/check_submission_readiness.py` + `aletheia audit-check "$HOME/Projects/wc-spec" --safety-scan --include-host-hygiene` (`0` findings!).
   - Commit cleanly and push to `Foundation-0/wc-spec` `main` (standalone `git push`), post full Day-2 live `OfflineGRPO` + `Riccati K=2` REPL results + exact cost on `Foundation-0/wc-spec#3` (standalone `gh issue comment`).
5. **Write Receipt & Clean Handoff (`SOP-17`):**
   - Write `$HOME/Projects/expedition/scratch/WC_SPEC_MODAL_DAY2_RECEIPT.md` (commit SHA, timing, exact `$` cost, `pass@1`/`pass@4`/`K=2 REPL` by tier `T1..T4`, `P3`/`P4`/`P5` live H100 metrics, Issue `#3` URL, `sha256sum`) and append 1 concise line to `verification/AUDIT_LOG.md`.
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with commit SHA, exact `pass@1`/`pass@4`/`REPL` delta vs Day-1, `P3/P4/P5` live metrics, cost, Issue `#3` URL, and receipt path + SHA-256, then call `swarm_wait` in the same final turn!
