# Brief: `spec-synth-v2` — Populate `Foundation-0/wc-spec` with `HALO ⊗ SiliStack ⊗ WSP` Day-2 `P3/P4/P5` Synthesis + Simulated Submission

## Mandate
The team is collaborating directly in **`Foundation-0/wc-spec`** (`isPrivate == true`, local clone `$HOME/Projects/wc-spec`, currently `main@ea81084b0f07`) as our live experimentation, planning, and **simulated official submission** repo (ready for a clean 1:1 branch port onto `<lead>/halo-private` once final team submission ownership is locked).
Implement the Day-2 **`P3 + P4 + P5`** post-training synthesis operators from `$HOME/Projects/expedition/scratch/HALO_SILISTACK_SYNTHESIS.md`, add exact `halo@competition` simulated submission templates from `$HOME/Projects/expedition/scratch/HALO_SETUP_RECEIPT.md`, verify everything CPU-side including **live Lean 4.36.0** `R_lex` + anti-cheat tests, push to `Foundation-0/wc-spec` `main`, and post crisp collaborator updates on Issues `#1`, `#2`, and `#3`!

## Load Profiles First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.

## Strict Rules
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`. Do NOT touch local GPU or run Modal cloud GPU in this pass (CPU + live Lean 4.36.0 + PyTorch CPU unit/parity verification only, preparing cleanly for Day-2 Modal H100/H200 `OfflineGRPO` run & Nebius trace gen!).
- **Verify `isPrivate == true`** on `Foundation-0/wc-spec` before pushing or commenting.
- **Standalone `git push` and `gh` commands** (no `&&`/`;`/`||`/`$(...)`).
- **Keep every module crisp (`<=150 LoC`/module where practical)**, zero weights (`WEIGHTS=0`), zero internal IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `CS-*`, `AUDIT-*`, `[REDACTED_EXCLUDED:peer_doc]`), zero `/home/` paths, zero secrets!

## Exact Deliverables in `$HOME/Projects/wc-spec`
1. **Team Collaboration & Planning Docs (`docs/SYNTHESIS_ROADMAP.md`):**
   - Synthesize `$HOME/Projects/expedition/scratch/HALO_SILISTACK_SYNTHESIS.md` + Day-1 `$0.83` Modal H100 behavioral phase shift (`sorry 4->0`, `Mathlib 46->0`, `prose 199->0`, `omega 0->86`, `479` compile errs → live Lean-compiler `R_lex` OfflineGRPO + REPL!) into a clear collaborator doc:
     - `P3` (`NodeTable` GRPO + `PrefixHoistCache` frozen `L0..5/9`), `P4` (Gauge-Whitened Tangent-Nullspace LoRA inside `halo launch`), `P5` (Lexicographic Lean 4.36 `R_lex` + server-free AWS `OfflineGRPO` + Riccati `< phi^-1` `K=2` halt), exact `NO_FORCED_BRIDGE` walls (Muon pre-NS BF16 DGS leak, standalone non-Halo WSP, etc.), and collaborator harness onboarding checklist.
2. **Simulated Official Submission Scaffold (`simulated_submission/`):**
   - Exact `whitecircle/halo@competition` (`base_commit=2e91de0e3aab1387d608845ecc3ec119c7924775`) `schema=1` templates (`submission_ft_lean.yaml`, `SUBMISSION_TEMPLATE.md`) matching `HALO_SETUP_RECEIPT.md` exact schema keys + AWS Top-5 3-seed retrain checklist (`0` `pip` installs, `<30m` setup, server-free `OfflineGRPO`, `final_review: false` until final public push).
   - Clean `scripts/check_submission_readiness.py` verifying `<10 MB/file`, `<100 MB` diff budget, `0` new `pip` installs, exact `schema=1` YAML keys, and `0` forbidden patterns.
3. **Real Day-2 Modular Synthesis Code + Live Lean 4.36.0 & CPU Parity Tests:**
   - **`P5a` (`src/wc_spec/r_lex_oracle.py`):** Lexicographic Lean 4.36.0 `R_lex` reward strictly enforcing `[0.05, 0.20]` partial compile/tactic tie-break `< 1.0` full kernel-verified proof, integrating our `R1–R5` anti-reward-hacking oracle (`14/14` attacks caught = `0.0%` reward, `0` forbidden axioms!) + `ProtectedTokenEntropy` penalty! Verify LIVE against Lean 4.36.0 (`14/14` attacks -> `0.0`, valid ref proofs -> `1.0`, partial errors strictly in `[0.05, 0.20]`)!
   - **`P5b` (`src/wc_spec/offline_grpo.py` + `src/wc_spec/riccati_halt.py`):** Server-free AWS-safe `OfflineGRPO` rollout-pack & group-normalized advantage builder (zero live reward server required during AWS 3-seed retrain, consuming pre-verified `R_lex` traces!) + **Riccati (`< phi^-1`) `K=2` adaptive halting** controller for multi-turn Lean REPL verification!
   - **`P4` (`src/wc_spec/gauge_whitened_lora.py`):** **Gauge-Whitened Tangent-Nullspace LoRA** (`W_white` whitening projection + `L15` Henrici conditioning + **POST-Newton-Schulz Double-GS QR** — explicitly fixing the pre-NS BF16 DGS leak! — + `Weft` RMSNorm radial clamp) designed as a drop-in PyTorch hook/step inside `halo launch`, verified on CPU with orthogonality error `< 1e-6`, radial clamp exactness, and finite-gradient checks!
   - **`P3` (`src/wc_spec/prefix_hoist_cache.py`):** `ft`-only **`PrefixHoistCache`** caching frozen early-layer (`L0..5/9`) prefix states across `G`-sample GRPO rollouts with exact `Δ=0` activation equivalence vs uncached forward + clean interface to `wc-opti`'s `grpo_tree_plan`!
4. **Verification Gates (`3x -I -B` + Live Lean 4.36.0 + Hygiene):**
   - Extend/add `tests/test_spec_synth_v2.py` testing `P3`, `P4`, `P5a` (LIVE Lean 4.36.0 + `14/14` anti-cheat), `P5b`, and `check_submission_readiness.py` alongside existing `tests/test_spec_v1.py`.
   - Run `3x -I -B` (and `-O`, `-W error`) across ALL tests (deterministic bit-identical PASS!).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-spec" --safety-scan --include-host-hygiene` (MUST PASS `0` findings!).
5. **Push & Collaborator Issue Updates:**
   - Commit cleanly and push to `Foundation-0/wc-spec` `main` (standalone `git push`).
   - Post concise collaborator updates on `Foundation-0/wc-spec#1` (Synthesis Roadmap + Simulated Submission), `Foundation-0/wc-spec#2` (Live Lean 4.36.0 `R_lex` + `LeanHarnessAdapter` integration), and `Foundation-0/wc-spec#3` (Day-2 `P3/P4/P5` ready for Modal H100/H200 `OfflineGRPO` + Nebius synthetic trace pipeline) using standalone `gh issue comment`.
6. **Write Receipt & Clean Handoff (`SOP-17`):**
   - Write `$HOME/Projects/expedition/scratch/WC_SPEC_SYNTH_V2_RECEIPT.md` (commit SHA, live Lean 4.36.0 `R_lex` + anti-cheat counts, `P3/P4/P5` parity metrics, Issue URLs, `audit-check` PASS, `sha256sum`) and append 1 concise line to `verification/AUDIT_LOG.md`.
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with commit SHA, key `P3/P4/P5` numbers, Issue URLs, and receipt path + SHA-256, then call `swarm_wait` in the same final turn!
