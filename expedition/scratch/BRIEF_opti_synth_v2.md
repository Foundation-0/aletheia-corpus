# Brief: `opti-synth-v2` — Populate `Foundation-0/wc-opti` with `HALO ⊗ SiliStack` Day-2 `P1/P2/P3` Synthesis + Simulated Submission

## Mandate
The team is collaborating directly in **`Foundation-0/wc-opti`** (`isPrivate == true`, local clone `$HOME/Projects/wc-opti`, currently `main@9d77c37b3e39`) as our live experimentation, planning, and **simulated official submission** repo (ready for a clean 1:1 branch port onto `<lead>/halo-private` once final team submission ownership is locked).
Implement the Day-2 **`P1 + P2 + P3`** synthesis operators from `$HOME/Projects/expedition/scratch/HALO_SILISTACK_SYNTHESIS.md`, add exact `halo@competition` simulated submission templates from `$HOME/Projects/expedition/scratch/HALO_SETUP_RECEIPT.md`, verify everything CPU-side with bit-exact / `Δ=0` parity, push to `Foundation-0/wc-opti` `main`, and post crisp collaborator updates on Issues `#1` and `#2`!

## Load Profiles First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.

## Strict Rules
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`. Do NOT touch local GPU or run Modal cloud GPU in this pass (CPU + exact parity + Triton syntax/CPU-fallback verification only, preparing cleanly for Day-2 Modal GPU run!).
- **Verify `isPrivate == true`** on `Foundation-0/wc-opti` before pushing or commenting.
- **Standalone `git push` and `gh` commands** (no `&&`/`;`/`||`/`$(...)`).
- **Keep every module crisp (`<=150 LoC`/module where practical)**, zero weights (`WEIGHTS=0`), zero internal IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `CS-*`, `AUDIT-*`, `[REDACTED_EXCLUDED:peer_doc]`), zero `/home/` paths, zero secrets!

## Exact Deliverables in `$HOME/Projects/wc-opti`
1. **Team Collaboration & Planning Docs (`docs/SYNTHESIS_ROADMAP.md`):**
   - Synthesize `$HOME/Projects/expedition/scratch/HALO_SILISTACK_SYNTHESIS.md` + Day-1 live H200 waterfall (`3,062.9 tok/s`, `1.1153x`, `-17.0 GiB` VRAM, `-8.1%` J/step, `$1.42`) into a clear, actionable engineering doc for collaborators:
     - `P1` (`*-cpu16` 14 tracks), `P2` (2-Tier `FrozenBank` LIFO + Kirchhoff + tiled `AttnRes`/`MsgGate`), `P3` (`NodeTable` `tree_plan` GRPO bridge to `wc-spec`), exact `NO_FORCED_BRIDGE` walls (`sm_86`/AVX-512, `A_16`/FWHT parity, `opt-*` layer-freeze DQ `check_update`, etc.), and clear teammate ownership/experiment checklists.
2. **Simulated Official Submission Scaffold (`simulated_submission/`):**
   - Exact `whitecircle/halo@competition` (`base_commit=2e91de0e3aab1387d608845ecc3ec119c7924775`) `schema=1` templates (`submission_opt_gpu.yaml`, `submission_opt_cpu16.yaml`, `SUBMISSION_TEMPLATE.md`) matching `HALO_SETUP_RECEIPT.md` exact schema keys (quoted `extra.model` / `extra.reference_row`, `final_review: false` until final public push).
   - Clean `scripts/check_submission_readiness.py` verifying `<10 MB/file`, `<100 MB` diff budget, `0` new `pip` installs, exact `schema=1` YAML keys, and `0` forbidden patterns.
3. **Real Day-2 Modular Synthesis Code + Exact Parity Tests:**
   - **`P1` (`src/wc_opti/arrow_tok_pack.py`):** 1-pass `B=2048` inline-filtered Arrow `tokenize_dataset` (no mask/2nd-pass) + `silitok` + `pack_bfd_arrow` targeting ALL `14` `*-cpu16` tracks; benchmarked on CPU with bit-exact SHA parity vs reference baseline!
   - **`P2a` (`src/wc_opti/frozen_bank_v2.py`):** 2-Tier `FrozenBank` combining `0 B` LIFO recompute→backward reuse (`-33%` dequant ops) + `L6..17` `3x`-loop Kirchhoff cache (`-89%` dequant ops, budgeted strictly within the `-17.0 GiB` VRAM freed by `fused_head`) with exact `Δ=0` numerical parity!
   - **`P2b` (`src/wc_opti/tiled_attnres.py`):** Tiled Triton (with exact PyTorch CPU reference fallback) `AttnRes` / `MsgGate` breaking activation OOM `N*` with exact `Δfwd/Δbwd` parity!
   - **`P3` (`src/wc_opti/grpo_tree_plan.py`):** Depth-1 GRPO group-scoring schedule built on Halo's `NodeTable` `tree_plan` semantics (`2.4x` shared-prefix prompt compute cut across group size `G`), verified with exact shared-prefix vs naive expanded-batch logit equivalence (`max_abs_diff < 1e-5` FP32 / exact mask parity), ready to import in `wc-spec`!
   - Keep `lean/OptiEquiv.lean` intact and passing (`lake build` + `leanchecker --fresh` if Lean touched; otherwise verify untouched & passing).
4. **Verification Gates (`3x -I -B` + Hygiene):**
   - Extend/add `tests/test_opti_synth_v2.py` testing `P1`, `P2a`, `P2b`, `P3`, and `check_submission_readiness.py` alongside existing `tests/test_opti_v1.py`.
   - Run `3x -I -B` (and `-O`, `-W error`) across ALL tests (verify deterministic PASS + exact CPU benchmark numbers).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-opti" --safety-scan --include-host-hygiene` (MUST PASS `0` findings!).
5. **Push & Collaborator Issue Updates:**
   - Commit cleanly and push to `Foundation-0/wc-opti` `main` (standalone `git push`).
   - Post concise, high-signal updates on `Foundation-0/wc-opti#1` (Synthesis Roadmap + Simulated Submission scaffold ready for team) and `Foundation-0/wc-opti#2` (Day-2 `P1/P2/P3` CPU parity/benchmarks + ready for Modal H200 Day-2 waterfall) using standalone `gh issue comment`.
6. **Write Receipt & Clean Handoff (`SOP-17`):**
   - Write `$HOME/Projects/expedition/scratch/WC_OPTI_SYNTH_V2_RECEIPT.md` (commit SHA, CPU benchmarks, parity metrics, Issue URLs, `audit-check` PASS, `sha256sum`) and append 1 concise line to `verification/AUDIT_LOG.md`.
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with commit SHA, key `P1/P2/P3` numbers, Issue URLs, and receipt path + SHA-256, then call `swarm_wait` in the same final turn!
