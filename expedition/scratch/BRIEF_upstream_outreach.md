# Brief: `@upstream-outreach` — Verify & Post Two-Way Collaborative Upstream Issues (`SOP-23`)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (and `AGENTS.md` Rules 4, 11, 20, 23).

## Mission
Independently audit, tighten (if needed), and post the two PI-approved collaborative research issues on:
1. `simplex-safety/character-counts` (draft: `$HOME/Projects/expedition/scratch/UPSTREAM_DRAFT_SIMPLEX.md`)
2. `dkarkada/symmetry-stats-repgeom` (draft: `$HOME/Projects/expedition/scratch/UPSTREAM_DRAFT_REPGEOM.md`)

Both repos are public upstream works whose findings independently converged with our public interpretability repository `https://github.com/Moissanite-Labs/transverse-interp`. The PI explicitly approved opening two-way communication via respectful issues on their repos so our lines of work can augment each other.

## Hard Pre-Post Verification Gates (FAIL-CLOSED — Fix Drafts Before Posting!)
1. **Repo Privacy, License & Issue Status (Live `gh api`, standalone commands — ZERO `&&`/`;`/`||`/`$(...)` with `BypassSandbox: true`!):**
   - Confirm `isPrivate == false`, `has_issues == true`, and check existing open issues/PRs on both repos (do not duplicate if anything was just opened).
   - Confirm `simplex-safety/character-counts` (`license: null` -> **ISSUE ONLY, ZERO copied code or verbatim excerpts**).
   - Confirm `dkarkada/symmetry-stats-repgeom` (`MIT` -> respectful collaborative issue inviting cross-verification; mention willingness to submit an optional PR if welcome, do NOT open an unsolicited PR yet).
   - Confirm `https://github.com/Moissanite-Labs/transverse-interp` is `isPrivate == false` and public URLs in both drafts resolve cleanly.
2. **Law-3 / Law-4 Scientific Integrity Audit (CRITICAL!):**
   - Read both drafts carefully (`<=120L` slices) and cross-check every claimed metric, file path, and repo artifact.
   - **CRITICAL CHECK:** In `Moissanite-Labs/transverse-interp` (`main@5fda4077`), ONLY the 4 sealed (`0 P0 | 0 P1`) arms are published:
     - `theory-lean/` (`191` Pure-`Init` Lean 4.36.0 decls, SwiGLU/GeGLU `D3 = 4.0118`)
     - `superposition-grokking/` (geometric superposition `263x` < TopK-SAE FLOPs, isotropic `0.996` vs `0.008`, honest `8x` cliff & `TX113-ReLU` fail)
     - `real-llm-tomography/` (`7` guarded runs incl. `Inkling-2-Mini`, `Gemma-4-E2B`, `Qwen2.5-1.5B` Base/Inst + `SiliQwen 2.0`, honest negative where `EAP-IG` won 9/9 BF16 ablation cells)
     - `platos-key-base-instruct/` (`Qwen2.5-1.5B` Base<->Instruct: `P_obl` #1 `L5..22` zero-shot graft `-15.67%` KL `p=.0067`; `mKNN` anti-correlates with causal swappability `rho=-0.73/-0.68`; single-token self-swap collapses `0%` at `L5/L13` vs `56-59%` at `L24..27` due to prefix-KV masking).
   - **DO NOT state unsealed/in-progress Arm 3C cross-family numbers (which currently have an open P1 split-overlap fix queued) or unsealed Arm 3D/Arm 4 results as sealed/verified facts!** If a draft mentions cross-family `Gemma-4-E2B <-> Qwen2.5-1.5B` or `GL(d)` whitened bridges, either:
     - Frame them strictly as **preliminary / in-progress work under active audit** (without claiming specific unsealed `R^2`/`rho`/`KL` figures as final), OR
     - Ground all exact cited metrics strictly in the **4 sealed public arms** live in `Moissanite-Labs/transverse-interp` and clearly label what we are actively testing next (`W_white`, `FP x rd_all`, `GL(d)` Lean formalization) as collaborative questions / follow-ups!
   - Also check that any `character-counts` or `repgeom` metrics/file paths/line numbers cited in the drafts match the exact verified commits (`character-counts@6f749f30`, `repgeom@738ce8aa`).
3. **Zero-Leak Hygiene & Tone Gate:**
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <draft_path> --safety-scan` on each final draft (single path per call).
   - Verify **ZERO** internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `N0`/`N1`/`N2`, `aletheia#144`, `#5xxx`, `Arm 3C/3D`), **ZERO** local paths (`[REDACTED_SECRET:unix_home_path]`, `scratch/`, `expedition/`), **ZERO** model/CLI/swarm/agent names, **ZERO** secrets.
   - Tone: concise, warm, peer-to-peer scientific respect, zero hype, clearly crediting their exact contributions and asking 2-3 crisp collaborative questions where both sides gain concrete value.

## Execution & Receipts
1. Save final cleaned issue bodies (if edited) to `$HOME/Projects/expedition/scratch/UPSTREAM_FINAL_SIMPLEX.md` and `$HOME/Projects/expedition/scratch/UPSTREAM_FINAL_REPGEOM.md` (keep originals intact or note diffs in receipt).
2. Post both issues using standalone `gh issue create --repo <owner>/<repo> --title "..." --body-file <final_path>` (`BypassSandbox: true`, standalone commands only!).
3. Write `$HOME/Projects/expedition/scratch/UPSTREAM_OUTREACH_RECEIPT.md` with:
   - Exact live issue URLs, numbers, timestamps, titles, SHA-256 of posted bodies
   - Audit-check PASS confirmation & summary of any Law-3/Law-4/leak tightenings made before posting.
4. Append a concise 1-entry receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (append-only, preserving existing lines).
5. Close cleanly (`SOP-17`): call `post_message` (`<=8` lines / `<=1500 B`, `@coordinator [done]` with both issue URLs + receipt path + SHA-256) and `swarm_wait` in the same final turn.
