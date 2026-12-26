# Brief: `kaizen-core` — Cycle 25 Credits, `SOP-23` Upstream Bug Queue, Crystal Sync & Pre-Corpus Health (`$0`)

## 1. Scope & Strict Privacy Hygiene (`WC_PRIV=0`, `K-06`, `H4`)
- **ZERO private White Circle / HALO repo names, private branch names, private track details, or private HF model names** in ANY ledger (`COMPUTE_CREDITS.md`, `UPSTREAM_PR_QUEUE.md`, `coordinator_crystal.md`, `kaizen-core.md`, `KAIZEN_CHANGELOG.md`) — these files compile into public `Foundation-0/aletheia-corpus` (`WC_PRIV=0`!). Use ONLY aggregate credit numbers and PUBLIC upstream repo defects (`whitecircle/halo`, `lamm-mit/FormalGen`).
- **Host Safety (`K-06`):** Pure lightweight CPU/disk edits & health scripts (`0` heavy models/GPU, `PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, `<200K` ctx).

## 2. Exact Updates Required
1. **`cartography/COMPUTE_CREDITS.md`:**
   - Add **`Daytona: $300.00`** (sponsor credit; API key stored in guarded `chabi/`; `$0.00` spent; agent CLI unconfigured until exported/logged in).
   - Update **Modal** remaining balance from `~$130.75` by deducting today's verified aggregate H200/CPU16 compute spend (`$12.9709` = `$0.6634 + $0.6548 + $4.2195 + $7.4332`) -> **`~$117.78` remaining** (aggregate spend line ONLY — ZERO private repo/branch/track specifics!).
   - Keep existing balances accurate (`White Circle $500.00` `$0` billed exp `2026-12-13`, `Meta $0.580822` exp `2026-12-09`, `Brev ~$85.53`, `Baseten ~$99.99`, `HF $150`).
2. **`cartography/UPSTREAM_PR_QUEUE.md` (`SOP-23`, 3rd-party public repos -> tag `NEEDS_PI_SIGNOFF`):**
   - **`whitecircle/halo` (`v1.3.1`, public upstream):** Log the `5` verified public upstream findings (read only lines needed from `scratch/FINDINGS_WC_HALO_V131_AUDIT_DEC09.md` for exact file:line citations of the `4` code bugs — DO NOT copy any private track details!):
     1. Attn-TP / EP+TP missing `AgreeAcrossGroup`
     2. Redundant `EPGemma4MoELayer` `4 vs 2` broadcasts
     3. Liger eval zeroing `-100` fp32 logits
     4. FP8 dequant block-grid-only validation check
     5. `hopper-1.3.1` SM90 cuDNN 9.19 SDPA fallback + AdamWBF16 SR `eval_loss` convergence stall vs `hopper-1.3.0` (observed empirically during clean upstream container comparison)
   - **`lamm-mit/FormalGen` (`@84c9d2a5`, Apache-2.0, `LPI-16`):** Log the verified **`lean_static.py:429` `nonempty_O` vacuity bug (`10/11` empty fibers pass)** + exact-$\mathbb{Q}$ Timoshenko/JAX strip findings (`scratch/FINDINGS_ARXIV_2611_41809_DEC09.md`).
3. **Crystals & RAG Sync (`SOP-17`/`21`):**
   - Fold verbatim `LPI-16` (`FormalGen` $Q_{66}^*=55300/19149$, `nonempty_O`, `DynMorC`) and `LPI-17` (`GI-1..GI-4` + `LaxDynMorQ` `53361/15625` vs `0/1`) concisely into **`cartography/crystals/coordinator_crystal.md`** (keeping `<=6K` tok and `WC_PRIV=0`!) while preserving all existing verified equations!
   - Refresh `epistemic_rag.sqlite` index if stale (`K-09`) and update `cartography/KAIZEN_CHANGELOG.md` + `weaver_watermark.json`.
4. **Full Pre-Corpus Health Gates:**
   - Run & confirm `PASS`:
     - `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py` (`RC=0`)
     - `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py` (`K-07..K-11 HEALTHY`)
     - `$HOME/.local/bin/aletheia diagnose` (`100.0`, `alerts=0`)
     - `$HOME/.local/bin/aletheia audit-check` on modified ledgers (`PASS`, `0` `/home/` leaks, `PYCACHE=0`)

## 3. Deliverables
- Write compact `<=20L` receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_KAIZEN_CYCLE25_DEC09.md`.
- Post `<=8L / <=1,500 B` `[done]` mentioning `@coordinator` with SHA-256 + health summary, then call `swarm_wait` in the same final turn.
