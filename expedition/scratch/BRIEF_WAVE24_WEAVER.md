# Wave-24 Unified Cross-Org Portal Weaver (`wave24-weaver`) — CPU-Only

## Mission
Weave ALL 7 Wave-24 portals (`P259a..g`) from:
1. `$HOME/Projects/expedition/scratch/PORTALS_P259_RESID_RL_LOOP.md` (`541d32d6...`) + `p259_resid_rl_loop_link_dag.json` (`30N/31E`)
2. `$HOME/Projects/expedition/scratch/PORTALS_P259_ARXIV_CUES.md` (`bcbc46b1...`) + `p259_arxiv_cues_link_dag.json` (`63N/75E`)
against Wave-23 (`WAVE23_UNIFIED_CONVERGENCE_MAP.md` `<=120L` slices) and `Track S200..S205` (`STAGE1_REPORT.md` `<=60L` slices if helpful — NEVER edit any `track-s*` or `AUDIT_LOG.md` or `VALUE_CAPTURE_LEDGER.json`!), zero GPU/PyTorch/Claude.

## Deliverables
1. **`$HOME/Projects/expedition/scratch/WAVE24_UNIFIED_CONVERGENCE_MAP.md`:**
   - **Section 1 — Master Wave-24 Portal & `SOP-9`/`10`/`18` Registry Table:** All 7 portals (`P259a..g`), aggregate cycle-free DAG counts (`93N/106E` deduplicated URLs verified), public `isPrivate=false` verification across `Zanette-Labs`, `ftajwar`, `burtenshaw`, `MoonshotAI`, `sophicle`, `fla-org`, `mikeheddes`, and artifact SHA-256s.
   - **Section 2 — Cross-Portal Exact-Operator Unifications (Law 5, Zero Vocabulary Smuggling):**
     - **Axis 1 (Residual & Recurrent Depth Geometry):** `P259a` (`2-DCA` + `Block AttnRes` + Birkhoff Sinkhorn `mHC`) + `P259g` (`DeepCrossAttention` Eckart-Young rank bounds) + `P259f` (`MesaNet` $(H_t+\Lambda)^{-1}q$ CG + `fla-org` `decoding_one_step` `fixed-30`/`BF16-store`/`no-cap` bugs) + `P259e` (`burtenshaw/qwen-arc-loop` `K=2` damped Euler `+3.16pp` ARC-Easy + MoE routing-thrash fix) $\longleftrightarrow$ `Moissanite-Labs` (`Silqing`, `SiliQwen 2.0`, `SiliLoop`/`jasontitus/loopedqwen#1`, `HoloSphere` $SU(2)$) + `Foundation-0/{quotient-lp-bounds, math0, incentre-lattices, bayt-al-hikma}`.
     - **Axis 2 (Rollout Recovery, Low-Rank Token-Cue Editing & Zero-Backprop ES):** `P259b` (`zanette-labs/rl-rollouts` + `Inkling2-Mini` Harbor traces) + `P259c` (`2611.33102v2` 1-step forward-KL & `m=1` `0.1%` rollout endpoint recovery) + `P259d` (`sophielwang.com/cues` 2-token cues `42->78%`, rank `PR=1.56..1.62` LoRA, closed-form `G * C^{-1}` edit `+0.00-0.04%` PPL) $\longleftrightarrow$ `Track S200` (`L_ans` antithetic ES `snr=11.834` vs dead `acc_01` & `L_MCF` `CS-04` shadow!) + `SiliTrain` + `SiliQuant` + `Foundation-0/{aletheia, cave-expedition}`.
   - **Section 3 — Unified Pure-$\mathbb{Q}$ Smith `EV/cost` Priority Ranking (`GPU` vs `CPU` Split):** Exact `fractions.Fraction` ordering of `EXP-Q103a..c` & `EXP-Q104a..c` integrated with remaining open `EXP-Q96..Q102b` (noting `S200..S205` status and `silikernels#19` SHIPPED!).
2. **Append-Only Registration (Verify Byte-Identical Prefix SHA-256!):**
   - Append `Portals 259..265` (`P259a..g`) cleanly to `$HOME/Projects/expedition/cartography/frontier_portals.md` (verify prefix SHA-256 `cab0d4f4...` intact!).
   - Append `EXP-Q103a..c` and `EXP-Q104a..c` cleanly to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (verify prefix SHA-256 `7f81efe5...` intact!).
3. **Verification:** `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` PASS on `WAVE24_UNIFIED_CONVERGENCE_MAP.md`, `frontier_portals.md` tail, and `EXPERIMENTATION_QUEUE.md` full & tail (`0` leaks/CRLF/safety findings).

## Handoff
Keep context `< 280K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary with map/ledger SHA-256s, prefix proofs, top 3 GPU + top 3 CPU next tracks, and `audit-check` PASS, AND call `swarm_wait` in the same final turn!
