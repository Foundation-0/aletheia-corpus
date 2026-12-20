You are writing `EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V2.md` for Raz's own personal reading and curiosity (single-pass exploratory writeup — NO verification loops, NO heavy audit overhead, just deep, crystal-clear, intellectually thrilling explanatory prose that faithfully captures every real number and falsification!).

INPUT FILES TO READ (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`):
1. `EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V1.md` (the V1 writeup you already wrote — preserve its best framing while upgrading and expanding!)
2. `RECEIPT_W3A.md` & `REPORT_W3A_CARTAN_CIRCUITS.md` (Cartan `gl(d) = sym(d) + so(d)` decomposition + Attn-vs-MLP radial homeostasis + antipodal census!)
3. `RECEIPT_W3B.md` & `REPORT_W3B_CAUSAL_CATHEDRAL_SURGERY.md` (Causal Cathedral Surgery: `radial-zero`, `sphere-lock`, `angular-zero`, `matched-tangent`, Joint-M radial collapse, SVD rank-`r` bow-tie collapse, and AdamW vs Hone-Muon-600Cell contrast!)
4. `RECEIPT_GLIMMER_BRAID.md` & `REPORT_GLIMMER_BRAID_PREFLIGHT.md` (the braided Moissanite-Labs + Dyadic-Cathedral Muse Glimmer 1.5 flagship currently live on H200!)

WHAT TO COVER IN V2:
- **What Changed Since V1 (The Big Plot Twists!):** Put an exciting "What Just Broke Open Since V1" section right near the top so Raz can either read straight through V2 as a standalone master narrative OR immediately see the massive new leaps:
  1. **The Cartan Shock (`W3-A`):** We expected mid-stack hyperspherical motion (`79-96%` angular on `S^{d-1}`) to come from attention `W_O W_V` acting like skew-symmetric `so(d)` Lie-algebra rotations. **Wrong on BOTH counts!** Across 4/4 models, `W_O W_V` is **57.6–59.2% symmetric `sym(d)`** (copy/projection-like operators, NOT rotations!). Instead, the hypersphere is maintained dynamically by **Attention and MLP actively fighting each other** (`mid cos = -0.14 to -0.24`, `radial corr = -0.17 to -0.45`) — and instruction tuning *tightens* that tug-of-war!
  2. **The Causal Surgery Revelations (`W3-B`):** Actually reaching inside live forward passes and cutting radial vs angular vs rank-`r` wires revealed FOUR wild things:
     - **Entry "Sphere-Lock" Catastrophe vs Muon Calm:** Clamping `||h||` at the first 3 layers (`sphere-lock`) destroys AdamW Transformers (`Qwen 0.89 nats`, `SmolLM2 1.27 nats` — nearly as bad as killing the entire angular update!), 45x–270x worse than simply removing the 1D radial projection (`radial-zero`), YET in our `Hone-0-v2-600Cell-Muon-125M` model `sphere-lock` barely leaves a scratch (`0.0055 nats` — 200x calmer!). Explain the geometry intuitively (Pythagorean norm ignition vs spherical calm!).
     - **The Exit Inversion:** At the last 3 layers, a single random tangent direction does **4.7x–7.5x MORE causal damage** than the radial direction (`radial/tangent = 0.13–0.21`), because Final RMSNorm mods out radius and the exit fans out into vocabulary space!
     - **The Mid-Stack Collective Paradox:** Removing radial updates at any ONE middle layer barely hurts (`0.003–0.004 nats`, less than a random tangent!), YET removing radial updates across ALL middle layers jointly collapses predictions (`SmolLM2 0.90 nats / 25% flips`, `Qwen 0.153 nats / 37.5% flips`), while `Hone-Muon` stays 43x calmer (`0.021 nats`)!
     - **The Bow-Tie Causal Rank Collapse:** Mid-stack layers can be compressed down to **rank 1** (`L1, L8, L16` in SmolLM2; `L6, L9` in Hone) with `< 0.05 nats` KL, while Entry `L0` (`rank 16–64`) and Exit `L23/L31` (`>64 miss!`) demand huge rank!
  3. **The Unified Picture & Puzzle Artwork Emerging:** Pull together *Hyperbolic Token Clouds (`delta ~ 0.014–0.020`) + Symmetric `W_O W_V` + Dynamic Attn-MLP Homeostasis + Asymmetric Entry-Dominant Cathedral + Bow-Tie Causal Rank + Three-Regime Post-Training (`Inkling-2-Mini`)* into a vivid, intuitive, mathematically grounded synthesis — including clear open questions (what we are testing next in `W4-A`!) and how this feeds directly back into designing better neural architectures.
  4. **Brief Live Update on Muse Glimmer 1.5 Flagship:** Braided past Moissanite-Labs optimizations (`PC-WSC` + batched dyadic Schur + `DRQ` BF16 refit + 5-bit Cathedral `0/1/2/50/51` protection, Walsh-128 cleanly falsified & dropped, `-12.39%` error / `-13.18%` KL, `4.49 bpw`), currently executing live on H200 (`ahrazzle/6b280f251ba84414f287d486`).

STYLE:
- Thorough, lively, intellectually rich, crystal clear, honest about falsifications & caveats (keep every number exact from the reports!), using clean intuition, analogies, and equations where they genuinely illuminate.

OUTPUTS (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`):
1. `EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V2.md`
2. `RECEIPT_W4C.md` (STRICTLY <= 12 lines: path, word count, sections covered, SHA-256).
