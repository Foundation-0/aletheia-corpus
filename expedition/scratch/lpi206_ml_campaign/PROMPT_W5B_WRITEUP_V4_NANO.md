You are writing `EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V4.md` for Raz's personal reading and curiosity (single-pass exploratory writeup — NO verification loops, NO audit overhead, pure crystal-clear explanatory + exploratory prose with EVERY number exact from disk!).

INPUT FILES TO READ (all under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`):
1. `EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V3.md` (V3 — preserve the clean cumulative narrative while adding the explosive new W5-A causal disentanglement chapter right up front!)
2. `RECEIPT_W5A.md` & `REPORT_W5A_2X2_CAUSAL_ARRANGEMENT.md` (THE NEW CENTERPIECE OF V4! Read every exact number and the SOP-27 peel inside it!)
3. `RECEIPT_GLIMMER_FIX.md` (Run 1 Layer 0 `q_proj` live win + `o_proj` identity gauge discovery + Run 2 live on H200)

WHAT MUST SHINE IN V4:
- **Opening Banner — "What Our First From-Scratch 2×2 Causal Experiment (`W5-A`) Just Proved":**
  Show how moving from observational tomography on pretrained models to **12 from-scratch controlled models (`AdamW` vs `Muon` × `Standard std=0.02` vs `Shell-Matched ||h_0||=8`, 3 seeds each, exact same architecture, data, and loss `CE = 0.425`, 3× R4 byte-identical)** cleanly snapped FOUR puzzle pieces into place — WITH TWO GENUINE PLOT TWISTS:
  1. **Architectural Primitive Validated — Shell-Matched Embedding Ignition:**
     - In AdamW (`A_std -> A_shell`), matching `||h_0||` to the operating shell (`0.76 -> 8.03`) cuts `L0` Pythagorean inflation `7.45x -> 1.32x`, slashes `L0 sphere-lock` causal KL by **`6,439x` (`0.7232 -> 0.000112 nats`)**, cuts `L0 radial-zero` KL **`138x`**, and cuts `L0` 4-bit PTQ KL **`4.17x` (`3/3` seeds)** at zero loss penalty (`CE = 0.4252` identical!).
  2. **Plot Twist #1 — Muon Without Shell-Matching Builds a `104.8x` Entry Norm Bomb!**
     - Contrary to our naive guess from `Hone-Muon` (`1.126x`), Muon on standard small embeddings (`M_std`, `||h_0|| = 0.648`) actually explodes `L0` inflation to **`104.8x`** (`14x` MORE explosive than AdamW's `7.45x`!), producing `sphere-lock` KL = `3.444 nats` and `L0`/Full 4-bit PTQ KL = `0.0129 / 0.0131 nats`!
     - Adding Shell-Matched Embedding (`M_shell`) cuts Muon's `L0` inflation **`16.9x`** (`104.8x -> 6.21x`), cuts `L0` 4-bit PTQ KL **`4.22x` (`3/3` seeds)**, and cuts **Full-Model 4-bit PTQ KL `3.94x`** (`0.0131 -> 0.00332`).
     - Even sharper: **sparing `L0 QK` alone** slashes Muon full-model 4-bit PTQ KL **`26x` (`0.01307 -> 0.000507`)** and restores 100% close/copy accuracy — explaining from first principles why our Entry-Dominant Cathedral 5-bit protection works!
  3. **Causal Law of Optimizer Algebra — AdamW vs Muon Directly Sets the `W_O W_V` Eigenvalue `Re/Im` Ratio!**
     - Identical models, identical loss, identical task: **AdamW drives `W_O W_V` `Re/Im = 7.56x / 7.06x`**, while **Muon holds `Re/Im = 1.89x / 1.99x`** — matching pretrained `Hone-Muon-125M` (`1.88x`) to two decimal places while `Qwen` (`5.26x`) and `SmolLM2` (`4.11x`) sit in AdamW's real-spectrum regime!
  4. **Plot Twist #2 — The Depth-Induced Homeostatic Phase Transition Hypothesis:**
     - At depth 4 (`W5-A`), ALL 4 cells have **positive** pooled Attn-MLP write cosine (`+0.135 to +0.231`) and positive radial cross (`+0.251 to +0.474`) — EXCEPT `A_std` on **copy positions** already flips negative (`3/3` seeds)!
     - Combine that with 12-layer `Hone-Muon` (`+0.235`) vs 24–32-layer `Qwen`/`SmolLM2` (`-0.083 / -0.101`): this predicts a **Depth × Optimizer Homeostatic Sign-Transition** (shallow cooperative phase `cos > 0` -> deep negative-feedback regulatory phase `cos < 0`) — which we are testing right now in `W6-A`!
- **Brief Glimmer Live Update:** Run 1 (`$0.245`) already proved Layer 0 `q_proj` beats PC/SQ/searched SQ with nonzero dyadic gauge on live Muse Glimmer 1.5 while `o_proj` legitimately selected identity; Run 2 (`ahrazzle/6b28150eb24e6835cb5c6c60`, commit `a712108924`, `78/78` R4 tests) is live on H200 right now.

OUTPUTS (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`):
1. `EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V4.md`
2. `RECEIPT_W5B.md` (STRICTLY <= 10 lines: path, word count, SHA-256).
