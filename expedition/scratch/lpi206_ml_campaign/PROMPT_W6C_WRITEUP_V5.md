# W6-C: Exploratory Writeup V5 (Single-Pass, Mistral 5 Nano)

Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V5.md` for Raz.
**Rules:** Single-pass exploratory & explanatory narrative for Raz's own understanding (NO review/verification passes, NO internal ticket/SOP/LPI/track jargon in prose — speak in clear, vivid, rigorous mathematical and conceptual prose, keeping exact numbers accurate!). Read the source reports first so every single number is 100% faithful.

## Source Files to Read
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V4.md` (baseline narrative structure — update & extend into V5, keeping the best explanations and seamlessly incorporating the huge new discoveries!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_GLIMMER_RUN2_LIVE_METRICS_AND_FIX.md` (live 29.78B Muse Glimmer 1.5 H200 Run 2 results + Run 3 live submission)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W6A_DEPTH_PHASE_AND_SPECTRAL_LAW.md` (depth-only transition falsification + 3-way Adam/Muon/Momentum spectral flattening proof)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W6B_NEGATIVE_HOMEOSTASIS_ORIGIN.md` (MLP negative-feedback directional controller on 93%–99.7% of tokens + 99.9% outlier pillar vs 0.1% semantic tail + from-scratch V=16->512 superposition zero-crossing!)

## Required New Chapters & Updates in V5
1. **Live 29.78B Muse Glimmer 1.5 Proof-of-Concept (The 312/312 Clean Sweep):**
   - Explain what just happened live on a single H200 in 13 minutes ($1.10): our braided dyadic gauge + entry-dominant cathedral 5-bit protection beat per-channel by -23.32%, SmoothQuant by -21.93%, and searched SmoothQuant by -16.42% on **every single one of all 312 projections (312/312, 100% win rate)** at 4.4927 bits per weight, with exact cold reload and 16,384-token forward KL of 0.05377 nats.
   - Note that Run 2 stopped at the very end only on a Muse chat-template turn marker in OCR smoke (already fixed, 96/96 offline tests passing, Run 3 live right now on H200).
2. **Depth Was a False Bedrock — Feature Superposition Crossed Zero:**
   - Explain how recursive layer peeling caught our own depth hypothesis: sweeping depth L=2..12 left 152/152 synthetic layers positive (+0.16..+0.24).
   - Instead, pushing vocabulary/feature superposition from V=16 to V=512 made a 4-layer model cross zero from +0.058 to **-0.150** — matching real Qwen2.5-0.5B — even at zero weight decay (-0.064 at V=128, while heavy decay actually pushed it positive +0.038!).
3. **The Optimizer Spectral Law (Adam vs Momentum vs Muon):**
   - At matched norms and step sizes, Adam spikes `W_O W_V` real/imaginary ratio to 20.77 and Momentum spikes it to 61.74, while Muon's polar orthogonalization holds it flat at **2.265** (with 8x flatter singular-value ratio `2.18` vs `14.7–17.3` and 2x higher effective rank `14.54`, achieving the best loss of all three!).
4. **The Biggest Interpretability Reveal Yet: The 99.9% Outlier Pillar vs. The 0.1% Semantic Tail Negative-Feedback Controller:**
   - Explain the live MLP input intervention clearly and intuitively: when you withhold the fresh attention write `a` from the MLP input (`f(x)` vs `f(x+a)`), Qwen2.5-0.5B and SmolLM2-360M literally flip *positive* (`+0.053`, `+0.012`), proving the MLP actively pushes *against* the specific fresh attention write (`gain = -0.403` on **99.7%** of tokens in Qwen, `-0.234` on **93.1%** in Smol, `-0.023` on **92.8%** in Hone, and negative matched-specificity gap on **46/46** middle layers!).
   - Highlight the jaw-dropping geometric split: in AdamW models (`Qwen`, `SmolLM2`), **99.74%–99.78% of all residual energy sits in a single top-1 direction** (99.90%–99.93% in top-16), yet **77%–84% of the negative-feedback alignment lives in the 0.1%-energy semantic tail** orthogonal to those top-16 directions! Meanwhile, in `Hone-Muon`, top-1 holds only **11.04%** of residual energy (no giant outlier spike!) and the damping gain is 17x gentler (`-0.023`).
5. **The Puzzle Artwork Coming Into Focus (And What We're Peeling Next):**
   - Connect all four certified pieces into one coherent picture of how transformers organize themselves internally — and preview the next peel (`W7-A`: splitting RMSNorm2 vs pure MLP Jacobian, testing whether the tail Jacobian is an isotropic Lyapunov damper or a targeted attention read-and-erase circuit, and measuring what happens to 4-bit quantization when we combine shell-matched embeddings + Muon + L0 protection in the superposed V=512 regime).

Also write a tiny receipt (<=15 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W6C_V5.md` with word count, SHA-256, and key sections covered.
