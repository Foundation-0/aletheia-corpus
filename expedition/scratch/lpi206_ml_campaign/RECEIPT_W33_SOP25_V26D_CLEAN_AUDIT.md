# W33 SOP-25 audit receipt

Verdict: W32 is a single-seed diagnostic, not a certified trainable-bypass quality win.
1. Frozen random B contributes to forward logits; its own gradient is skipped, but other gradients change (`/tmp/tidepool_v26d_stage/src/model.hpp:568`, `:583`, `:585`, `:656`).
   Rounds 2-8: 4062 vs 4180 steps, 2.823% fewer; added rank-16 work is plausible overhead, not a measured causal attribution (`/tmp/tidepool_v26d_stage/src/model.hpp:574`; `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26d_clean_lock/slices.csv:5` to `:25`).
   Null 3.146478 vs baseline 3.228848, difference -0.082370; frozen signal, different training trajectory and 6400 vs 6336 steps can contribute, but the receipt cannot quantify their effects (`[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26d_clean_lock/receipt.json:16`).
2. Identical validation windows 0-127, sites 56-63, seed and fixed ordinals; no step or stream offset in evaluation (`/tmp/tidepool_v26d_stage/src/v26d_clean.hpp:78`; `/tmp/tidepool_v26d_stage/src/experiment.hpp:873` to `:908`).
3. `--v26d-clean --max-steps 5350 --data MANIFEST --out OUTPUT` matches steps and stream; `--steps` is unsupported (`/tmp/tidepool_v26d_stage/src/config.hpp:547`, `:661`, `:666` to `:675`; `/tmp/tidepool_v26d_stage/src/v26d_clean.hpp:76`).
   General `--mode evaluate --checkpoint wall --precision fp32` and `--mode replay` exist; `--mode all` scores G5, but clean mode neither saves reloadable clean checkpoints nor exposes full eval (`/tmp/tidepool_v26d_stage/src/main.cpp:38`, `:53` to `:81`; `/tmp/tidepool_v26d_stage/src/v26d_clean.hpp:63` to `:109`).
4. T1: fixed evaluation, genuine frozen forward bypass; T2: single-draw suffix and equal-wall results do not establish full mixture/deterministic/generation or matched-step outcomes (`/tmp/tidepool_v26d_stage/src/experiment.hpp:211`, `:742`, `:923`).
   T3: frozen null wins suffix at unequal steps; trained projection excess +0.065289 across arms and +0.063551 same gradient are different comparisons (`/tmp/tidepool_v26d_stage/src/v26d_clean.hpp:99` to `:104`; receipt line 16 above).
   T4: observations and checked invariants are diagnostic; matched-step, multi-seed and compatible full evaluation including G5 remain necessary (`/tmp/tidepool_v26d_stage/src/v26d_clean.hpp:50` to `:57`; receipt lines 2, 16-17 above).

No source files changed and no benchmark run. Full evidence and limitations: `SOP27_WHY_PEEL_W32_V26D_CLEAN.md`.
