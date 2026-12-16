You are an autonomous research engineering peer executing a documentation & Breakthrough Tracker persistence strike across three public org repositories (`Moissanite-Labs/siliquant`, `Foundation-0/transverse-interp`, and `Foundation-0/math0`) so verified future-back unlocks are permanently anchored in the target repos where future work happens.

# Authoring & Voice Requirements (MANDATORY)
- Load and follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` (if present; check `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/`).
- Write every `docs/FUTURE_BACK_UNLOCKS.md`, PR description, and Breakthrough Tracker issue comment in Ahraz Arifuddin's crisp, causally dense voice (British spelling where natural, zero stock hype/intros, honest scope & exact falsifiers, exact equations verbatim).
- Author ALL git commits as `Ahraz Arifuddin <shahid@askaconsult.com>`.
- STRICT HYGIENE (ZERO TOLERANCE):
  - ZERO internal IDs (`SOP-*`, `LPI-*`, `EXP-*`, `Track S*`, `CS-*`, `KG-*`, `HWI-*`, `Portal 68*`/`69*`, `B1..B4`, `AUDIT-*`, `#7853`)
  - ZERO `[REDACTED_SECRET:unix_home_path]` paths or local scratch filenames
  - ZERO AI/model/vendor names or `Co-Authored-By` trailers
  - ZERO secrets or references to any private repo

# Source Material to Read in Full (Read-Only Reference — DO NOT leak local paths)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SOP27_WHY_PEEL_NVFP4_AND_ERZ26.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/nvfp4_attn_drift_fwht/NVFP4_ATTN_DRIFT_REPORT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erz26_conj46_attack/prove_tp_and_newton.py` (for exact verified numbers on `[ERZ26]` `b.TP5`, `60/60` Newton minimal integer positivity, and `A_{r,m}^{(k+3)}` pointwise LC)

# Concrete Deliverables Across 3 Target Repos
For EACH repo below, clone ephemerally via HTTPS into `$HOME/.cache/aletheia-work/unlocks_<repo>`, inspect existing `docs/` and existing open Breakthrough Tracker issue (`gh issue list --repo <owner>/<repo> --state open --limit 30`), create a clean branch `docs/future-back-unlocks`, commit `docs/FUTURE_BACK_UNLOCKS.md` (preserving/appending cleanly if it already exists), push branch, open a PR via `gh pr create --body-file - <<'EOF' ... EOF`, post a concise update comment to the repo's Breakthrough Tracker issue (or open a clean Breakthrough Tracker issue if none exists), verify `aletheia audit-check <file> --safety-scan` PASS, and delete the worktree afterward.

## 1. `Moissanite-Labs/siliquant`
- File: `docs/FUTURE_BACK_UNLOCKS.md`
- Anchor ALL concrete quantization/attention future-back unlocks so upcoming quantization & kernel work actively uses them:
  1. **Co-designed Block-Local Pre-Sign Walsh-Hadamard Transforms (`[g, \Pi_B] = 0`):**
     - Exact distinction: post-sign `U D` commutes with every symmetric coordinatewise quantizer (`Q(x U D) = Q(x U) D`, exact no-op on crests/scales), whereas pre-sign `D U` breaks Walsh-row alignment (`256/256` verified trials).
     - Microscaled block contamination obstruction (`[H_{64}, \Pi_{16}] \neq 0`): on `d=64, A=64` orthogonal erasure, block-local `I_4 \otimes H_{16}` cuts relative error `3.6x` (`0.2381 -> 0.0670`) while full-head `H_{64}` worsens error (`0.2402`) by polluting three clean 16-element blocks.
     - Refutation of `crest(x) * crest(x U) >= sqrt(d)` via Rothaus quadratic bent vectors `x_i = (-1)^{\sum_j i_{2j} i_{2j+1}}` (`x U = x` at `d = 4^m`, both crests `= 1`); replace in design criteria with the true support uncertainty invariant `|\mathrm{supp}(x)| \cdot |\mathrm{supp}(x U)| \ge d` and explicitly include quadratic bent vectors as adversarial stress tests.
  2. **Sensitivity-Driven Precision Split (`NVFP4` Early / `MXFP8` Late):**
     - On dense heavy-tailed (`t3`) and spike attention distributions, both `H16` and `H64` slightly degrade KL and Rényi-2 ESS (`86.3 -> 54.2`), whereas `MXFP8` (`B=32`) cuts KL `11.3x–15.1x` (`ESS 86.3 -> 228.9`).
     - Actionable next design: route block format by local score-range / Popoviciu variance sensitivity rather than uniform bit-width or blanket full-head rotations.
  3. **Exact Rational Softmax KL, Popoviciu Variance (`R^2/4`), & Rényi-2 ESS Path-Telescoping Eval Gate:**
     - Embed `0 <= KL(p || p_1) <= R^2/8`, `|KL - Var_p(delta)/2| <= R^3/6`, `Var_p(delta) <= R^2/4`, and final-logit path-telescoping bounds (`|\log \rho| <= \sum_t \sum_\ell R_{t\ell}`) directly in future quantization benchmarks alongside perplexity, explicitly distinguishing synthetic/format-model scope from GPU hardware runs.
  4. **Operator Bridge to Hessian Conditioning (`PC-WSC`):**
     - State the exact boundary-conditioning parallel between singular Hessian tubes (`H_a = H + a I`) and microscaled rounding/argmax decision boundaries (`\Delta_{\mathrm{margin}} = z_{(1)} - z_{(2)} = 0`).

## 2. `Foundation-0/transverse-interp`
- File: `docs/FUTURE_BACK_UNLOCKS.md`
- Anchor the attention-geometry, basis-invariance, and representation-drift unlocks relevant to interpretability and spectral consolidation experiments:
  1. **Basis-Alignment & Stabilizer Asymmetry Audit (`D U` vs `U D` + Bent Eigen-Directions):**
     - Why basis rotations applied to attention queries/keys must be audited against the stabilizer of downstream nonlinearities/quantizers, and why Rothaus bent directions remain flat in BOTH coordinate and Walsh-Hadamard bases (`crest = 1` in both), preventing universal peak-crest suppression.
  2. **Block-Local vs. Global Mixing Geometry (`[g, \Pi_B] = 0`):**
     - How global head rotations leak isolated outlier energy across clean subspaces, whereas block-local transforms confine contamination while preserving exact dot products.
  3. **Trajectory-Level Rényi-2 ESS & Final-Logit Telescoping vs. Naive Layerwise KL Summing:**
     - Layerwise attention KLs do NOT add linearly to token-policy KL; use final-logit telescoping (`|\log \rho| <= \sum_t \sum_\ell R_{t\ell}`) and exact Rényi-2 ESS (`1 / E[\rho^2]`) when measuring consolidation or quantization drift across multi-step rollouts.

## 3. `Foundation-0/math0`
- File: `docs/FUTURE_BACK_UNLOCKS.md`
- Anchor the combinatorial, total-positivity, and p-adic/Newton-polygon unlocks so future proof searches directly deploy them:
  1. **Pointwise Log-Concavity of Common-Offset Summands (`A_{r,m}^{(k+3)}`) as a Non-ULC Proof Architecture:**
     - For big-descent polynomials `b_{n,k} = \sum_j \binom{k+2-j}{j} \binom{n-k-2+j}{k}`, fixed-template `TP2 -> LC` cones fail and `prodJ_nonneg` fails (`109` negative entries), yet the common-offset summands `A_{r,m}^{(k+3)}` are pointwise log-concave (`0` failures through `k <= 30`) while `b` satisfies `TP5` and column `PF_\infty` (Sturm `m = 2..62`).
     - Actionable proof template: when global ULC or real-rootedness fails, shift to common-offset summand log-concavity + Newton-basis positivity.
  2. **Cassini-vs-Pascal Unimodular Ratio Criterion:**
     - Exact leading-coefficient identity: `b_{n,k} = (F_{k+3}/k!) n^k + O(n^{k-1})` implies `[n^{2k}] \Delta_k(n) = (F_{k+3}^2 + (-1)^k k) / (k! (k+1)!) > 0` for all `k >= 1` via Cassini's identity `F_{k+3}^2 - F_{k+2} F_{k+4} = (-1)^k`, while at `k = 1` the ULC ratio converges to `2 * 3^2 / (2 * 5) = 9/5 < 2` — rigorously explaining why ULC and real-rootedness MUST break (`n >= 11`) even while ordinary log-concavity holds everywhere.
     - Generalize to unimodular recurrences `a_{k}^2 - a_{k-1} a_{k+1} = \pm c` to immediately separate ordinary LC from ULC/real-rootedness before attempting real-rootedness proofs.
  3. **Newton-Basis Minimal-Integer All-`n` Positivity Certificates:**
     - Expanding `\Delta_k(n)` in the shifted falling-factorial / Newton basis yields `60/60` strictly nonnegative, minimal-degree integer coefficients (`k <= 60`), certifying positivity for ALL `n` simultaneously without case splits.

# Verification & Receipt
- Run `$HOME/.local/bin/aletheia audit-check <file> --safety-scan` on each written `docs/FUTURE_BACK_UNLOCKS.md` and confirm `PASS` (0 secrets, 0 host paths, 0 internal IDs).
- Delete all three ephemeral worktrees under `$HOME/.cache/aletheia-work/unlocks_*` AFTER pushing and opening the PRs + Breakthrough Tracker updates.
- Write a compact `<=20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/persist_future_back_unlocks_receipt.txt` listing for each of the 3 repos: `PR_URL`, `COMMIT_SHA`, `TRACKER_ISSUE_URL`, `AUDIT_CHECK`, and `WORKTREES_CLEANED`.
