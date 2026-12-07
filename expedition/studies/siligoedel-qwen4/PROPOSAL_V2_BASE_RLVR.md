# `EXP-SGQ4-V2` Concept Proposal: Zero-SFT Base-Init Verifier-Guided RLVR / `Pass@k`-GRPO

- **Target Model & Stack:** `Qwen/Qwen4-35B-A3B` BF16 (CPU-PLE-frozen, FP32 LoRA, `grouped_mm`) + Pure-`Init` Lean `4.36.0` (`leanchecker --fresh RC=0`, `7.03x` umbrella verification), Modal `1x H200` (`--profile ahraz-arifuddin` ONLY, `mlabs $0`, strict `H4` 0-Claude, hard cap **`<= $15.00`** conservative).
- **Primary Scientific Motivation (`Single-GT SFT Entropy-Collapse Law`, `SOP-25`):**
  Across our sealed 3-arm ablation (`test_pure_init`, $n=200$, `T=0.7/p=0.8`, `$17.75` settled across `V1 + V1B`, `$65` Stage-2 saved):
  - `A0 Base`: `Pass@1=30.00%` (`60`), `Zero-Shot=32.00%` (`64`), `repair3=46.00%` (`92`), **`Pass@8=58.00%` (`116`)**, `single-mode=15.63%` (`15/96`), `distinct=267`.
  - `A2 Plain-SFT` (`G_dual=0`, `x10`): `Pass@1=39.00%` (`+9.0pp`, `p=0.0039`), `Zero-Shot=38.00%`, `repair3=50.50%`, `Pass@8=55.00%` (`-3.0pp`), `single-mode=50.51%`, `distinct=198`.
  - `A3B SOP-25 SFT` (`G_dual=0.0209`, `FwdKL=0.393`, `x3/x2`): `Pass@1=39.00%` (`p=0.0009`), **`Zero-Shot=40.00%` (`+8.0pp`, `p=0.0070`)**, `repair3=47.00%`, `Pass@8=53.00%` (`-5.0pp` vs `A0`, `-2.0pp` vs `A2`), `single-mode=56.84%` (`3.64x`), `distinct=184`, `1/8` tail survival `5/20`.
  - **Root Cause:** `91.8%` (`3,248/3,538`) of SFT rows have **one ground-truth proof** $y_i^*$. Teacher-forced CE minimizes $-\log \pi_\theta(y_i^* \mid x_i) = H(\delta_{y_i^*}, \pi_\theta)$, forcing $\pi_\theta \to \delta_{y_i^*}$ even under `G_dual` + moderate `FwdKL`: valid alternative proofs are penalized, doubling `8/8` (`30 -> 60`) while collapsing `1..6/8` exploration (`70 -> 45 -> 37`) and shrinking union `1 - (1 - p_i)^8`.

## 1. Zero-SFT Direct-from-Base RLVR / `Pass@k`-GRPO Protocol
1. **Base Initialization (`0` SFT Warm-Start):** Start directly from `A0` base weights (`single-mode = 15.63%`, `distinct = 267`) with fresh FP32 LoRA (`r=16`, `0.5x` router damping, CPU-PLE bit-exact frozen, `0` single-GT CE loss).
2. **Any-Valid-Proof Verifier Reward + Diversity-Preserving Objective:**
   - Binary kernel reward $r(x, y) = \mathbf{1}[\text{leanchecker --fresh RC=0} \land \text{axioms}(y) \subseteq \{\text{std}\} \land \text{no sorry/tamper}]$ (`+1` for **any** distinct valid proof, `0` otherwise — zero penalty on alternative valid proof structures!).
   - Group size $G = 8$ rollouts/prompt (`Dr. GRPO` unnormalized advantage $\hat{A}_{i,j} = r_{i,j} - \bar{r}_i$ without std-division noise) plus **proof-mode de-duplication weight** $w_{i,j} = 1 / \sqrt{c(\mathrm{norm\_ast}(y_{i,j}))}$ (down-weighting duplicate proof strings within the group to break single-mode collapse) and light LoRA-toggle KL anchor ($\beta = 0.02$, `0` extra VRAM).
3. **Training Frontier Corpus (Permissive Apache-2.0/MIT Only, `0/0` `test_pure_init` Leak):**
   - Primary adaptive frontier: the **`28/64` Stage-0 `1..6/8` theorems** (proven non-zero gradient signal) augmented with **`~200` clean MIT/Apache-2.0 non-vacuous `ground0` theorems** (`13,355`-thm pool, filtered to `1..6/8` pass rate on base `A0` at Step 0; `0` Meta `HOLD_PRIVATE_TOS`, `0` `license:null` quarantined code).
   - Optional Arm B (`HWI-380.2/380.3`): 1-turn Lean compiler-error prefix conditioning on `0/8` prompts (`A1` unlocked `5/84` `A0`-blind solves in Stage-0).

## 2. Compute Budget (`<= $15.00` Cons Cap) & Falsifiable Kill Gates
- **Compute Plan (`1x H200`, `--profile ahraz-arifuddin`):** `100` GRPO steps × `8` prompts/step × `G=8` rollouts (`6,400` proofs verified via `7.03x` umbrella `leanchecker` in ~`1.3h` GPU $\approx$ `$7.5–$10.5` settled, hard abort at `$13.50` actual / `$15.00` cons) + held-out `test_pure_init` (`n=200`, `T=0.7/p=0.8`, exact `A0`/`A2`/`A3B` parity) + `100%` local `leanchecker --fresh` re-verification (`start_new_session=True` + `killpg`).
- **Pre-Committed Kill Gates (vs `A0 Base 58.0% Pass@8` & `A2/A3B 39–40% Pass@1`):**
  1. **`KG-V2-1` (Anti-Collapse Diversity):** `single-mode <= 30.0%` (strictly below `A2 50.51%` & `A3B 56.84%`) AND `distinct_proofs >= 240` (vs `A0 267`, `A2 198`, `A3B 184`) AND `0` accepted axiom/tamper violations.
  2. **`KG-V2-2` (Single-Shot Retention):** `Pass@1 >= 39.0%` (matching `A2/A3B` `+9.0 pp` over `A0`, two-sided McNemar `p < 0.01`) AND `Zero-Shot >= 38.0%`.
  3. **`KG-V2-3` (Primary Frontier Lift — Strict `Pass@8` Unlock):** **`Pass@8 >= 64.0%` (`>= +6.0 pp` over `A0 58.0%`, McNemar `p < 0.05`)** AND `Union(P@8 ∪ repair3) >= 65.5%` (`>= +5.0 pp` over `A0 60.5%`), with `1/8` base-tail survival `>= 14/20` (vs `A2 6/20`, `A3B 5/20`).
  4. **Fail-Closed Pivot:** If `KG-V2-3` fails while `KG-V2-1` passes, test exact **Pass@$k$-weighted GRPO** advantage (`(1 - p)^{k-1}` frontier weighting) or weight-space interpolation $\theta_0 + \alpha\Delta W_{\mathrm{A3B}}$ (`$0.50` inference-only sweep) before spending additional GPU budget.
