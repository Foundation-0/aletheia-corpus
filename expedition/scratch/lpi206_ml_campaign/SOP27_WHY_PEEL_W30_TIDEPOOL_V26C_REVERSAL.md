# SOP-27 x SOP-25 Recursive Why-Peel: W29/W30 Tidepool v2.6c 30s-to-220s Reversal (`LPI-239`)

## 1. Triggering Surprise (`W29`, `task-75328`, `fcaa3c025b54`)
On the locked 220s/arm contention-free Stage-3B benchmark (`219.45-219.81s` equal compute across all 4 arms):
- `v2.6c_no_orth` executed `+11.0%` MORE updates than frozen `v2.5_ref` (`7,124` vs `6,417`), yet reversed its 30s pilot lead (`3.5304` vs `3.5991`) and **lost to `v2.5_ref` by `+0.0855` mix BPB (`3.2926` vs `3.2071`), `+0.0645` det BPB, and `-0.0115` G5 certified accuracy (`0.6189` vs `0.6304`)**.
- `v2.6c_full` (`5,219` updates) retained `+47.4%` higher `Eq. 10 R_ret` (`0.3835` vs `0.2602`), yet lost on mix BPB (`3.3203`), det BPB (`3.3713`), and regressed in G5 certified accuracy from `0.5568` (30s) to `0.5137` (220s).
- `self-test-v2` hit a one-off flake in `v25.fd.ngram4` before passing `279/279` on retry.

## 2. Four-Test False-Bedrock Sieve (`T1-T4`, Forensic Source Audit `W30` `6e176fb71933`)

### T1: Prototype / Capacity / Confound Split (`FALSE_BEDROCK_CONFIRMED` on `v2.6c_no_orth` as clean control)
- **Why did `v2.6c_no_orth` reverse between 30s and 220s despite `+11%` more steps?**
- Forensic code audit (`src/v26_pilot.hpp:7`, `src/model.hpp:102,133`, `src/optimizer.hpp:103,126`) proved `v2.6c_no_orth` was **NOT** `v2.5_ref` minus the orthogonal bypass `B`. Instead, `v2.6` simultaneously introduced **three confounded architectural/optimizer changes**:
  1. **Removed `TwinHead`** (`src/v26_pilot.hpp:7`, `src/model.hpp:102`): makes early steps ~11% faster (helping at 30s), while reducing late-stage expressivity (hurting at 220s).
  2. **Halved n-gram learning step (`alpha = 0.5`) with `+/-8` clamp** (`src/optimizer.hpp:103`): slows asymptotic n-gram adaptation over 6,000-7,000 steps.
  3. **Enabled periodic OBD pruning** (`src/optimizer.hpp:126`, totaling `53,082` pruned weights on `no_orth` and `39,320` on `full` vs `0` on `v2.5_ref`).
- **Verdict T1:** The 30s pilot win (`v2.6c_no_orth > v2.5_ref`) was a **transient short-horizon confound (`FALSE_BEDROCK_CONFIRMED`)**. Any true test of `B in ker(W^T)` must keep `TwinHead`, n-gram step size, and OBD status **identical** between treatment and control.

### T2: Basis / Metric / Representation Swap (`FALSE_BEDROCK_SUSPECT` on unnormalized `Eq. 10 R_ret`)
- **Why did `v2.6c_full` show `+47.4%` higher `Eq. 10 R_ret` (`0.3835` vs `0.2602`) even while BPB and G5 worsened?**
- `src/experiment.hpp:793-840` projects the gradient into the column span of `W` (`64` columns) for `v2.5_ref` and `no_orth`, vs the combined span `[W, B]` (`64 + 16 = 80` columns) for `v2.6c_full`.
- Under an isotropic null gradient, expanding the projection subspace from `64` to `80` dimensions mechanically multiplies expected captured energy by `80 / 64 = 1.25x` (`+25%`) BEFORE any learned alignment! Thus raw `0.3835 / 0.2602 = 1.474x` mixes a `+25%` subspace-dimension artifact with genuine learned excess alignment (`~+18%` above matched-dimension null).
- **Verdict T2:** Unnormalized `80`-dim vs `64`-dim `R_ret` is **dimension-confounded**. Next wave MUST report **excess `R_ret` above a matched 80-dim random orthogonal subspace null (`[W, B_rand]` with `W^T B_rand = 0`)**.

### T3: Dual / Cost-Origin Inversion Flip (`B` Refresh vs Per-Site Dense Matmul)
- **Prior intuition falsified:** Rebuilding `B = N C` (`src/model.hpp:133-171`, `src/optimizer.hpp:141`) was assumed to drive the 27% throughput drop (`5,219` vs `7,124` steps).
- **Measured 64-step idle breakdown (`W30`):**
  - `v2.6c_full`: gradient `2,485.9 ms`, optimizer `161.0 ms`, `B` refresh **`45.1 ms` (`1.68%` of step time!)**.
  - `v2.6c_no_orth`: gradient `1,807.4 ms`, optimizer `117.9 ms`, refresh `0.12 ms`.
- **Inversion:** Refreshing `B` costs only `1.7%`; **`94%` of the slowdown (`+678.5 ms`) comes from the per-site forward/backward matmul through `B` (`src/model.hpp:155,556`)**! Deferring `B` refresh (`K = 8`) saves `<1.5%` wall time and introduces parameter staleness; genuine speed recovery requires either lower rank `r_B` (`4..8` instead of `16`), fused AVX-512 accumulation inside the existing site kernel, or matched-update (`5,219`-step) evaluation to separate representation quality from compute cost.

### T4: True-Bedrock Boundary Certificate & Falsifiable `v2.6d` Protocol
- **Certified Honest Boundary (`Law 4`):**
  1. `v2.6c` does NOT beat frozen `v2.5_ref` at 220s equal wall-clock (`STAGE3B_LOCKED_MIXED_NEEDS_FOLLOWUP`); **HOLD** `Moissanite-Labs/tidepool` promotion and **HOLD** Paper 3 v2 claims until single-factor `v2.6d` runs.
  2. `v25.fd.ngram4` (`src/self_test_v2.hpp:695-718`, seed `23901`, `h = 1e-5`) failed once on retryable execution; root cause remains **OPEN** until reproduced under deterministic replay logging (do not apply a blind tolerance patch!).
- **Single-Factor `v2.6d` Kill-Gated Experiment (staged post-Wave 5 when CPU is idle):**
  - **Clean control:** `v2.5_clean` (`TwinHead ON`, full n-gram step, `OBD OFF`, `B OFF`).
  - **Clean treatment:** `v2.6d_orth` (`TwinHead ON`, full n-gram step, `OBD OFF`, **`B in ker(W^T)` ON** with fused AVX-512 kernel and rank ablation `r_B in {8, 16}`).
  - **Matched null control:** `v2.6d_rand_null` (frozen random orthogonal `B_rand in ker(W^T)` of identical rank `r_B`) so `Eq. 10 R_ret` measures **true excess retention over matched subspace dimension**!
  - **Kill gates:** `||W^T B||_F <= 1e-6`, `0` G5 bound violations, `WEIGHTS=0`, AND must beat `v2.5_clean` on BOTH equal-update AND equal-220s-wall-clock mix/det BPB + G5 certified accuracy across `>= 2` independent seeds.
- **Dash count:** `em=0 en=0`.
