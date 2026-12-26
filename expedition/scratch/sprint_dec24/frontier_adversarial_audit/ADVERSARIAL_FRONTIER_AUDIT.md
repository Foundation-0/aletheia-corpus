# Adversarial Frontier Audit & Counterexample Suite (CPU-Only)

**Scope:** Zero-shared-code, CPU-only (`CUDA_VISIBLE_DEVICES=""`, `CUDA_AVAILABLE=False`), zero-`assert` (`AST_ASSERTS=0`) independent verification and counterexample hunt across:
- **Strike (A):** Open flagships `Foundation-0/math0` (`#349`, `#350`, `#351`) and `Moissanite-Labs/kernels#47`.
- **Strike (B):** Stage-2/Stage-3 `fc_static_deep` (`HouseholderDelta` WY numerical stability & variable-lag induction), `ClusteredCertifiedArchive` / `fused_sparse_gather_attn.py` certified pruning, and Bronze Dial Step 0B `B_sat = 6` queueing reversals.

---

## Part I — Strike (A): Open Flagship Boundaries & 1-Line Inversions (`SOP-25/27`)

### 1. `Moissanite-Labs/kernels#47` + `math0#350/#351`: Why `STEP0B_CP_ASYNC_STATIC` Failed (`6.90%` -> `1.90%`)
`Moissanite-Labs/kernels#47` reported `STEP0B_CP_ASYNC_STATIC = FAIL` on an RTX 3080 (`sm_86`): `6.90%` holdout median error (`> 5.0%` gate), `1/404` ranking reversal (`ID 144` batch 6 `9,204` cyc > `ID 145` lag 3 `8,924` cyc, `3.14%`), `ID 188` (`N=96, B=12, lag 6`) under-predicted by `-18.27%` (`5,419` vs `6,630` cyc), and an `N=64` lag plateau at `B_sat = 6` (`4506/4505/4490/4468` cyc at `read=2048 B`, whereas `read=512 B` keeps accelerating to `B=8`: `2980/2631/2315` cyc).

- **False Bedrock (T1):** That `B_sat = 6` is an arbitrary external hardware scoreboard ceiling requiring an ad-hoc `B_eff = min(B, 6)` clamp or batch-drain penalty on top of `dial_compiler`.
- **1-Line Mathematical Inversion (T4):** `copy_engine_calibrator.py` forced symmetric `1:1` read/sink port ticks (`tau_r == tau_w == 52.96` cyc) and integer `(a, b)`. In reality, `warp.cuh` issues `2048 B` global-to-shared `LDGSTS.128` reads (`tau_r`) at a fundamentally different rate from `LDS.128` SMEM sinks (`tau_w`). Fitting the asymmetric continuous in-order warp queue (`tau_r, tau_w, L_cyc, c_0`) strictly on the `36` fit rows and scoring blind out-of-sample on all `186` holdout probes yields:

| Model (`36` fit -> `186` holdout) | Fitted Params | Holdout Med Err | Max Err | Reversals | `ID 188` Err | Gate |
|---|---|---:|---:|---:|---:|---|
| Baseline discrete (`k47`, symmetric ports) | `a=6, b=1, tau=52.96, c=17.16` | `6.90%` | `18.27%` | `1/404` (`144 vs 145`) | `-18.27%` | `FAIL` |
| Discrete + `B_sat = 6` clamp (`min(B, 6)`) | `a=6, b=1, tau=53.03, c=21.73` | `5.12%` | `14.33%` | `1/378` (`144 vs 145`) | `-6.09%` | `FAIL` |
| **Asymmetric Little's-Law (`B_sat = 999`)** | **`tau_r=68.33, tau_w=24.71, L=318.94`** | **`1.90%`** | **`6.06%`** | **`0/384`** (`9044 > 8749`) | **`+3.76%`** | **`PASS`** |
| **Asymmetric Little's-Law (`B_sat = 6`)** | **`tau_r=68.33, tau_w=24.71, L=318.94`** | **`1.90%`** | **`6.06%`** | **`0/384`** (`9044 > 8749`) | **`+3.76%`** | **`PASS`** |

- **Why `B_sat = 6` Emerges Automatically:** Little's Law at `read = 2048 B` gives $B^* = L / \tau_r + 1 = 318.94 / 68.33 + 1 = 5.67 \approx 6$, so `B_sat = 999` and `B_sat = 6` produce **identical** predictions. At `read = 512 B`, $\tau_r$ drops ~4x while $L$ remains ~300 cyc, pushing $B^* > 8$ until the architectural `cp.async.wait_group <= 7` scoreboard limit engages.

### 2. `Foundation-0/math0#349` (`97.678944493980%`, `24` Detectors): Exact Subspace Saturation Ceiling
- Verified `30/30` exact rational Beta-integral `wt(a,b)` identities from `Hat.lean`/`Moments.lean` (`max_degree <= 6`).
- **Exact Boundary:** `#349` restricts to a single `K=1` Fejer hat `hat 1 0 (x) = (1 - x)_+` (`Certificate.lean: epsR 1 = 0`) and fixed cut `alpha = 1/2`. Within that subspace, adding the first mark `(1,3)` lifts the ordinary-power bound by **`+0.0013803 pp`** (`97.6775151181% -> 97.6788954230%`), whereas adding **all 20 remaining detectors** (`24` total) adds only **`+0.0000491 pp`** (`97.6789444940%`) — a **`28.1x` saturation collapse**.
- **Sharpest 1-Line Inversion:** Instead of adding higher-degree polynomial/mark columns inside the saturated `(hat 1 0, alpha=1/2)` subspace (driving `maxHeartbeats 18000000`), vary the cutoff $\alpha \ne 1/2$ and generalize `Hat.lean`'s `int_atom` to a `K >= 2` multi-knot spline hat so `epsR` / window geometry breaks the `1-x` Hilbert-space ceiling.

### 3. `Foundation-0/math0#350` & `#351`: `DialScheduleCert.lean` Scope & `B5` Bank-Padding Dual Trap
- **Shared-Port & Silicon Gap:** `DialScheduleCert.lean` proves optimal makespan (`closed_makespan`) exclusively for deterministic constant-latency separate-port schedules (`tau_r = tau_w = 1`), leaving `B < B*` shared-port schedules (`#351` Open Question 4) unsettled by closed form and missing asymmetric `tau_r != tau_w` (`#47`).
- **Exact Dual Trap in `B5` Bank Lint:** `xor_fold` annihilates `{31, 33, 62, 66}` (`[30.0, 31.0, 30.0, 31.0]` stalls/access on 32 banks; 256-stride mean `3.387` > plain low-bits `2.500`). Conversely, blindly adding `+1` stride padding globally (`s -> s + 1`) maps `{31, 63, 95, 127}` onto multiples of 32 (`31.0` stalls/access). Runtime parity-preserving swizzles (odd strides un-swizzled; power-of-2 strides XOR-folded) eliminate both trap families simultaneously.

---

## Part II — Strike (B): Zero-Shared-Code Independent Stress Tests (`adversarial_stress_suite.py`)

### 1. Suite B1: `fc_static_deep` Variable-Lag Induction & WY Householder-Delta Stability
- **B1a (`gen_copy` Shortcut Witness):** Stage-2 `gen_copy` fixes `(m=64, gap=128) -> dt=192` at `L=256` and `(m=256, gap=512) -> dt=768` at `L=1024`, yielding **`std(dt) = 0.0`**. Stage-3 variable-lag witness randomizes `(m, gap)` across `dt in [20, 235]` (`std(dt) = 54.22`), closing the constant-lag RoPE shortcut.
- **B1b (`HouseholderDelta` WY `solve_triangular` vs Direct Recurrence):** Near $\beta \to 2$ on collinear/oscillating keys ($g=0$), `cond(ut)` scales as $\Theta(C^2)$ (`1.66e3` at `C=32`, `6.64e3` at `C=64` vs `2.94` normal):

| Regime | `cond(ut)` | WY `FP64` Max Err | `FP32` Fwd / `dbeta` / `dk` Err | `BF16` Fwd / `dbeta` Err |
|---|---:|---:|---:|---:|
| `normal_C32` ($\beta=1.0, g=-0.1$) | `2.94e+00` | `1.53e-16` | `1.02e-07` / `4.07e-07` / `1.87e-07` | `3.36e-03` / `1.94e-02` |
| `collinear_b1.999_C32` ($g=0$) | `1.64e+03` | `6.66e-15` | `3.58e-06` / `2.16e-05` / `2.91e-05` | `3.27e-02` / `6.98e-01` |
| `collinear_b2.000_C32` ($g=0$) | `1.66e+03` | `2.38e-14` | `6.81e-06` / `9.46e-06` / `1.08e-05` | `1.23e-01` / `2.67e-01` |
| `rank2_osc_b2.000_C32` ($\pi/4$) | `7.09e+02` | `3.44e-15` | `3.16e-06` / `4.69e-06` / `1.06e-05` | `2.67e-02` / `1.22e-01` |
| `collinear_b2.000_C64` ($g=0$) | `6.64e+03` | `3.33e-14` | `1.87e-05` / `5.72e-05` / `7.31e-05` | **`1.28e-01` / `1.01e+00`** |
| `unclamped_b2.200_C32` (control) | `7.65e+04` | `3.98e-13` | `1.83e-04` / `7.62e-04` / `5.00e-04` | `1.54e+01` / `2.69e+01` |
| `pos_g+0.5_unclamped_C32` | `2.16e+14` | `7.45e-09` | `7.64e+00` / `3.73e+01` / `7.02e+01` | `9.75e+04` / `1.17e+06` |
| `tiny_key_1e-4_C32` (`eps=1e-6`) | `1.31e+00` | `1.67e-16` | `7.80e-08` / `2.37e-07` / `1.35e-03` | `3.11e-03` / `3.90e-03` |

- **Stage-3 Kernel Verdict:** Keeping `C <= 32` and FP32 IEEE intra-chunk matmul/inversion (as implemented in landed `stage3_fused_fc_static_deep/fused_householder_delta.py` `_mm` `input_precision="ieee"` and `_inverse32`, plus interval decay sums instead of prefix differences) keeps worst-case backward error `<= 2.91e-5` near $\beta = 2$, whereas intra-chunk `BF16` at `C=64` fails catastrophically (`dbeta` err `1.01`).

### 2. Suite B2: Certified Spherical Cluster Pruning & `fused_sparse_gather_attn.py`
- **B2.1 Outlier Cluster (`rho ~ 2.0`):** `min(box, ball)` upper bound remains strictly sound (`112/128` tokens pruned, `err = 6.179e-07 <= bnd = 1.532e-03`).
- **B2.2 Subnormal Scale (`1e-305 * 1e305`):** Disabling ball enclosure below `TINY64 / EPS64` while keeping the scaled exact box enclosure passes soundly (`112/128` pruned, `err = 6.065e-08 <= bnd = 1.532e-03`).
- **B2.3 Sharp Near-Tie Counterexample (`sigma = 33.05 ~ exp(3.5)`, `120/128` pruned):**
  With two orthogonal-tie keys in cluster 0 (`k_0, k_1`, opposing values `+/-1`) at trained sharp temperature `sigma = 33.05`, **`BF16` dot-product score accumulation yields `err = 3.536e-01`, violating `bnd_bf16_cast = 1.261e-01` by `2.80x`** (`tl.dot` without FP32 logits breaks the Stage-2 certificate!), whereas **FP32 logit accumulation -> BF16 output cast gives `err = 5.395e-06 << 1.261e-01` (`PASS`)**. Inspecting landed `stage3_fused_fc_static_deep/fused_sparse_gather_attn.py` confirms `_gather` promotes `k, q` to `tl.float32` before `tl.sum(k * q)` and verifies kernel drift via an explicit caller `numeric_budget`.

---

## Reproducibility (3x R4 CPU-Only Parity)
Executed strictly on CPU (`CUDA_VISIBLE_DEVICES=""`) under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`:
- All 3 modes produced empty stderr and **byte-identical stdout**, exit code `0`, `AST_ASSERTS=0`, `CUDA_AVAILABLE=False`.
- **Stdout SHA-256:** `6388a92e1c8c067e00fcfad41885ce7a9afa608cef35015cea7f811115dfeed1`
- **Embedded `k47/step0b` probe SHA-256:** `c33647bf8a8de5dc6cc6bce41a2c2ef611e48a7da5c41eb81d870e04618efdc9`
