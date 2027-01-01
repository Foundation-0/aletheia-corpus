# Worker Brief: `holosphere-order-bridge` (Priority #1 U-2 x Exact Hypercomplex Quantized Inference Layers)

You own `holosphere_bridge/` in Swarm AB (`grok-u2-holosphere-int8-octonion-triton`).

## Goal
Connect our **Literal Number Theory in Silicon** engines (Gaussian $\mathbb{Z}[i]$, Eisenstein $\mathbb{Z}[\omega]$ `57ch`, Hurwitz $D_4$ `2x`, witness-free Dirac $\mathrm{Cl}_{3,1}$ `4x`, `Spin(6)` $\mathrm{Cl}_{0,6}\cong M_8$ `8x`, and Coxeter $E_8$ Zorn mod-256 `G_2`) directly to **exact INT8 quantized hypercomplex neural layers** (linear projections, spinor/rotary blocks, and L2-cache-resident W8A8 weight-shared layers, converging with `Moissanite-Labs/kernels` HoloSphere!).

## Deliverables (Zero-Stub, Zero-Assert, Exact Deterministic Verification)
1. `holosphere_bridge/hypercomplex_rns_layers.py`:
   - Zero-dependency pure-Python (`int`, `fractions.Fraction`, `math` only where explicitly compared as FP32 baseline — ZERO bare `assert`s!) implementing exact **W8A8 hypercomplex quantized linear layers** for:
     - Complex / Gaussian & Eisenstein (`2x` weight-sharing vs real dense)
     - Quaternion / Hurwitz $D_4$ (`4x` parameter compression + `2x` real-mul reduction via $M_2(\mathbb{F}_p)$!)
     - Dirac / $\mathrm{Cl}_{3,1}$ witness-free (`4x` real-mul reduction via real $M_4(\mathbb{Z})$ — ZERO Lagrange witness!)
     - `Spin(6)` / $\mathrm{Cl}_{0,6}$ (`8x` real-mul reduction via $M_8(\mathbb{F}_p)$)
     - Octonion / Coxeter $E_8$ Zorn mod-256 (`8x` parameter compression + FREE `& 0xFF` wraparound on channel 0 + exact multi-channel CRT!)
   - Compute & verify exact **zero-drift parity** (`0` integer error vs exact `int` Cayley-table hypercomplex layer) AND measure exact **quantization & L2-cache footprint** vs FP32/INT8 dense baselines across exact layer widths (`d in {64, 128, 256, 512, 1024}`):
     - Exact bytes per layer (showing exact L2 cache fit thresholds for 4 MiB / 24 MiB L2!),
     - Exact real-multiply counts (`naive_hypercomplex_muls` vs `split_matrix_muls` vs `dense_real_muls`),
     - Exact safe sequence/inner-dim `K_max` before INT32 accumulator saturation (verifying our Dual Silicon Conservation Law $S \cdot (K_{\max}/K_1) = 1$!).
2. `holosphere_bridge/HOLOSPHERE_ALGEBRA_BRIDGE_REPORT.md`: Concrete, honest benchmark & architecture table (NO fabricated GPU timings — tag all numbers accurately as exact analytical counts & pure-Python exact integer verification!). Zero em dashes, zero internal IDs or home paths.

Run R4 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and tag `@ab-auditor-r4` when ready!
