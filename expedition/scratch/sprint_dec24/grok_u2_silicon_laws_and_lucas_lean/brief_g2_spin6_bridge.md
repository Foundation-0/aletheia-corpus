# Worker Brief: `arbi-g2-spin6-bridge` (Priority #1 U-2 x L2-Resident Spinor/G2 Silicon Engine)

You own `g2_spin6_silicon/` — bridging our **Priority #1 (`U-2`) Literal Number Theory in Silicon** discoveries directly into a verified, production-clean **L2-cache-resident exact INT8-Tensor-Core Spinor/Octonion Engine** for `Moissanite-Labs/kernels`.

## Context & Mathematical Core
We have proven two complementary non-commutative exact silicon reductions:
1. **$\mathrm{Spin}(6) \subset \mathrm{Cl}_{0,6}(\mathbb{Z}) \otimes \mathbb{F}_p \cong M_8(\mathbb{F}_p)$ (`8x` real-multiply reduction, 64-dim algebra -> 8x8 INT8 matrix GEMM over odd primes $p \le 251$)** — directly enabling exact L2-resident `Spin(6)` state tracking and 8x8 Tensor-Core MMA tiles with zero floating-point drift!
2. **Coxeter $E_8$ Integral Octonions $\mathbb{O}_{E_8} \otimes \mathbb{Z}_2 \cong \mathrm{Zorn}(\mathbb{Z}_2)$ (ZERO ramified primes in $\mathbb{Z}$, automorphism group $G_2$!)** — exact mod $m = 2^8 = 256$ (`uint8` FREE `& 0xFF` wraparound, ZERO Barrett/Montgomery reduction!) AND exact across all 40 Buckmaster `REAL_MODULI` (`291.86b`), with Artin-Hensel idempotent lift $e \leftarrow 3e^2 - 2e^3 \pmod{2^k}$!

## Deliverables (Zero-Stub, Zero-Assert, R4 3-Mode Verified)
1. `g2_spin6_silicon/spin6_g2_l2_engine.py`:
   - Exact zero-dependency (`int` / pure Python) **reference oracle** AND vectorized exact INT8/UINT8 RNS engine implementing:
     - **Explicit $\mathrm{Cl}_{0,6} \to M_8(\mathbb{F}_p)$ & $\mathrm{Cl}_{3,1} \to M_4(\mathbb{Z})$ (witness-free!) isomorphism tables** (with explicit round-trip `pack`/`unpack` and `0` discrepancies against full $64$-component Clifford multiplication!).
     - **Explicit Coxeter $E_8$ / Zorn vector-matrix octonion multiplication mod $2^8 = 256$ (`& 0xFF` free hardware wraparound!) and mod $2^{16}$ / odd primes**, including an explicit **$G_2$ automorphism / $S^7 / G_2$ discrete octonion router** (action of $G_2(\mathbb{F}_p)$ / Zorn triality preserving norm $N(x) = ab - \vec{u}\cdot\vec{v}$ and cross-product structure!).
     - **Exact Dual Conservation Law Profiler:** Computes exact L2 cache footprint (bytes for $M_8$ / Zorn $8$-lane W8A8 tiles fitting inside a 4 MiB / 24 MiB L2 cache), exact signed-centered vs unsigned INT32 overflow bound $K_{\max}$, exact arithmetic intensity, and explicit comparison vs naive $64$-component Clifford & naive $8\times 8$ octonion table multiply.
2. `g2_spin6_silicon/bench_sm86_spin6_zorn.py` (OPTIONAL GPU benchmark — ONLY run via `host_resource_guard.py --require-gpu-idle --wait-seconds 300 --exec`!):
   - If PyTorch + CUDA (`SM_86`) is available (check `/tmp/u2b_r4_torchvenv/bin/python` or system python3), run an exact **bit-exact** GPU verification (`allow_tf32=False`, explicit `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, verify `0 B` VRAM teardown via `nvidia-smi` before/after) comparing:
     - Naive $64\times 64$ / batched `Cl_{0,6}` INT8/FP32 reference vs `M_8` Tensor-Core-structured exact mod-$p$ (`p=241`, signed centered) GEMM (`0` mismatches!).
     - Naive 8-component octonion Cayley table vs Zorn mod-256 (`uint8` `& 0xFF` wraparound, ZERO modular division!) GEMM (`0` mismatches!).
   - Write `g2_spin6_silicon/RECEIPT_G2_SPIN6_GPU.json`.
3. `g2_spin6_silicon/verify_spin6_g2_r4.py`:
   - Zero-bare-`assert` deterministic R4 verifier checking all exact algebraic identities (`Cl_{0,6}`, `Cl_{3,1}`, Zorn mod 2/256, `G_2` norm preservation, Dual Conservation Law bounds, L2 footprint exact byte counts), passing R4 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) with identical SHA-256 stdout!
4. `g2_spin6_silicon/G2_SPIN6_SILICON_REPORT.md` (clean technical report, zero em dashes, zero internal IDs/home paths).

Tag `@lean-auditor-z` on the board when ready for independent audit!
