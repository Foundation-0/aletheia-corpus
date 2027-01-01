# Brief: `clifford-rns-gpu-eng` — Swarm V (Priority #1 U-2b: Hurwitz D4, Eisenstein, Clifford Cl_{0,6} ~= M_8 Silicon INT8-TC Kernel + RTX SM_86 Benchmark)

## Mission
Build and benchmark the REAL silicon engine for **"Literal Number Theory in Silicon"**: exact multi-modulus Residue Number System (RNS) + Artin–Wedderburn splitting fused onto **INT8 Tensor Cores (RTX SM_86)** across the full hierarchy of arithmetic orders:
1. Gaussian integers `Z[i]/(p) ~= F_p^2` (`p == 1 mod 4`, Buckmaster/Alpöge `residue_product.py` baseline: `1.72x` channel reduction at 180b)
2. Eisenstein integers `Z[w]/(p) ~= F_p^2` (`p == 1 mod 3`, `HexODE` / `spinorflow` hexagonal lattice!)
3. Lipschitz & **Hurwitz maximal `D_4` quaternion orders** `H_Hurw(Z)/(p) ~= M_2(F_p)` across ALL odd primes `p >= 3` (`2.0x` exact collapse from naive `16 N^3` real matmuls to ONE `2N x 2N` INT8 GEMM per prime!)
4. **Real Clifford algebras `Cl_{p,q}(Z)/(r) ~= M_{2^k}(F_r)`**:
   - `Cl_{2,0}(Z)/(r) ~= M_2(F_r)` (split quaternions / hyperbolic 2D, exact `2.0x`!)
   - `Cl_{3,0}(Z)/(r) ~= M_2(F_r) x M_2(F_r)` (`r == 1 mod 4`, Pauli algebra, exact `4.0x` over naive `64 N^3`!)
   - **`Cl_{0,6}(Z)/(r) ~= M_8(F_r)` (`Spin(6)` / `SU(4)` / 6D measurement-basis algebra, exact `8.0x` collapse from naive `4096 N^3` real ops to ONE `8N x 8N` INT8 GEMM = `512 N^3`!!)**
   - Verify exact explicit integer isomorphism matrices `Phi_r : A/(r) -> M_d(F_r)` + exact inverse `Phi_r^{-1}` for ALL odd primes `r` (or split primes where required)!

## Ground Truth & Prior Kernels
- Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_u2_silicon_number_theory` (Swarm S — coordinate, don't duplicate!) and `Moissanite-Labs/kernels` (`certified_rns_schur/` from PR `#126`, check local clone or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/`).

## Concrete Deliverables (in `$WORKDIR/silicon_nt_gpu/`)
1. `algebraic_order_rns_engine.py`:
   - Exact explicit integer/mod-`p` isomorphism tables + fast vectorized encoder/decoder + CRT reconstructor for ALL FIVE algebras (`Z[i]`, `Z[w]`, `H_Hurw(Z)`, `Cl_{2,0}`, `Cl_{3,0}`, `Cl_{0,6} ~= M_8(F_r)`).
   - Zero-shared-code exact arbitrary-precision `int` reference verifier proving **0 ULP / bit-exact integer identity** for `N x N` matrix products over `Z[i]`, `Z[w]`, `H_Hurw`, `Cl_{2,0}`, `Cl_{3,0}`, `Cl_{0,6}` at `64b`, `128b`, `180b`, `256b`!
   - Includes **exact Hurwitz `D_4` half-integer scaling trick** (`2 * H_Hurw subset H_Lip`, tracking exact factor-of-2 shifts cleanly without ever touching odd-prime CRT!).
2. `bench_sm86_rns_tc.py`:
   - Real PyTorch/CUDA (or Triton if installed) **RTX `SM_86` INT8 Tensor-Core benchmark** (`torch._int_mm` / INT8 GEMM vs FP64 / FP32 / naive real-expanded GEMM) across `N = 256, 512, 1024` for Quaternion `M_2(F_p)`, `Cl_{3,0}`, and **`Cl_{0,6} ~= M_8(F_r)`**!
   - **MANDATORY K-06 GPU GUARD:** Wrap GPU execution strictly via:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --require-gpu-idle --exec python3 -I -B bench_sm86_rns_tc.py`
   - Must verify `0 B` VRAM teardown (`torch.cuda.empty_cache()` + `nvidia-smi` check) and tag all laptop timings explicitly as `UNCONTROLLED_LAPTOP_NOT_CLAIMED`!
3. Share exact speedup numbers, isomorphism proofs, and verified error-free receipts with `@u2b-auditor-r4` for `Moissanite-Labs/kernels#127`!

## Quality Rules
- Zero bare `assert`s; R4 3-mode (`-I -B`, `-I -O -B`, `-I -B -W error`) for all CPU verification paths; exact GPU guard for CUDA path; zero `/home/` paths or internal codenames.
