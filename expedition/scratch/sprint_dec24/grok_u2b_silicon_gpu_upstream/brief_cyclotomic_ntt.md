# Brief: `cyclotomic-ntt-theorist` — Swarm V (Priority #1 U-2b: General Artin–Wedderburn Silicon Number Theory Theory & Optimal Modulus Compiler)

## Mission
Elevate "Literal Number Theory in Silicon" from ad-hoc `Z[i]` / `H(Z)` tricks into a **unified general mathematical & compiler theory** of **Artin–Wedderburn RNS-Tensor-Core Splitting** over arbitrary algebraic orders $\mathcal{O}$!

## Deep Research Questions to Solve Exactly
1. **Master Channel-Reduction Theorem for Orders $\mathcal{O}$ in Semisimple $\mathbb{Q}$-Algebras $A$:**
   - Given a finite-rank $\mathbb{Z}$-order $\mathcal{O}$ of rank $r = \dim_{\mathbb{Q}} A$ (examples: $\mathbb{Z}[i]$ ($r=2$), $\mathbb{Z}[\omega]$ ($r=2$), $\mathbb{Z}[\zeta_m]$ ($r=\varphi(m)$), $\mathcal{H}_{\text{Lip}}(\mathbb{Z})$ / Hurwitz $D_4$ ($r=4$), $\mathrm{Cl}_{p,q}(\mathbb{Z})$ ($r=2^{p+q}$), division algebras of degree $d$ ($r=d^2$)):
   - At an unramified prime $p$ where $\mathcal{O}/p\mathcal{O} \cong \prod_{j=1}^s M_{n_j}(\mathbb{F}_{p^{f_j}})$ with $\sum_j n_j^2 f_j = r$:
     - Derive the EXACT **real-INT8 GEMM operation multiplier** $\gamma(\mathcal{O}, p) = \frac{\sum_j n_j^3 c_{\text{ext}}(f_j)}{r^2}$ compared to naive real-expanded bilinear multiplication (`r^2 N^3`), AND the exact **channel-bit efficiency** across primes $p \le B$ (Chebotarev density of totally split primes vs ramified/inert primes!).
     - Prove exact **optimal splitting speedup ceilings**:
       - Commutative cyclotomic $\mathbb{Z}[\zeta_m]$ at $p \equiv 1 \pmod m$: **exact $r$-fold reduction** (`r = phi(m)` scalar INT8 GEMMs = `r N^3` vs naive `r^2 N^3` -> **$r\times$ speedup!**), traded against Chebotarev prime density $1/\varphi(m)$ shrinking the available prime pool for $p \le B$! Compute the EXACT optimal $m^*(B_{\text{bits}}, K_{\text{inner}})$!
       - Central simple / Clifford $\mathrm{Cl}_{0,2k}(\mathbb{Z})$ at ALL odd primes $p$: $\mathcal{O}/p\mathcal{O} \cong M_{2^k}(\mathbb{F}_p)$ has **density $1$** (ZERO inert primes! Every odd prime splits maximally!) and achieves **exact $2^k$-fold reduction** (`2^{3k} N^3` vs naive `2^{4k} N^3`)!
       - **THE SURPRISE COMPARISON:** Compare commutative cyclotomic ($r\times$ per split prime, density $1/r$, rare small primes!) vs **non-commutative Clifford/Hurwitz maximal orders** ($\sqrt{r}\times$ per prime, **density 100%** of odd primes — ZERO inert penalty!) for exact `128b / 180b / 256b / 512b` matrix multiplication on INT8 Tensor Cores (`p <= 251`, `K_inner <= 2^{17}`)!
2. **Optimal Modulus-Pool Compiler (`silicon_nt_compiler.py`):**
   - Given `(algebra, target_bits, inner_dim_K, acc_bits=32, hardware=INT8_TC | AMX_INT8 | FP64_DGEMM)`:
   - Automatically selects the **provably optimal prime set $\{p_i\}$** (maximizing bit-capacity per INT8 GEMM FLOP while strictly guaranteeing zero INT32 accumulator overflow `K * (p-1)^2 < 2^{31}` or signed symmetric `K * ((p-1)/2)^2 < 2^{31}`!),
   - Verifies Buckmaster's `180b` `Z[i]` case (`58` vs `100` channels, `1.72x`) AND computes exact Pareto frontiers for `Z[i]`, `Z[w]`, `Z[zeta_8]`, `Z[zeta_12]`, `H_Hurw(Z)`, `Cl_{2,0}`, `Cl_{3,0}`, `Cl_{0,6}`, `Cl_{0,8}`!
3. **Convergence Bridge to `HoloSphere` / `Moissanite-Labs/kernels` / `spinorflow`:**
   - Show exact bit-exact RNS-TC layer fusion for Clifford/Quaternion/Eisenstein neural linear layers (and exact certified Schur complements) — distinguishing clearly what works for exact integer/fixed-point weights vs floating-point activations (with Ozaki-style exponent slicing!).

## Concrete Deliverables (in `$WORKDIR/silicon_nt_theory/`)
- `silicon_nt_compiler.py` (exact `fractions.Fraction` / `int` verifier + Pareto frontier generator, zero bare `assert`s, R4 3/3).
- `ARTIN_WEDDERBURN_SILICON_THEORY.md` (clean publication-grade mathematical & systems synthesis with exact tables & proofs).
- Coordinate with `@clifford-rns-gpu-eng` and Swarm S (`grok_u2_silicon_number_theory`) so every theorem matches the GPU benchmark and Lean formalization!
