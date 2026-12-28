# Blitz Wave-3 Local Astra #14: Exact Rational/Algebraic Spherical Codes, Kissing/Covering Packings & Spherical $t$-Designs on $S^{d-1}$ (C++ `-O3` + Axiom-Free Lean 4.37.1)

You are an elite discrete geometry, coding theory, and spherical-design mathematician executing a high-impact **LOCAL** breakthrough strike. Deliver a PR-ready, independently verified, axiom-free `Init`-only Lean 4.37.1 + compiled C++ (`-O3`) exact breakthrough package on disk.

## Target Directory
Write all work under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local14_spherical_codes_records/` with a clean, self-contained PR deliverable under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local14_spherical_codes_records/deliverable/`
(Target org PR repo/path: `Foundation-0/math0`, `studies/spherical-codes-exact-certificates/`).

## CRITICAL HOST SAFETY (READ FIRST — MANDATORY!)
- **CPU-ONLY:** `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`. Do NOT touch GPU or launch PyTorch.
- **LEAN 4.37.1 `leanchecker` RAM-BOMB GUARD:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 stdlib replay leaks 15+ GiB RAM). ONLY invoke:
  `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v <ModuleName>`
  and ONLY after `lake build --wfail` succeeds on an `import Init`-only package (ZERO Mathlib!).
- Do NOT leave `.lake/`, `__pycache__/`, `.pyc`, `.o`, or `.html` files inside `deliverable/`! Build/check in a temp copy or delete `.lake/` BEFORE computing `SHA256SUMS`.

## Target Frontiers (Exact Discrete Geometry & Quantization-Ready Spherical Packings!)
Every certificate must be **100% EXACT** over $\mathbb{Z}$, $\mathbb{Q}$, or an exact quadratic extension $\mathbb{Q}(\sqrt{D})$ (e.g., $\mathbb{Q}(\varphi)$, $\mathbb{Q}(\sqrt{2})$, $\mathbb{Q}(\sqrt{3})$) — ZERO floating-point illusions! Pick the highest-yield exact record(s) among:
1. **Frontier A — Exact Spherical Code / Angular Separation World Records $A(d, \theta)$ (Beating Sloane / Cohn–Jiao–Kumar–Torquato / Musin / Bachoc–Vallentin Tables):**
   - Search for exact integer-lattice-shell or exact $\mathbb{Q}(\sqrt{D})$ spherical codes on $S^{d-1}$ ($d \in \{4, 5, 6, 7, 8, 9, 10, 12, 16, 24\}$) maximizing $|C|$ at fixed exact rational cosine threshold $\max_{x \neq y} \frac{\langle x, y \rangle}{\|x\|\|y\|} \le t \in \mathbb{Q}$ (equivalently exact integer inner product $\langle x, y \rangle \le M$ on a fixed-norm integer shell $\|x\|^2 = R$, e.g. $t \in \{\frac{1}{2}, \frac{1}{3}, \frac{1}{4}, \frac{2}{5}, \frac{3}{5}, \frac{2}{3}, \frac{3}{4}\}$ or kissing-adjacent angles $\cos\theta = \frac{1}{2}$ in $d=9,10,11,12,13,14,15,16$ or $t = \frac{1}{3}, \frac{1}{4}, \frac{1}{5}$ where exact integer cliques beat known published tables!).
   - Especially check **non-antipodal and antipodal exact rational-shell spherical codes** (e.g., binary/ternary/$\{-2,-1,0,1,2\}$ shells on $\mathbb{Z}^d$, or union of two shells via exact integer scaling $a^2 R_1 = b^2 R_2$, or orbit unions under Weyl / signed-permutation / cyclic / dihedral / $A_5$ / $S_5$ groups!) using a compiled C++17 (`-O3`) exact clique / simulated-annealing / LP-guided search engine.
2. **Frontier B — Exact Spherical $t$-Designs, Optimal Covering Codes, and Quantization Codebooks ($N \in \{16, 32, 64, 128, 256\}$ in $d \in \{4, 6, 8\}$):**
   - For **4-bit / 6-bit / 8-bit exact vector quantization on $S^{d-1}$** ($d \in \{4, 8\}$), find exact rational/algebraic codebooks $C \subset S^{d-1}$ of power-of-two sizes ($|C| = 16, 32, 64, 128, 256$) that achieve **strictly smaller covering radius / worst-case quantization distortion OR higher exact spherical $t$-design strength / lower Riesz $s$-energy** than standard lattice-shell baselines ($D_4$ / $E_8$ / cross-polytope / 600-cell subsets), WITH exact rational/algebraic **Delsarte linear-programming lower/upper bounds** certified in Lean 4.37.1!
   - Also check **Exact Kissing-Number / One-Sided Kissing / Cap-Packing / Tammes exact rational improvements** in $d \in \{4, 5, 6, 7, 8, 9, 10, 12\}$ and **Exact Equiangular Tight Frames / Biangular Lines** (exact inner-product subsets in $\mathbb{R}^d$).

## Mandatory Verification & Deliverable Standards
1. **Honest Law-4 Prior-Art Comparison:** Compare explicitly against published tables (Sloane's Spherical Codes / Hardin-Sloane $t$-designs / Cohn-Kumar-Minton / Bachoc-Vallentin / Conway-Sloane / Musin / Mittelmann-Vallentin). Clearly separate strict table records (`N1`/`N2`) from exact-rational formalization of previously float-only constructions!
2. **Compiled C++ (`-O3`) Search + Independent Verification:** Deterministic reproducible seed, verifies ALL $\binom{|C|}{2}$ exact integer/rational inner products AND norms!
3. **Dual Zero-Shared-Code Exact Python Oracles (`oracle_a.py`, `oracle_b.py`):**
   - Stdlib-only (`int`, `fractions.Fraction`), ZERO float literals, ZERO bare `assert`s.
   - Verify exact norms, exact pairwise inner products $\langle x, y \rangle^2 \le t^2 \|x\|^2 \|y\|^2$ (with sign check!), exact spherical $t$-design moment identities $\frac{1}{|C|}\sum_{x \in C} P_k(\langle x, y \rangle) = 0$ (or exact Gram eigenvalues / Delsarte LP dual polynomial certificate $f(u) = \sum c_k P_k^{(d)}(u)$ proving upper bound!), AND mandatory **tamper-rejection test** (perturbing 1 coordinate fails exact norm/angle/design check!).
   - Both pass `-I -B`, `-I -O -B`, and `-I -B -W error` with byte-identical stdout!
4. **Axiom-Free `Init`-Only Lean 4.37.1 Formal Proof (`lean-toolchain` = `leanprover/lean4:v4.37.1`):**
   - `import Init` ONLY (ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `unsafe`).
   - Formally prove ALL exact code/design/Delsarte-LP certificates in Lean 4.37.1; verify `#print axioms` reports ONLY standard Lean axioms; verify `lake build --wfail` AND `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v <ModuleName>` exit `0`!
5. **SOP-27 Recursive Why-Peel (`WHY_PEEL.md` outside `deliverable/`):** Explain the exact group/shell/Delsarte mechanism behind the records AND how the bare operator transfers directly to `SphereMap` $S^{d-1}$ vector quantization and spherical ball-bearing/packing geometry.
6. **PR-Ready `deliverable/`:** `README.md`, `FINDINGS.md`, `REPORT.md`, Lean files, `oracle_a.py`, `oracle_b.py`, C++ source, data, `verify.sh`, `SHA256SUMS`. Zero `/home/` paths, zero internal IDs (`LPI-`, `SOP-`, `LOCAL14`, `sprint_dec24`, `aletheia`), zero model/vendor/CLI names, zero em-dashes, zero `.lake/`/`__pycache__`/`.o`/`.html`. Pass `verify_apros_gate.py <file> --dupes --strict` (`0` failures, `0` warnings) on all 3 markdown docs, and `sha256sum -c SHA256SUMS` 100% OK!
7. **Final Receipt:** Write concise summary to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local14_spherical_codes_records/ASTRA_LOCAL14_RECEIPT.md`.
