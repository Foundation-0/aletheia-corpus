# Frontier Breakthrough Brief: Fast Matrix Multiplication & Oblique Tensor Rank Upper Bounds, Hardware-Optimal Additive/Ternary Schemes & Tight Two-Sided Complexity Brackets

## Context & Portal Mandate
We just completed an exact lower-bound certification (`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door65_tensor_lower_bounds/results/tensor_lower_bounds.csv`, READ-ONLY — NEVER modify!) covering all 35 sorted matrix-multiplication tensor formats $\langle n, m, p \rangle$ through size 6. Now we attack the **exact dual**: discovering **strictly tighter upper bounds** — lower multiplicative rank $R$, lower **additive complexity / nonzero count**, exact **hardware-friendly ternary `{-1, 0, +1}` integer schemes**, and **oblique / structured-product / symmetric-squaring schemes** — directly benchmarked against live public world-record tables!

Write all new code, schemes, certificates, proofs, and reports strictly inside your current working directory (`door72_fmm_oblique_records/`).

## Three High-Impact Pillars

### Pillar A — Live World-Record Audit (`dronperminov/fastmatrixmultiplication` & `heht24-cyber/fmm-oblique-records`) & Exact Two-Sided Bracket
1. **Fetch Live Public Comparators:** Pull current public record tables from:
   - `https://github.com/dronperminov/fastmatrixmultiplication` (exact $\mathbb{Z}_2$, $\mathbb{Z}_T$ ternary, $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{C}$ rank & additive-complexity tables)
   - `https://github.com/heht24-cyber/fmm-oblique-records` (exact oblique / block-structured / custom tensor rank records)
   - Plus standard published benchmarks (AlphaTensor, Kauers–Moosbauer flip-graph records, AlphaEvolve $\langle 4,4,4 \rangle$ rank-48 complex / real-vs-complex records, Sedoglavic's FMM table).
   Record exact commit SHAs, URLs, and UTC timestamps!
2. **High-Throughput C++17 Flip-Graph + Plus-Transition + Reduction Engine (`g++ -O3 -march=native`):**
   - Implement a blazing-fast bit-packed C++17 **Kauers–Moosbauer flip-graph + plus-transition + sandwiching / reduction engine** over:
     1. $\mathbb{F}_2$ (64-bit / 128-bit bitboard XOR + popcount, exploring tens of millions of flips/sec across open formats like $\langle 3,3,5 \rangle, \langle 3,4,5 \rangle, \langle 3,5,5 \rangle, \langle 4,4,5 \rangle, \langle 4,5,5 \rangle, \langle 3,4,6 \rangle, \langle 4,4,6 \rangle, \langle 4,5,6 \rangle, \langle 5,5,5 \rangle$, AND **oblique / triangular / symmetric-matrix-multiplication / Gram-matrix $A A^T$ / $A^2$** formats in `fmm-oblique-records`!).
     2. $\mathbb{F}_3$ and **signed ternary `{-1, 0, +1}` integer lifting (`Hensel + SAT/ILP sign-lifting`)**: lift $\mathbb{F}_2$ schemes directly to exact $\mathbb{Z}$ / `{-1, 0, +1}` schemes over $\mathbb{Z}$ (characteristic 0!), targeting BOTH:
        - **Strict Rank Reductions (`N1`):** Any format $\langle n, m, p \rangle$ (standard OR oblique/symmetric/triangular from `fmm-oblique-records`) where you strictly beat the live public best known rank over $\mathbb{Z}$, `{-1,0,+1}`, $\mathbb{Q}$, or $\mathbb{F}_2$!
        - **Strict Additive-Complexity / Sparsity / Coefficient-Height Reductions (`N1`):** At matched world-record rank (e.g., Strassen-class and AlphaTensor/Kauers–Moosbauer optimal formats like $\langle 3,3,3 \rangle$ `23`, $\langle 2,3,4 \rangle$ `20`, $\langle 3,3,4 \rangle$ `29`, $\langle 3,4,4 \rangle$ `38`, $\langle 4,4,4 \rangle$ `49` over $\mathbb{Z}$ / `47` over $\mathbb{F}_2$, $\langle 3,3,5 \rangle$ `36`, etc.), systematically minimize **total nonzeros (naive additions)** AND **CSE-reduced exact addition count** via exact common-subexpression elimination + change-of-basis ($GL_n \times GL_m \times GL_p$) sparsification! Remember: reducing additions & restricting coefficients to `{-1, 0, +1}` directly reduces silicon area, power, and numerical stability error on real hardware!

### Pillar B — Exact Oblique & Structured Compute-Multiplier Tensors (Symmetric, Skew-Symmetric, Triangular, Gram $AA^T$, Complex MatMul & Attention-Like Bilinear Kernels)
- Exploit the **oblique tensor structure** in `heht24-cyber/fmm-oblique-records` AND structured compute kernels critical to ML/scientific computing:
  1. **Exact Symmetric Matrix Squaring $S^2 M_n$ & Gram Product $A A^T$** ($n = 2, 3, 4, 5, 6$) — computing only the upper triangle of $A A^T$ or $A^2$!
  2. **Upper-Triangular × Upper-Triangular ($T_n \times T_n$) & Block-Oblique Matrix Multiplication** (direct hit on `fmm-oblique-records`!).
  3. **Exact Complex / Quaternion Matrix Multiplication** ($2\times 2, 3\times 3, 4\times 4$ over $\mathbb{C}$ / $\mathbb{H}$ viewed as real bilinear maps, comparing against Gauss's 3-mult & Makarov/AlphaEvolve constructions).
  4. **Exact Schönhage $\tau$-Theorem Asymptotic Exponent $\omega$ Check:** For any new rectangular or oblique/direct-sum scheme found, evaluate the exact rational/certified Schönhage asymptotic exponent $\omega$ (noting honestly whether it improves local finite-$n$ crossover or asymptotic $\omega$).

### Pillar C — Pure-`Init` Lean `4.37.1` Formalization `FastMatMulCert.lean` & Exact Two-Sided Bracket with Door 65
1. **Cross-Pollination Table with `door65_tensor_lower_bounds`:** Read `door65_tensor_lower_bounds/results/tensor_lower_bounds.csv` (read-only) and produce a unified exact two-sided complexity bracket $[R_{\text{lower}}(\text{exact}), R_{\text{upper}}(\text{exact})]$ across all 35 sorted formats up to $\langle 6,6,6 \rangle$!
2. **Pure-`Init` Lean `4.37.1` Module `FastMatMulCert.lean`:**
   - Self-contained pure-`Init` Lean `4.37.1` (`0 sorry`, `0 axiom`, `0 native_decide`, `0 Mathlib`; clearly marked `uncompiled_source` unless compiled cleanly).
   - Formalize:
     1. Exact bilinear tensor decomposition over any ring (`Int` / `Rat` / `ZMod2`), rank subadditivity, and Kronecker-product submultiplicativity $R(T_1 \otimes T_2) \le R(T_1) R(T_2)$!
     2. Exact **Flip-Graph Invariance Theorem**: proving that a Kauers–Moosbauer flip on two rank-1 terms sharing a factor preserves the exact represented tensor identically!
     3. Exact machine-checkable proofs of the exact $\mathbb{Z}$ matrix-multiplication identities for Strassen $\langle 2,2,2 \rangle$ (rank `7`) and at least one newly sparsified / newly discovered scheme from Pillar A/B!

## Verification, Honesty & Hygiene Standards
- **Zero-Shared-Code Independent Verifier:** Write `verify_fmm_schemes_exact.py` and `run_r4_all.py` using Python standard library only (`int`, `fractions.Fraction`, `json`, `hashlib`), checking EVERY single claimed scheme from scratch by expanding $\sum_{r=1}^R u_r \otimes v_r \otimes w_r$ entry-by-entry in exact integer / rational / $\mathbb{F}_2$ arithmetic (zero floats!) and independently verifying exact tensor equality, coefficient alphabet (`{-1,0,+1}` / $\mathbb{Z}$ / $\mathbb{Q}$ / $\mathbb{F}_2$), exact nonzero count, and exact CSE addition-circuit evaluation!
- **Strict 3x R4 Parity:** Run `run_r4_all.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, confirming byte-identical receipts and **ZERO bare `assert` statements** anywhere!
- **Adversarial Mutation Suite:** Reject 100% of single-entry factor flips, sign flips, dropped rank-1 terms, corrupted CSE addition graphs, and false rank claims across all 3 R4 modes.
- **No `.zip` archives:** Store schemes in clean JSON/text under `results/` with a verified `SHA256SUMS` manifest.
- **Honest Novelty & Clean Prose:** Tag `N1` ONLY for strict verified improvements over the live retrieved commit of `dronperminov/fastmatrixmultiplication` / `heht24-cyber/fmm-oblique-records` (citing exact commit SHA & comparator value!); tag matched literature schemes as `N0`. Zero internal IDs (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), zero `/home/<user>` paths, zero model/vendor/CLI names, zero em dashes (`—`).

## Deliverables (in current working directory)
1. `DOOR72_FMM_OBLIQUE_RECORDS_REPORT.md` — concise, publication-grade summary with live comparator table (exact commit SHAs), every `N1` rank / additive-complexity / oblique / ternary win, unified two-sided bracket with the lower-bound table, mutation audit, and Lean theorem index.
2. `run_r4_all.py`, `verify_fmm_schemes_exact.py`, `R4.txt`, `SHA256SUMS`.
3. `results/` containing every verified scheme and CSE addition circuit.
4. `FastMatMulCert.lean` (pure-`Init` Lean `4.37.1`).
