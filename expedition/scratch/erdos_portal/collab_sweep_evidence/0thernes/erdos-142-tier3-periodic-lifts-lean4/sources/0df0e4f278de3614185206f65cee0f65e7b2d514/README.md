# Tier-3 Periodic Lifts ($k \in \{5,6,7,8\}$) — Six-Kernel Lean 4.35.0 Formalization & Structural Barriers

**Author:** Alexander Stephen Donahue ([ORCID `0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))  
**Affiliation:** Independent Researcher, Spokane, Washington, USA (`0_0@0thernes.art`)  
**Repository:** [https://github.com/0thernes/erdos-142-tier3-periodic-lifts-lean4](https://github.com/0thernes/erdos-142-tier3-periodic-lifts-lean4)

> **Epistemic Status:** Erdős Problem \#142 remains **OPEN**. This repository formally verifies inside a zero-Mathlib, choice-free Lean 4.35.0 six-kernel stack all finite combinatorial certificates, modular curvature exclusions, polynomial identities, and exact `atanh` logarithm bounds underlying Tier-3 ($k = 5, 6, 7, 8$, exponent $\alpha_k = 1/3$) periodic-lift lower bounds—originally discovered by Zachary J. Lewis (Dec 2026, `ZachL111/erdos-142/periodic-lifts`)—together with **three original Structural Barrier Theorems**. Continuum sphere-discretization steps of Lewis (2026) remain unformalized paper-level reductions.

---

## Key Verified Constants ($k = 5, 6, 7, 8$, Binary $\log_2$ Constant $C_k$)

| Length $k$ | O'Bryant (2011) | Prior Lean 4 Multiband | Lewis (2026) Unformalized Python | **This Work (6-Kernel Lean 4.35.0)** | Delta vs. Prior Lean | Sharp Refutation |
|---:|---:|---:|---:|---:|---:|---:|
| **$k = 5$** | `6.000000` | `5.377440` | `5.017961` | **`< 5.017961`** | **`-0.359479`** | `5.017960` (Refuted) |
| **$k = 6$** | `6.000000` | `5.377440` | `5.017961` | **`< 5.017961`** | **`-0.359479`** | `5.017960` (Refuted) |
| **$k = 7$** | `6.000000` | `5.145666` | `3.888987` | **`< 3.8889861`** | **`-1.256680`** | `3.8889860` (Refuted) |
| **$k = 8$** | `6.000000` | `5.145666` | `3.287255` | **`< 3.2872548`** | **`-1.858411`** | `3.2872547` (Refuted) |

---

## Original Structural Barrier Theorems (`Tier3Periodic.StructuralBarriers`)

1. **`k6_d4_any_two_elements_form_deg4` (`r_{6,4}(H) = 1`):** $(i^2 - 5i + 5)^2 = (25,1,1,1,1,25)$ on $i \in \{0..5\}$, and $(v, u, u, u, u, v)$ has fifth difference $0$ identically for all $u, v \in \mathbb{Z}$, forcing $\gamma = 1$ at $k=5,6$.
2. **`area_conservation_2d_disjoint_slices`:** Period-4 circle quadratics $(0, 1, 4, 1, 0, 1)/8$ ($\Delta^3 \equiv 0 \pmod 8$) enforce $2(4\delta) + 4(16 - 2\delta) = 64$, locking any 2D disjoint-slice block to area $1/16 = (1/4)^2$.
3. **`lewis_convex_length_barrier_r3` & `period3_cyclic_shift_zero_sum_k6`:** Euler totient barrier $2A_3 + 1 = 9 > 8$ and $3$-shift cyclic cancellation blocking $D=1$ neutral tests beyond $2/3$.

---

## Quick Verification

```bash
python -I -B verify.py --controls
python -I -B verify_independent.py --controls
cd lean && python run_multi_kernel_audit.py
```

- **Six Lean Kernels Verified (strictly `[propext, Quot.sound]`, zero `sorry`, zero `Classical.choice`):** `lean` (`3.56s`), `leanchecker --fresh` (`58.43s`), `leanchecker-paranoid --fresh` (`77.76s`), `con-leche` (`6.19s`), `con-ron` (`3.38s`), `nanoda_bin` (`17.28s`, `1,956` declarations).
- **Preprint PDF:** [`dist/Donahue_2026_tier3_periodic_lifts_lean4.pdf`](dist/Donahue_2026_tier3_periodic_lifts_lean4.pdf) ([LaTeX source](paper/main.tex)).
