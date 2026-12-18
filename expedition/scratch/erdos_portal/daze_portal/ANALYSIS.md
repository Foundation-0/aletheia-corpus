# DAZE (Arvidsson, 25 Nov 2026): backbone formalization and adversarial tomography (`LPI-130`)

**Scope.** Only page 1 (abstract and TOC) and a one-page lay summary were available. Pages 2+ were not supplied and are not publicly indexed (`PORTAL_NOTES.md`).
**Bottom line.** Every *elementary* identity on page 1 is true; we formalized it in Lean 4 with 0 `sorry` and standard axioms only. None of those identities touches the zeros of ζ. The confinement step is valid but almost tautological *once its hypothesis is granted*. All of the RH content sits in the hypothesis: "every zeta zero ρ yields a nonzero ℓ² vector η with η = W Z(ρ) η for one fixed isometry W". Nothing we have checks that. **RH is not proved here, and nothing in this portal is evidence that it is.**

---

## 1. Verified and formalized (unconditional)

Lean module: `lean/DazeBackbone/Basic.lean`. It is built with `lake build` against the prebuilt Mathlib in the formal-conjectures cache (Lean v4.33.1; nothing re-downloaded). Axiom audit: `lean/axioms_audit.txt`, where all 19 theorems print `[propext, Classical.choice, Quot.sound]`. Kernel re-check output: `lean/leanchecker.log`.

| # | Lean name | Statement (exact) |
|---|---|---|
| 1 | `T1_area_cancel` | (1 − r₀/r)·r = r − r₀ for r ≠ 0 |
| 1 | `T1_area_law_algebraic` | ∫_{r₀}^{R} 2π(r − r₀) dr = π(R − r₀)², all real r₀, R |
| 1 | `T1_area_law` | ∫_{r₀}^{R} 2π(1 − r₀/r)·r dr = π(R − r₀)², **all** real r₀, R (the integrands differ only on the null set {0}) |
| 2 | `T2_totient_seam_product` | φ(n)/n = ∏_{p∣n}(1 − 1/p) in ℚ, n ≥ 1 |
| 2 | `T2_totient_seam_moebius` | Σ_{d∣n} μ(d)/d = φ(n)/n in ℚ, n ≥ 1 (via Möbius inversion of Σ_{d∣n} φ(d) = n) |
| 3a | `T3a_julia_symm`, `T3a_julia_sq`, `T3a_julia_orthogonal` | J(r) = [[−r, √(1−r²)], [√(1−r²), r]] is symmetric, J² = I and JᵀJ = I for r² ≤ 1 |
| 3 | `T3_redheffer_load` | J₁₁ + J₁₂ z (1 − J₂₂ z)⁻¹ J₂₁ = S(r,z) := (z − r)/(1 − r z) |
| 3b | `T3b_norm_defect` | 1 − \|S\|² = (1 − r²)(1 − \|z\|²)/\|1 − r z\|² for real r, 1 − r z ≠ 0 |
| 3c | `T3c_sign_gap` | r = p^{−1/2}, z = p^{1/2−s}, p ≥ 2, pivot 1 − p^{−s} ≠ 0: defect > 0 ⇔ Re s > 1/2; = 0 ⇔ Re s = 1/2; < 0 ⇔ Re s < 1/2 |
| 3c | `pivot_ne_zero_of_re_ne_zero` | 1 − p^{−s} ≠ 0 whenever Re s ≠ 0 (so 3c is unconditional off Re s = 0) |
| 3d | `T3d_pivot`, `T3d_adjacent`, `T3d_local_ratio` | r_p z_p(s) = p^{−s}; 1 − r_p² p^{−s} = 1 − p^{−s−1}; the ratio equals (1 − p^{−s−1})/(1 − p^{−s}) |
| 4a | `T4a_contact_normal_form` | If Σ e^{−2δwᵢ}\|ηᵢ\|² = Σ\|ηᵢ\|² (both summable), then Σ tanh(δwᵢ)\|η̂ᵢ\|² = 0 with η̂ᵢ = √((1 + e^{−2δwᵢ})/2)·ηᵢ |
| 4b | `T4b_confinement` | The same hypothesis, plus wᵢ > 0 and η ≠ 0, gives δ = 0 (`T4_balance_at_zero`: the converse) |
| 4 | `T4_isometric_fixed_point_confinement` | On ℓ²(primes): **if** η ≠ 0, ζ := Z(ρ)η ∈ ℓ² (ζ_p = p^{1/2−ρ}η_p) and η = Wζ for **some** linear isometry W, **then** Re ρ = 1/2 |

**Independent exact-ℚ oracle** (`oracle_verify.py`: stdlib only, no shared code with the Lean module, 0 floats, 0 bare `assert`s). It runs 47,438 checks with 0 failures. Output is bit-identical across `-I -B`, `-I -O -B` and `-I -B -W error` (sha256 `b65d6afa…90e5`, R4 3/3). Coverage:
- J1: Pythagorean J(r) symmetric and orthogonal.
- J2: norm-defect identity on a ℚ × ℚ[i] grid.
- J3: the P538 Cayley match (§4).
- J4: sign gap computed exactly in ℚ(√p)[i], with r = p^{−1/2}, |z| = p^{1/2−σ} (2σ ∈ ℤ) and a rational unit-circle phase standing in for p^{−it}.
- T1: totient seam for n ≤ 2000, with φ computed by counting gcds.
- F1: finite-prime counter-check (§3, C4).

## 2. Steelman, and what the theorems actually say

- **3c is local and coordinate-only.** sgn(1 − |S_p|²) = sgn(1 − |p^{1/2−s}|²) = sgn(Re s − 1/2) is a fact about the modulus of p^{1/2−s}. It holds for every s and has nothing to do with ζ. It holds verbatim for any real "prime" q > 1 (see C3).
- **Theorem 4 is "an isometry composed with a strict contraction or expansion has no nonzero fixed vector".** For δ > 0, ‖W Z(ρ)η‖ = ‖Z(ρ)η‖ < ‖η‖ whenever η ≠ 0, and δ < 0 is symmetric. The tanh "contact normal form" is an exact but cosmetic rewriting of Σ(1 − p^{−2δ})|η_p|² = 0. The theorem is correct and the formalization is honest. Its whole force comes from the existence of η_ρ.
- **Steelman.** The architecture is a coherent scattering/Hilbert–Pólya-type template: build a fixed conservative (lossless) network W, load it with prime delays Z(s), and identify a transmission determinant with ζ(s)/ζ(s+1) times a unit. If that identification held, with ℓ² kernel vectors at every zero, the confinement would follow. Lax–Phillips/Pavlov–Faddeev, de Branges and Connes-type programmes share this shape. Their difficulty has always been the realization step, never the final positivity step.

## 3. Unverified load-bearing chasms (need pages 2+)

- **C1 — global isometric coupling and the identification Δ_phys = E·ζ(s)/ζ(s+1).** We need a single W, independent of s, that is a genuine isometry of ℓ²(ℙ) (or of a Hilbert space containing it), with Δ_phys(s) = E(s) b*(s) and E holomorphic and nonvanishing on 0 < Re s < 1. Two points make this the crux:
  - b*(s) = ζ(s)/ζ(s+1) = Σ φ(n) n^{−s−1} converges absolutely only for Re s > 1, as does the Euler product ∏(1 − p^{−s−1})/(1 − p^{−s}). On 0 < Re s ≤ 1, b* exists only as the meromorphic continuation, which is true since ζ(s+1) ≠ 0 for Re s ≥ 0. So "the primitive seam gives b* on Re s > 0" is analytic continuation of a known quotient. It does not give a new representation inside the strip.
  - Any proof that E is a unit across Re s = 1 must control 1/ζ-type growth there without assuming zero-free regions equivalent to the conclusion. The abstract's own wording, "Euler torsion used only on an absolute-convergence anchor", points to analytic continuation of a determinant identity. That needs trace-class (or regularized-determinant) control of W Z(s) − I in the strip. Z(s) = diag(p^{1/2−s}) is bounded on ℓ²(ℙ) only for Re s ≥ 1/2, and trace-class only for Re s > 3/2 (Σ_p p^{1/2−σ} < ∞). So Fredholm determinants det(I − WZ(s)) exist only in Re s > 3/2 without regularization. Regularization changes the zero set only by factors that must be proven to be units. **Unchecked.**
- **C2 — ℓ²-normalizability at an off-line zero.** "At a zeta zero this becomes a nonzero exact kernel state." Analytic continuation of a solution x_s of (B − Q)x_s = E₀ b* e₀ from Re s > 1 to s = ρ gives, at best, a formal coefficient vector. Theorem 4 needs η_ρ ∈ ℓ²(ℙ), η_ρ ≠ 0, *and* Z(ρ)η_ρ ∈ ℓ². For Re ρ < 1/2 the last condition is strictly stronger, because Z(ρ) amplifies by p^{1/2−Re ρ}. Kernel vectors produced by continuation typically decay only like the inlet data, and nothing on page 1 shows the needed decay. If η_ρ ∉ ℓ², the norm-balance identity is meaningless (both sides +∞ or undefined) and Theorem 4 says nothing. **Unchecked.**
- **C3 — Beurling and Davenport–Heilbronn falsification test.** Every step we could verify (Theorems 3 and 4, the local ratio, the sign gap, and the confinement) is valid verbatim for a **Beurling generalized prime system** {q_j > 1}, with p ↦ q_j and log p ↦ log q_j > 0. Beurling systems whose zeta function has zeros off the critical line exist; Diamond–Montgomery–Vorhauer (Math. Ann. 2006) give ones with integer counting N(x) = cx + O(x^θ), θ < 1. So a correct proof must use integer arithmetic somewhere in C1/C2, and page 1 never says where. Candidates are the "Pascal–Fibonacci rectification" and the totient seam. But φ(n)/n = ∏(1 − 1/p) and Σ_{d∣n} μ(d)/d = φ(n)/n are purely multiplicative and also hold for Beurling integers. The area law is generic calculus. The manuscript must exhibit an *additive* input (e.g. the functional equation, or the integer lattice in an essential way) that fails for Beurling systems with off-line zeros. The Davenport–Heilbronn function (functional equation, no Euler product, off-line zeros) is the dual test: a construction that does not use the Euler product in the strip must explain why it cannot be run on DH-type L-combinations. **Not addressable without pages 2+.**
- **C4 — finite truncations (checked, negative).** For every finite prime set the truncated product b_N(s) = ∏_{p≤P}(1 − p^{−s−1})/(1 − p^{−s}) has zeros only where some |p^{−s−1}| = 1, i.e. on Re s = −1. It has poles only on Re s = 0, and the two lines never coincide. Oracle F1: 46 primes < 200, 277 rational σ ∈ [−3, 3] with denominator ≤ 12, plus exact lower bounds |1 − p^{−s−1}| ≥ 1 − p^{−3/2} > 0 on Re s = 1/2. So no finite stage of the prime-cell network carries a kernel state near Re s = 1/2: zeta zeros in the strip appear only in the limit. That is exactly where C1/C2 live. Any argument that runs stage-by-stage and passes to a limit must prove that the limit of kernel states is nonzero and stays in ℓ².
- **C5 — half-density eigenvalue (minor).** λ(s) = −i(s − 1/2) is real iff Re s = 1/2. That is true but definitional: the power functions u^{−s/2} are generalized eigenfunctions of the dilation generator, not L² eigenvectors. So self-adjointness (Stone) implies nothing about which s are "allowed". It sets coordinates only.

## 4. Turn-0 interposition (SOP-19) — `interpose.json`

The auto-matcher hit 2/7 pillars:
- `pure_math_formal`, via `spectral_inertia_duality` ("schur complement", "zeta").
- `architecture_silicon`, via `recurrent_loop_state_transport` ("cayley", "fixed point").

Its RAG top hits were generic exact-operator tracks (S89/S90 heritage, Foundation-0/ramanujan, S85 mesh). The auto-matcher **missed** `physical_engineering`, as it did for the original P538 run.

Exact-operator matches found by hand and checked in the oracle:
- **P538 passive Cayley–Schur (exact, J3).** The prime cell is a scalar instance of I − S†S = 2(I + Ỹ†)⁻¹(Ỹ + Ỹ†)(I + Ỹ)⁻¹, with admittance Ỹ = κ·(1 − z)/(1 + z) and κ = (1 + r)/(1 − r) > 0. Then S = (1 − Ỹ)/(1 + Ỹ) = (z − r)/(1 − r z), and 1 − |S|² = 4 Re Ỹ/|1 + Ỹ|². Passivity, Re Ỹ ≥ 0, holds iff |z| ≤ 1 iff Re s ≥ 1/2. Checked exactly at 1,280 (r, z) points, 2 checks each (2,560 checks).
- **C1 + C2 + C8 Schur complement (structural only).** An inlet-one state (B − Q)x = c·e₀ with x₀ = 1 is Schur-complement elimination of interior nodes, Λ₂ = L_BB − L_BI L_II⁻¹ L_IB: the inlet response equals the reciprocal of the Schur complement on the inlet. No exact-operator transfer is possible without the paper's B and Q.

## 5. Reproduce

```
cd scratch/erdos_portal/daze_portal/lean && lake build && lake env lean Audit.lean
lake env leanchecker --fresh DazeBackbone.Basic
cd /tmp && for m in "-I -B" "-I -O -B" "-I -B -W error"; do python3 $m ~/Projects/expedition/scratch/erdos_portal/daze_portal/oracle_verify.py | sha256sum; done
```
