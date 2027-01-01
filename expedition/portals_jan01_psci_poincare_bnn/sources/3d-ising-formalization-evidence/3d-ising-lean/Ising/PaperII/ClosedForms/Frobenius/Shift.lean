import Ising.PaperII.ClosedForms.Frobenius.Definitions
import Ising.PaperII.Automata.TransitionSystems.Cartier

/-!
# Stage NoGoC, part C-e: extraction along the ray `(n, dn, …, dn)`

A symbol `P(t, z)` with Laurent-polynomial coefficients in `m` angles becomes an ordinary
polynomial `Q(X_0, …, X_m)` after the substitution `t = X_0 (X_1 ⋯ X_m)^d`, `z_i = X_i`, and the
constant term in the angles of the coefficient of `tⁿ` becomes the coefficient of the monomial
with exponent `(n, dn, …, dn)`. This file contains the two facts about that ray which do not
involve the symbol:

* `noGoC_diag m d n`: the exponent `(n, dn, …, dn)`; it is linear in `n`
  (`noGoC_diag_two_mul`);
* `noGoC_isAuto_diag`: if an array on `ℕ^(m+1)` has a finite binary kernel, so has its
  restriction `n ↦ g(n, dn, …, dn)` to the ray (the kernel of the restriction consists of
  restrictions of kernel elements to the parallel rays `(n, dn + q, …, dn + q)`, `q ≤ d`);
* `noGoC_rational_diag_isAuto`: the coefficients along the ray of a rational power series
  `F = N / Q`, `Q(0) = 1`, with integer coefficients are `2`-automatic modulo every `2^k`
  (stage AL, `cubAL_rational_gen_of_mul`).
-/

set_option autoImplicit false

namespace Ising3D

/-- The exponent `(n, dn, …, dn)` of the monomial `X_0^n (X_1 ⋯ X_m)^(dn)`. -/
noncomputable def noGoC_diag (m d n : ℕ) : Fin (m + 1) →₀ ℕ :=
  Finsupp.cons n (Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ d * n)

/-- The first entry of `(n, dn, …, dn)`. -/
theorem noGoC_diag_zero (m d n : ℕ) : noGoC_diag m d n 0 = n :=
  Finsupp.cons_zero _ _

/-- The other entries of `(n, dn, …, dn)`. -/
theorem noGoC_diag_succ (m d n : ℕ) (i : Fin m) : noGoC_diag m d n i.succ = d * n := by
  rw [noGoC_diag, Finsupp.cons_succ]
  rfl

/-- The exponent `(n, dn, …, dn)` at `n = 0` is `0`. -/
theorem noGoC_diag_eq_zero (m d : ℕ) : noGoC_diag m d 0 = 0 := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [noGoC_diag_zero, Finsupp.zero_apply]
  · rw [noGoC_diag_succ, mul_zero, Finsupp.zero_apply]

/-- The exponent `(n, dn, …, dn)` is linear in `n`: at `2j` it is twice the exponent at `j`. -/
theorem noGoC_diag_two_mul (m d j : ℕ) : noGoC_diag m d (2 * j) = 2 • noGoC_diag m d j := by
  ext i
  refine Fin.cases ?_ (fun l ↦ ?_) i
  · rw [Finsupp.smul_apply, noGoC_diag_zero, noGoC_diag_zero, smul_eq_mul]
  · rw [Finsupp.smul_apply, noGoC_diag_succ, noGoC_diag_succ, smul_eq_mul]
    ring

/-- Restriction to the ray `(n, dn, …, dn)` preserves finiteness of the binary kernel. -/
theorem noGoC_isAuto_diag {R : Type*} (m d : ℕ) {g : (Fin (m + 1) → ℕ) → R}
    (hg : cubAL_IsAuto g) :
    cubAL_IsAuto (cubAL_ofSeq fun n ↦ g fun i ↦ noGoC_diag m d n i) := by
  rw [cubAL_isAuto_ofSeq_iff]
  have hfin : (Set.range fun x : cubAL_kernel g × Fin (d + 1) ↦
      fun n : ℕ ↦ x.1.1 (Fin.cons n fun _ : Fin m ↦ d * n + (x.2 : ℕ))).Finite := by
    have : Finite (cubAL_kernel g) := hg.to_subtype
    exact Set.finite_range _
  refine hfin.subset ?_
  rintro s ⟨e, r, hr, rfl⟩
  have hq : d * r / 2 ^ e < d + 1 := by
    refine Nat.lt_succ_of_le (Nat.div_le_of_le_mul ?_)
    rw [mul_comm (2 ^ e) d]
    exact Nat.mul_le_mul_left d hr.le
  refine ⟨(⟨fun x ↦ g fun i ↦ 2 ^ e * x i +
      (Fin.cons r fun _ : Fin m ↦ d * r % 2 ^ e : Fin (m + 1) → ℕ) i,
        ⟨e, Fin.cons r fun _ : Fin m ↦ d * r % 2 ^ e, fun i ↦ ?_, rfl⟩⟩, ⟨d * r / 2 ^ e, hq⟩), ?_⟩
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.cons_zero]
      exact hr
    · rw [Fin.cons_succ]
      exact Nat.mod_lt _ (by positivity)
  · funext n
    simp only
    congr 1
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [Fin.cons_zero, Fin.cons_zero, noGoC_diag_zero]
    · rw [Fin.cons_succ, Fin.cons_succ, noGoC_diag_succ]
      have h := Nat.div_add_mod (d * r) (2 ^ e)
      calc 2 ^ e * (d * n + d * r / 2 ^ e) + d * r % 2 ^ e
          = d * (2 ^ e * n) + (2 ^ e * (d * r / 2 ^ e) + d * r % 2 ^ e) := by ring
        _ = d * (2 ^ e * n + r) := by rw [h]; ring

/-- The coefficients of a rational power series `F = N / Q` (that is `Q F = N`, `Q(0) = 1`) with
integer coefficients along the ray `(n, dn, …, dn)` are `2`-automatic modulo every `2^k`. -/
theorem noGoC_rational_diag_isAuto (m d : ℕ) (N Q : MvPolynomial (Fin (m + 1)) ℤ)
    (hQ : MvPolynomial.constantCoeff Q = 1) (F : MvPowerSeries (Fin (m + 1)) ℤ)
    (hF : (Q : MvPowerSeries (Fin (m + 1)) ℤ) * F = N) (k : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n ↦
      ((MvPowerSeries.coeff (noGoC_diag m d n) F : ℤ) : ZMod (2 ^ k))) := by
  have h1 : cubAL_IsAuto (fun x : Fin (m + 1) → ℕ ↦
      ((cubAL_coeffArray F x : ℤ) : ZMod (2 ^ k))) :=
    cubAL_isAuto_of_gen _ _ (cubAL_rational_gen_of_mul hQ k hF)
  have h2 := noGoC_isAuto_diag m d h1
  have e : (fun n ↦ ((MvPowerSeries.coeff (noGoC_diag m d n) F : ℤ) : ZMod (2 ^ k))) =
      fun n ↦ ((cubAL_coeffArray F (fun i ↦ noGoC_diag m d n i) : ℤ) : ZMod (2 ^ k)) := by
    funext n
    rw [cubAL_coeffArray, Finsupp.equivFunOnFinite_symm_coe]
  rw [e]
  exact h2

end Ising3D
