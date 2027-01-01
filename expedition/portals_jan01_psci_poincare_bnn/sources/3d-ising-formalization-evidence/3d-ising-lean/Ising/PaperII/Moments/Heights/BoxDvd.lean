import Ising.PaperII.Moments.Heights.Box
import Ising.PaperII.Moments.Heights.Graph
import Ising.PaperII.Moments.Transforms.Euler
import Ising.Shared.Foundations.BoxSplit

/-!
# Stage ExAE: divisibility of the finite-volume moment polynomials by `(1 - w)^n`

The finite-volume step of the proof of Theorem ons:height (a) of `cubic_ising_onsager.tex`
(tex 563-565, proof at tex 3910-3916), for a finite region `Λ ⊂ ℤ³` with free boundary instead
of a torus.

By the spin-sum identity (`exAE_gr_spin_sum`) and `(1-ζ)² = (1-4ξ)(1+ζ)²` for the Catalan series
`ζ(ξ)`, the folded series `G_Λ(ξ) = Q_Λ(w, ζ(ξ)) / (1+ζ(ξ))^N` is the polynomial
`2^{-|E|} Σ_{A ⊆ E} (1-w)^{|A|} (1+w)^{|E|-|A|} (1-4ξ)^{|∂A|/2}` (the analogue of `W_L` in
(ons:fold-product)), where `∂A` is the set of sites of odd degree in the bond set `A`. Since
`|∂A|/2 ≤ |A|`, the coefficient of `ξ^k` is divisible by `(1-w)^k`. By the transform
(field:D-transform) the coefficient of `ξ^n` of `-(ξ/N) ∂_ξ log G_Λ` is `C_{Λ,n}`; hence

* `exAE_boxC_dvd`: `(1 - w)^n ∣ C_{Λ,n}(w)` in `ℚ[w]` for every nonempty `Λ` and `n ≥ 1`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

/-- The cut count of the library is the cut count of the bond graph of `Λ`. -/
theorem exAE_box_cut_eq (Λ S : Finset Site) :
    exAE_gr_cut (bonds Λ) (fun b ↦ b.1) (fun b ↦ b.1 + unitVec b.2) S = cutCount Λ S := rfl

/-- Half the number of sites of `Λ` of odd degree in the bond set `A`. -/
def exAE_boxHalf (Λ : Finset Site) (A : Finset (Site × Fin 3)) : ℕ :=
  exAE_gr_odd Λ A (fun b ↦ b.1) (fun b ↦ b.1 + unitVec b.2) / 2

/-- The folded polynomial
`G_Λ(ξ) = 2^{-|E|} Σ_{A ⊆ E} (1-w)^{|A|} (1+w)^{|E|-|A|} (1-4ξ)^{|∂A|/2} ∈ ℚ[w][ξ]`, `E` the set of
bonds of `Λ`. -/
def exAE_boxGpoly (Λ : Finset Site) : Polynomial (Polynomial ℚ) :=
  Polynomial.C (Polynomial.C ((2 : ℚ) ^ (bonds Λ).card)⁻¹) *
    ∑ A ∈ (bonds Λ).powerset,
      Polynomial.C ((1 - Polynomial.X) ^ A.card *
        (1 + Polynomial.X) ^ ((bonds Λ).card - A.card)) *
        (1 - Polynomial.C 4 * Polynomial.X) ^ exAE_boxHalf Λ A

/-- `G_Λ` as a power series in `ξ`. -/
theorem exAE_boxGpoly_coe (Λ : Finset Site) :
    ((exAE_boxGpoly Λ : Polynomial (Polynomial ℚ)) : PowerSeries (Polynomial ℚ)) =
      C (Polynomial.C ((2 : ℚ) ^ (bonds Λ).card)⁻¹) *
        ∑ A ∈ (bonds Λ).powerset,
          C ((1 - Polynomial.X) ^ A.card * (1 + Polynomial.X) ^ ((bonds Λ).card - A.card)) *
            (1 - 4 * X) ^ exAE_boxHalf Λ A := by
  rw [exAE_boxGpoly, Polynomial.coe_mul, Polynomial.coe_C,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun A _ ↦ ?_)
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, map_ofNat]

/-- `Q_Λ(w, ζ(ξ)) = Σ_{S ⊆ Λ} ζ(ξ)^{|S|} w^{cut_Λ(S)}`, `ζ` the Catalan series. -/
theorem exAE_boxQ_subst (Λ : Finset Site) :
    (exAE_boxQ Λ).subst (exAA_catR (Polynomial ℚ)) =
      ∑ S ∈ Λ.powerset, exAA_catR (Polynomial ℚ) ^ S.card *
        (C Polynomial.X : PowerSeries (Polynomial ℚ)) ^ cutCount Λ S := by
  have hs := exAA_catR_hasSubst (Polynomial ℚ)
  rw [← coe_substAlgHom hs, exAE_boxQ, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, coe_substAlgHom hs, subst_pow hs, subst_X hs, mul_comm]
  congr 1
  rw [← map_pow]
  exact subst_C _

/-- Folding: for a set `A` of bonds of `Λ`,
`(1-ζ)^{|∂A|} (1+ζ)^{N-|∂A|} = (1-4ξ)^{|∂A|/2} (1+ζ)^N`, because `|∂A|` is even and
`(1-ζ)² = (1-4ξ)(1+ζ)²`. -/
theorem exAE_box_fold (Λ : Finset Site) (A : Finset (Site × Fin 3)) (hA : A ⊆ bonds Λ) :
    (1 - exAA_catR (Polynomial ℚ)) ^
        exAE_gr_odd Λ A (fun b ↦ b.1) (fun b ↦ b.1 + unitVec b.2) *
      (1 + exAA_catR (Polynomial ℚ)) ^
        (Λ.card - exAE_gr_odd Λ A (fun b ↦ b.1) (fun b ↦ b.1 + unitVec b.2)) =
      (1 - 4 * X) ^ exAE_boxHalf Λ A * (1 + exAA_catR (Polynomial ℚ)) ^ Λ.card := by
  obtain ⟨h, hh⟩ := exAE_gr_odd_even Λ A (fun b ↦ b.1) (fun b ↦ b.1 + unitVec b.2)
    (fun e he ↦ (mem_bonds_iff.1 (hA he)).1) (fun e he ↦ (mem_bonds_iff.1 (hA he)).2)
  have hle : exAE_gr_odd Λ A (fun b ↦ b.1) (fun b ↦ b.1 + unitVec b.2) ≤ Λ.card :=
    Finset.card_filter_le _ _
  have hhalf : exAE_boxHalf Λ A = h := by
    rw [exAE_boxHalf, hh]
    omega
  have hN : 2 * h + (Λ.card - (h + h)) = Λ.card := by omega
  rw [hhalf, hh]
  have h1 : (1 - exAA_catR (Polynomial ℚ)) ^ (h + h) =
      (1 - 4 * X) ^ h * (1 + exAA_catR (Polynomial ℚ)) ^ (2 * h) := by
    rw [← two_mul, pow_mul, exAA_catR_sq, mul_pow, ← pow_mul]
  have h2 : (1 + exAA_catR (Polynomial ℚ)) ^ Λ.card =
      (1 + exAA_catR (Polynomial ℚ)) ^ (2 * h) *
        (1 + exAA_catR (Polynomial ℚ)) ^ (Λ.card - (h + h)) := by
    rw [← pow_add, hN]
  rw [h1, h2]
  ring

/-- **The folded series.** `G_Λ(ξ) (1+ζ(ξ))^N = Q_Λ(w, ζ(ξ))`, `N = |Λ|`: the spin-sum identity
after the substitution of the Catalan series. -/
theorem exAE_boxGpoly_spec (Λ : Finset Site) :
    ((exAE_boxGpoly Λ : Polynomial (Polynomial ℚ)) : PowerSeries (Polynomial ℚ)) *
        (1 + exAA_catR (Polynomial ℚ)) ^ Λ.card =
      (exAE_boxQ Λ).subst (exAA_catR (Polynomial ℚ)) := by
  have hg := exAE_gr_spin_sum (R := PowerSeries (Polynomial ℚ)) Λ (bonds Λ) (fun b ↦ b.1)
    (fun b ↦ b.1 + unitVec b.2) (fun e he ↦ (mem_bonds_iff.1 he).1)
    (fun e he ↦ (mem_bonds_iff.1 he).2) (C Polynomial.X) (exAA_catR (Polynomial ℚ))
  simp only [exAE_box_cut_eq] at hg
  rw [← exAE_boxQ_subst] at hg
  have h2 : C (Polynomial.C ((2 : ℚ) ^ (bonds Λ).card)⁻¹) *
      (2 : PowerSeries (Polynomial ℚ)) ^ (bonds Λ).card = 1 := by
    have h0 : ((2 : ℚ) ^ (bonds Λ).card)⁻¹ * (2 : ℚ) ^ (bonds Λ).card = 1 :=
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
    have h1 : (2 : PowerSeries (Polynomial ℚ)) = C (Polynomial.C (2 : ℚ)) := by
      rw [map_ofNat, map_ofNat]
    rw [h1, ← map_pow, ← map_pow, ← map_mul, ← map_mul, h0, map_one, map_one]
  rw [exAE_boxGpoly_coe, mul_assoc, Finset.sum_mul]
  have hsum : ∑ A ∈ (bonds Λ).powerset,
      C ((1 - Polynomial.X) ^ A.card * (1 + Polynomial.X) ^ ((bonds Λ).card - A.card)) *
        (1 - 4 * X) ^ exAE_boxHalf Λ A * (1 + exAA_catR (Polynomial ℚ)) ^ Λ.card =
      (2 : PowerSeries (Polynomial ℚ)) ^ (bonds Λ).card *
        (exAE_boxQ Λ).subst (exAA_catR (Polynomial ℚ)) := by
    rw [hg]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [mul_assoc, ← exAE_box_fold Λ A (Finset.mem_powerset.1 hA)]
    simp only [map_mul, map_pow, map_sub, map_add, map_one]
  rw [hsum, ← mul_assoc, h2, one_mul]

/-- `G_Λ` has constant coefficient `1`. -/
theorem exAE_boxGpoly_constantCoeff (Λ : Finset Site) :
    constantCoeff ((exAE_boxGpoly Λ : Polynomial (Polynomial ℚ)) :
      PowerSeries (Polynomial ℚ)) = 1 := by
  have h := congrArg constantCoeff (exAE_boxGpoly_spec Λ)
  rw [map_mul, map_pow, map_add, map_one, exAA_catR_constantCoeff, add_zero, one_pow, mul_one,
    ← coeff_zero_eq_constantCoeff_apply (R := Polynomial ℚ) (φ := (exAE_boxQ Λ).subst _),
    exAA_coeff_subst (exAA_catR (Polynomial ℚ)) (exAE_boxQ Λ)
      (exAA_catR_constantCoeff (Polynomial ℚ)) 0 0 le_rfl] at h
  simpa [exAE_boxQ_constantCoeff] using h

/-- The coefficient of `ξ^k` in `(1 - 4ξ)^h` vanishes for `k > h`. -/
theorem exAE_box_coeff_pow_eq_zero (h k : ℕ) (hk : h < k) :
    ((1 - Polynomial.C 4 * Polynomial.X : Polynomial (Polynomial ℚ)) ^ h).coeff k = 0 := by
  refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hk)
  refine Polynomial.natDegree_pow_le.trans ?_
  have h1 : (1 - Polynomial.C 4 * Polynomial.X : Polynomial (Polynomial ℚ)).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_one]
      exact Nat.zero_le _
    · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  calc h * _ ≤ h * 1 := Nat.mul_le_mul_left h h1
    _ = h := mul_one h

/-- The coefficient of `ξ^k` in `G_Λ` is divisible by `(1 - w)^k`: a bond set `A` has at most
`2|A|` sites of odd degree. -/
theorem exAE_boxGpoly_dvd (Λ : Finset Site) (k : ℕ) :
    (1 - Polynomial.X : Polynomial ℚ) ^ k ∣
      coeff k ((exAE_boxGpoly Λ : Polynomial (Polynomial ℚ)) : PowerSeries (Polynomial ℚ)) := by
  rw [Polynomial.coeff_coe, exAE_boxGpoly, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  refine Dvd.dvd.mul_left (Finset.dvd_sum fun A _ ↦ ?_) _
  rw [Polynomial.coeff_C_mul]
  by_cases hk : k ≤ exAE_boxHalf Λ A
  · have hA : exAE_boxHalf Λ A ≤ A.card := by
      have := exAE_gr_odd_le Λ A (fun b ↦ b.1) (fun b ↦ b.1 + unitVec b.2)
      rw [exAE_boxHalf]
      omega
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow _ (hk.trans hA)) _) _
  · rw [exAE_box_coeff_pow_eq_zero _ _ (not_le.1 hk), mul_zero]
    exact dvd_zero _

/-- `G_Λ · G_Λ⁻¹ = 1`. -/
theorem exAE_boxGpoly_mul_inv (Λ : Finset Site) :
    ((exAE_boxGpoly Λ : Polynomial (Polynomial ℚ)) : PowerSeries (Polynomial ℚ)) *
      invOfUnit ((exAE_boxGpoly Λ : Polynomial (Polynomial ℚ)) : PowerSeries (Polynomial ℚ)) 1 =
        1 :=
  mul_invOfUnit _ _ (by rw [exAE_boxGpoly_constantCoeff, Units.val_one])

/-- **Finite-volume divisibility.** For every nonempty finite region `Λ` and `n ≥ 1`,
`(1 - w)^n` divides `C_{Λ,n}(w)` in `ℚ[w]`. -/
theorem exAE_boxC_dvd (Λ : Finset Site) (hΛ : Λ.Nonempty) (n : ℕ) (hn : 1 ≤ n) :
    (1 - Polynomial.X : Polynomial ℚ) ^ n ∣ exAE_boxC Λ n := by
  set R := Polynomial ℚ with hR
  set G : PowerSeries R := ((exAE_boxGpoly Λ : Polynomial R) : PowerSeries R) with hG
  set cat : PowerSeries R := exAA_catR R with hcat
  -- `E = -ξ G' G⁻¹`, so that `D = E / N`
  set E : PowerSeries R := -(X * d⁄dX G * invOfUnit G 1) with hE
  have hEG : E * G = -(X * d⁄dX G) := by
    rw [hE]
    linear_combination (-(X * d⁄dX G)) * exAE_boxGpoly_mul_inv Λ
  have hNq : (Λ.card : ℚ) ≠ 0 := by exact_mod_cast hΛ.card_pos.ne'
  have hc : (Λ.card : PowerSeries R) * C (Polynomial.C ((Λ.card : ℚ)⁻¹)) = 1 := by
    rw [← map_natCast (C (R := R)), ← map_natCast (Polynomial.C (R := ℚ)),
      ← map_mul, ← map_mul, mul_inv_cancel₀ hNq, map_one, map_one]
  set D : PowerSeries R := C (Polynomial.C ((Λ.card : ℚ)⁻¹)) * E with hD
  have hDG : (Λ.card : PowerSeries R) * (D * G) = -(X * d⁄dX G) := by
    rw [hD]
    linear_combination (E * G) * hc + hEG
  have hNR : ∀ a : R, (Λ.card : R) * a = 0 → a = 0 := by
    intro a ha
    have hne : (Λ.card : R) ≠ 0 := by
      rw [← map_natCast (Polynomial.C (R := ℚ)), Ne, Polynomial.C_eq_zero]
      exact hNq
    exact (mul_eq_zero.1 ha).resolve_left hne
  -- the transform (field:D-transform)
  have hT := exAA_D_transform Λ.card hNR (exAE_boxQ Λ) (exAE_boxRho Λ) G D
    (exAE_boxQ_constantCoeff Λ) (exAE_boxRho_spec Λ hΛ) (exAE_boxGpoly_spec Λ) hDG
  have hs := exAA_catR_hasSubst R
  have hneg : -(exAE_boxRho Λ) =
      PowerSeries.mk fun m ↦ if m = 0 then 0 else exAE_boxq Λ m := by
    ext m
    rw [coeff_mk, map_neg]
    split_ifs with hm
    · rw [hm, exAE_boxRho_coeff_zero, neg_zero]
    · rfl
  have hsub : (PowerSeries.mk fun m ↦ if m = 0 then 0 else exAE_boxq Λ m).subst cat =
      -((exAE_boxRho Λ).subst cat) := by
    rw [← hneg, ← coe_substAlgHom hs, map_neg]
  have hDeq : D = cat * exAA_catInvR R + (1 + cat) * exAA_catInvR R *
      (PowerSeries.mk fun m ↦ if m = 0 then 0 else exAE_boxq Λ m).subst cat := by
    rw [hsub]
    linear_combination (-D) * exAA_catInvR_mul R + exAA_catInvR R * hT
  have hcoeff : coeff n D = exAE_boxC Λ n := by
    rw [hDeq]
    exact exAA_C_transform (exAE_boxq Λ) n hn
  -- divisibility of the coefficients of `E = N D`
  have hdvd := exAE_ld_dvd (1 - Polynomial.X : R) G E (exAE_boxGpoly_constantCoeff Λ)
    (exAE_boxGpoly_dvd Λ) hEG n
  rw [← hcoeff, hD, coeff_C_mul]
  exact Dvd.dvd.mul_left hdvd _

end

end Ising3D
