import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.IsogenyEstimateStatement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.IsogenyAssembly

noncomputable section

def ExistsLatticeOfCyclicSubgroup : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), IsLeg W l → StableCyclic W N → 1 ≤ N →
      ∃ (ι : AlgebraicClosure K →+* ℂ) (Λ : Lat (ι l)), Λ.N = N ∧
        ∃ (K1 : Type) (_ : Field K1) (_ : NumberField K1) (ι1 : K1 →+* ℂ) (l1 : K1)
          (r : Fin 3 → K1), ι1 l1 = ι l ∧
          Λ.fc 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι1 (r i))) ∧
          Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K

def HeightMapInvariant : Prop :=
  ∀ (F E : Type) [Field F] [CharZero F] [Field E] [CharZero E] (φ : F →+* E) (x : F),
    hgt (φ x) = hgt x

def HtRoots : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.fc 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
      Height.logHeight (hvec l1 r) / (Module.finrank ℚ K1 : ℝ) ≤
        3 * hgt l1 + 13 * Real.log (Λ.N : ℝ) + 143 / 10

def IsogenyEstimateAssembly : Prop := AuxiliaryFunctionExists₂ → ZeroEstimateStatement → U.U4 → ExistsLatticeOfCyclicSubgroup → HeightMapInvariant → HtRoots → IEp

def AsmStep : Prop := Step → IEp → BoundL → BoundLog → ExplicitIsogenyEstimate

def AsmTop : Prop :=
  AuxiliaryFunctionExists₂ → ZeroEstimateStatement → U.U4 → ExistsLatticeOfCyclicSubgroup → HeightMapInvariant → HtRoots → Step → BoundL → BoundLog → ExplicitIsogenyEstimate

open IntermediateField in
theorem absolute_height_nonneg {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ hgt x := by
  unfold hgt NumberField.absLogHeight₁ NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.log_nonneg (Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity))
  · simp

theorem one_lt_log_six : (1 : ℝ) < Real.log 6 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem isogenyEstimateAssembly_holds : IsogenyEstimateAssembly := by
  intro hAUX hyp357 hU4 hLat hHgt hHt K _ _ W _ N l hleg hcm hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, hΛN, K1, _, _, ι1, l1, r, hl1, hg, hd1⟩ := hLat K W N l hleg hst hN
  have hhl : hgt l1 = hgt l := by
    rw [← hHgt K1 ℂ ι1 l1, hl1, hHgt _ ℂ ι l]
  have hnn : 0 ≤ hgt l := absolute_height_nonneg l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have hd1R : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd1
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNR
  have hlog6N : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have h6 := one_lt_log_six
  have hH : 26 ≤ 3 * hgt l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [hlog6N]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * hgt l + 26 * Real.log (6 * (N : ℝ))) ≤
      (isogenyEstimateParam (Module.finrank ℚ K) (hgt l) N : ℝ) := Nat.le_ceil _
  have hh0 : h0 l1 Λ.N = 3 * hgt l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [h0, hhl, hΛN]
  generalize hℓ : isogenyEstimateParam (Module.finrank ℚ K) (hgt l) N = ℓ at hceil ⊢
  have h46R : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have h46 : 46000 ≤ ℓ := by exact_mod_cast h46R
  have h1000 : 1000 * (Module.finrank ℚ K1 : ℝ) * h0 l1 Λ.N ≤ ℓ := by
    rw [hh0]; nlinarith
  have hht : Height.logHeight (hvec l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ h0 l1 Λ.N := by
    have := hHt (ι l) Λ K1 ι1 l1 r hl1 hg
    rw [hh0]; rw [hΛN, hhl] at this
    rw [hlog6N]; linarith
  obtain ⟨F, hF0, hTwoTorsionFieldDegreeLe, hFk⟩ := hAUX (ι l) Λ ℓ K1 ι1 l1 r hl1 hg hht h1000 h46
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have hF'0 : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have hF'deg : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < DegreeParameter ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (hTwoTorsionFieldDegreeLe i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have hline : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra hne
    exact hcm (hU4 K W l hleg ι Λ.L1 Λ.legendre β hβ fun n hn => hne ⟨n, hn⟩)
  have hZ := hyp357 (ι l) Λ (DegreeParameter ℓ) (VanishingOrderParameter ℓ) (nine_mul_degree_sq_add_one_lt_vanishingOrder ℓ (by omega)) _ hF'0 hF'deg hFk hline
  rw [hΛN] at hZ
  exact hZ.trans (zero_le ℓ (by omega))

theorem explicitIsogenyEstimate_step_holds : AsmStep := fun hS hI hL hB => hS hI hL hB

theorem asmTop : AsmTop := fun hA hZ hU hL hH hR hS hBL hBG =>
  explicitIsogenyEstimate_step_holds hS (isogenyEstimateAssembly_holds hA hZ hU hL hH hR) hBL hBG

end

end IsogenyEstimate.TranscendenceArgument.IsogenyAssembly
