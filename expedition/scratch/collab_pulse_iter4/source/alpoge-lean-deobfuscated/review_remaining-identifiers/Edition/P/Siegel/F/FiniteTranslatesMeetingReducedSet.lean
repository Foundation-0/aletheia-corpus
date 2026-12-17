/- Reading edition
Shows that only finitely many group translates of a special domain meet the c-reduced
Siegel region, using integer-to-real matrix casts, symplectic transport of the complex
structure and metric, and trace identities.
-/

import Mathlib
import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds
import P.Siegel.C.ComplexStructureOfSiegelPoints
import P.Siegel.R.RationalSymplecticActionOnSiegelSpace
import P.Siegel.R.RealSpanUniformizationLemmas
import P.Siegel.T.TraceFormProjectionStructure
import P.Siegel.L.LocalStructureOfWeaklySpecialLoci
import P.Siegel.L.LieDomainTransportBySymplecticConjugation
import P.Siegel.R.ReducedMetricComplexStructureBounds
import P.Siegel.T.TraceBoundForIntegerMatrixFamilies
import P.Siegel.C.CommutantHodgeConjugationInvariance
import P.Siegel.F.FinitelyManySubalgebrasOfBoundedLevel

set_option autoImplicit false
namespace Siegel2
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma toR_intToRat_eq_intMatrixToReal3 (M : MatrixFamily g ℤ) : toR (intToRat M) = intMatrixToReal2 M := by
  ext i j; simp [toR, intToRat, intMatrixToReal2]

private lemma intToReal_mul (A B : MatrixFamily g ℤ) : intMatrixToReal2 (A * B) = intMatrixToReal2 A * intMatrixToReal2 B := by
  ext i j; simp [intMatrixToReal2, Matrix.mul_apply]

private lemma intToRat_mul (A B : MatrixFamily g ℤ) : intToRat (A * B) = intToRat A * intToRat B := by
  ext i j; simp [intToRat, Matrix.mul_apply]

private lemma toReal_mul2 (A B : MatrixFamily g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma intToReal_one : intMatrixToReal2 (1 : MatrixFamily g ℤ) = 1 := by
  ext i j; simp [intMatrixToReal2, Matrix.one_apply]

private lemma intToRat_one : intToRat (1 : MatrixFamily g ℤ) = 1 := by
  ext i j; simp [intToRat, Matrix.one_apply]

private lemma intToReal_transpose3 (A : MatrixFamily g ℤ) : intMatrixToReal2 Aᵀ = (intMatrixToReal2 A)ᵀ := by
  ext i j; simp [intMatrixToReal2]

private lemma intToReal_J : intMatrixToReal2 (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [intMatrixToReal2, Matrix.J, Matrix.one_apply]

private lemma val_mul_val_inv2 (γ : SubFamily g) : γ.1 * (γ⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel γ)

private lemma val_inv_mul_val2 (γ : SubFamily g) : (γ⁻¹).1 * γ.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel γ)

private lemma exists_nat_multiple (q : MatrixFamily g ℚ) : ∃ (d : ℕ) (z : MatrixFamily g ℤ), 0 < d ∧ intToRat z = (d : ℚ) • q := by
  classical
  let d : ℕ := ∏ p, ∏ r, (q p r).den
  have hd : 0 < d := Finset.prod_pos fun p _ => Finset.prod_pos fun r _ => (q p r).den_pos
  refine ⟨d, Matrix.of fun p r => ((d / (q p r).den : ℕ) : ℤ) * (q p r).num, hd, ?_⟩
  ext p r
  have hdvd : (q p r).den ∣ d := dvd_trans (Finset.dvd_prod_of_mem (fun r => (q p r).den) (Finset.mem_univ r))
    (Finset.dvd_prod_of_mem (fun p => ∏ r, (q p r).den) (Finset.mem_univ p))
  have hden : ((q p r).den : ℚ) ≠ 0 := by exact_mod_cast (q p r).den_ne_zero
  have hk : ((d / (q p r).den : ℕ) : ℚ) = (d : ℚ) / (q p r).den := Nat.cast_div hdvd hden
  simp only [intToRat, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast, hk]
  rw [← Rat.mul_den_eq_num]
  field_simp

private lemma exists_integral_spanning_set (𝔷 : Lie g) : ∃ F₀ : Finset (MatrixFamily g ℤ), (∀ z ∈ F₀, intMatrixToReal2 z ∈ project2 𝔷) ∧
    project2 𝔷 ≤ Submodule.span ℝ (intMatrixToReal2 '' (F₀ : Set (MatrixFamily g ℤ))) := by
  classical
  let S : Set (MatrixFamily g ℤ) := {z | intToRat z ∈ 𝔷}
  have hle : project2 𝔷 ≤ Submodule.span ℝ (intMatrixToReal2 '' S) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨d, z, hd, hz⟩ := exists_nat_multiple q
    have hzMemS : z ∈ S := by
      show intToRat z ∈ 𝔷
      rw [hz]; exact 𝔷.smul_mem _ hq
    have hdR : (d : ℝ) ≠ 0 := by positivity
    have : intMatrixToReal2 z = (d : ℝ) • toR q := by
      rw [← toR_intToRat_eq_intMatrixToReal3, hz]; ext i j; simp [toR]
    have h2 : toR q = (d : ℝ)⁻¹ • intMatrixToReal2 z := by rw [this, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    show toR q ∈ _
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, hzMemS, rfl⟩)
  have hfg : (Submodule.span ℝ (intMatrixToReal2 '' S)).FG := IsNoetherian.noetherian _
  obtain ⟨s', hSubset, hSpanEq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  obtain ⟨F₀, hFSubset, hFImage⟩ := Finset.subset_set_image_iff.1 hSubset
  refine ⟨F₀, fun z hz => ?_, ?_⟩
  · rw [← toR_intToRat_eq_intMatrixToReal3]; exact Submodule.subset_span ⟨intToRat z, hFSubset hz, rfl⟩
  · rw [← Finset.coe_image, hFImage, ← hSpanEq]; exact hle


private lemma J_mul_eq_inv_transpose_mul_J (γ : SubFamily g) :
    J (Fin g) ℝ * intMatrixToReal2 γ.1 = (intMatrixToReal2 (γ⁻¹).1)ᵀ * J (Fin g) ℝ := by
  have hT : γ.1ᵀ * J (Fin g) ℤ * γ.1 = J (Fin g) ℤ := by
    exact SymplecticGroup.mem_iff'.1 γ.2
  have hR : (intMatrixToReal2 γ.1)ᵀ * J (Fin g) ℝ * intMatrixToReal2 γ.1 = J (Fin g) ℝ := by
    have := congrArg intMatrixToReal2 hT
    simpa only [intToReal_mul, intToReal_transpose3, intToReal_J] using this
  have hGH : intMatrixToReal2 γ.1 * intMatrixToReal2 (γ⁻¹).1 = 1 := by rw [← intToReal_mul, val_mul_val_inv2, intToReal_one]
  calc J (Fin g) ℝ * intMatrixToReal2 γ.1 = (intMatrixToReal2 γ.1 * intMatrixToReal2 (γ⁻¹).1)ᵀ * J (Fin g) ℝ * intMatrixToReal2 γ.1 := by
        rw [hGH, transpose_one, Matrix.one_mul]
    _ = (intMatrixToReal2 (γ⁻¹).1)ᵀ * ((intMatrixToReal2 γ.1)ᵀ * J (Fin g) ℝ * intMatrixToReal2 γ.1) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hR]

private lemma action_transforms_structure_and_metric (γ : SubFamily g) (τ : CoordinateFamily g) (hτ : τ ∈ siegelProof g) :
    hcLe2 (act2 γ.1 τ) = intMatrixToReal2 γ.1 * hcLe2 τ * intMatrixToReal2 (γ⁻¹).1 ∧
      extendModuli (act2 γ.1 τ) = (intMatrixToReal2 (γ⁻¹).1)ᵀ * extendModuli τ * intMatrixToReal2 (γ⁻¹).1 := by
  obtain ⟨hact, hSymplectic4, -, hQ⟩ := gram_bounds g
  have hα := (hSymplectic4 γ).1
  have hcx : hcLe2 (act2 γ.1 τ) = intMatrixToReal2 γ.1 * hcLe2 τ * intMatrixToReal2 (γ⁻¹).1 := by
    rw [hact, ((hQ _ hα).2 τ hτ).2.1, toR_intToRat_eq_intMatrixToReal3,
      Matrix.inv_eq_right_inv (by rw [← intToReal_mul, val_mul_val_inv2, intToReal_one])]
  refine ⟨hcx, ?_⟩
  rw [extendModuli, extendModuli, hcx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, J_mul_eq_inv_transpose_mul_J]
  simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

private lemma trace_conj_transpose_eq2 (G H Q Z : MatrixFamily g ℝ) (hHG : H * G = 1) :
    ((G * Z * H)ᵀ * (Hᵀ * Q * H) * (G * Z * H) * (G * Q⁻¹ * Gᵀ)).trace =
      (Z * (Q⁻¹ * Zᵀ * Q)).trace := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : MatrixFamily g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  have hLeftInv : ∀ X : MatrixFamily g ℝ, H * (G * X) = X := fun X => by rw [← Matrix.mul_assoc, hHG, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT', hLeftInv]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hT, Matrix.mul_one]
  rw [show Zᵀ * (Q * (Z * Q⁻¹)) = (Zᵀ * Q) * (Z * Q⁻¹) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma conj_metric_product_identity (G H Q Z : MatrixFamily g ℝ) (hHG : H * G = 1) :
    G * Q⁻¹ * Gᵀ * (G * Z * H)ᵀ * (Hᵀ * Q * H) = G * (Q⁻¹ * Zᵀ * Q) * H := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : MatrixFamily g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT']

theorem finite_translates_meeting_reduced_set2 : FiniteTranslatesMeetingReducedSet := by
  intro g c 𝔩 τ₀ hc hN
  classical
  have hTauMem : τ₀ ∈ siegelProof g := hN.1
  obtain ⟨-, -, ⟨N, hNSpec⟩, -, ⟨A₀, hA₀, hcomm⟩, -⟩ := projection_structure_bounds g 𝔩 τ₀ hN
  obtain ⟨-, -, -, hZExists, -⟩ := local_uniformization g
  obtain ⟨𝔷, -, hZSpec⟩ := hZExists (𝔩 : Set (MatrixFamily g ℚ))
  obtain ⟨F₀, hFMem3, hCombine4⟩ := exists_integral_spanning_set 𝔷
  have hToRMem : ∀ B ∈ 𝔩, toR B ∈ project2 𝔩 := fun B hB => Submodule.subset_span ⟨B, hB, rfl⟩
  have hCommCentral : ∀ Y : MatrixFamily g ℝ, (∀ B ∈ 𝔩, Y * toR B = toR B * Y) →
      ∃ b : (↑(F₀ : Set (MatrixFamily g ℤ))) → ℝ, ∑ i, b i • intMatrixToReal2 i.1 = Y := fun Y hY =>
    (Fintype.mem_span_image_iff_exists_fun ℝ).1 (hCombine4 ((hZSpec Y).2 hY))
  have hCommute10 : ∀ z ∈ F₀, ∀ B ∈ 𝔩, intMatrixToReal2 z * toR B = toR B * intMatrixToReal2 z := fun z hz =>
    (hZSpec _).1 (hFMem3 z hz)
  obtain ⟨a, ha⟩ := hCommCentral (hcLe2 τ₀ - A₀) fun B hB => (hcomm _ (hToRMem B hB)).1
  let adj : MatrixFamily g ℤ → MatrixFamily g ℝ := fun z => (extendModuli τ₀)⁻¹ * (intMatrixToReal2 z)ᵀ * extendModuli τ₀
  let ν : ℝ := 1 + ∑ z ∈ F₀, |(intMatrixToReal2 z * adj z).trace|
  have hν : 0 < ν := by positivity
  have hTraceLe : ∀ z ∈ F₀, (intMatrixToReal2 z * adj z).trace ≤ ν := fun z hz =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun z => |(intMatrixToReal2 z * adj z).trace|)
      (fun _ _ => abs_nonneg _) hz).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨c', hc', hCPrime⟩ := reduced_metric_and_complex_structure_bounds g c hc
  obtain ⟨C, hC⟩ := integer_entries_bounded_by_trace (SymplecticIndex g) c' hc'
  let K : ℤ := ⌈C * ν⌉
  let E : Set ((↑(F₀ : Set (MatrixFamily g ℤ))) → MatrixFamily g ℤ) :=
    Set.pi Set.univ fun _ => {M | ∀ p q, M p q ∈ Set.Icc (-K) K}
  have hE : E.Finite := by
    refine Set.Finite.pi fun _ => ?_
    exact (Set.Finite.pi (t := fun _ : SymplecticIndex g => Set.pi Set.univ fun _ : SymplecticIndex g => Set.Icc (-K) K)
      fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset fun M hM p _ q _ => hM p q
  let linearCombo : ((↑(F₀ : Set (MatrixFamily g ℤ))) → MatrixFamily g ℤ) → MatrixFamily g ℝ := fun e => ∑ i, a i • intMatrixToReal2 (e i)
  let fiberSet : Lie g × MatrixFamily g ℝ → Set (CoordinateFamily g) := fun p => {σ ∈ siegelProof g | hcLe2 σ - p.2 ∈ project2 p.1}
  refine (((finite_special_subalgebras_bounded_level g c N hc).prod (hE.image linearCombo)).image fiberSet).subset ?_
  rintro _ ⟨⟨γ, rfl⟩, _, ⟨τ, hTauSpec, rfl⟩, hσ⟩
  have hτ : τ ∈ siegelProof g := hTauSpec.1
  obtain ⟨hact, hSymplectic4, -, -⟩ := gram_bounds g
  have hα : intToRat γ.1 ∈ symplecticGroup (Fin g) ℚ := (hSymplectic4 γ).1
  have hGH : intMatrixToReal2 γ.1 * intMatrixToReal2 (γ⁻¹).1 = 1 := by rw [← intToReal_mul, val_mul_val_inv2, intToReal_one]
  have hHG : intMatrixToReal2 (γ⁻¹).1 * intMatrixToReal2 γ.1 = 1 := by rw [← intToReal_mul, val_inv_mul_val2, intToReal_one]
  have hInvEq : (intToRat γ.1)⁻¹ = intToRat (γ⁻¹).1 :=
    Matrix.inv_eq_right_inv (by rw [← intToRat_mul, val_mul_val_inv2, intToRat_one])
  obtain ⟨hAlpha, -, hLieTransfer⟩ := lie_domain_transport g (intToRat γ.1) hα
  obtain ⟨liePrime, hCAux⟩ := hAlpha 𝔩
  obtain ⟨-, hLieSpec, hTauImage⟩ := hLieTransfer 𝔩 liePrime hCAux
  have hconj : ∀ Y ∈ project2 𝔩, intMatrixToReal2 γ.1 * Y * intMatrixToReal2 (γ⁻¹).1 ∈ project2 liePrime := by
    intro Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨B, hB, rfl⟩
      have h1 : intToRat γ.1 * B * (intToRat γ.1)⁻¹ ∈ liePrime := (hCAux B).1 hB
      have h2 : toR (intToRat γ.1 * B * (intToRat γ.1)⁻¹) = intMatrixToReal2 γ.1 * toR B * intMatrixToReal2 (γ⁻¹).1 := by
        rw [toReal_mul2, toReal_mul2, hInvEq, toR_intToRat_eq_intMatrixToReal3, toR_intToRat_eq_intMatrixToReal3]
      show intMatrixToReal2 γ.1 * toR B * intMatrixToReal2 (γ⁻¹).1 ∈ project2 liePrime
      rw [← h2]
      exact Submodule.subset_span ⟨_, h1, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [Matrix.mul_add, Matrix.add_mul]
      exact add_mem hx hy
    · intro r x _ hx
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact Submodule.smul_mem _ r hx
  have hLieTau : TorsionMatrixCompatibility 𝔩 τ := ((locus_structure_properties g 𝔩 τ₀ hN).2.1 τ hTauSpec).1
  obtain ⟨-, hActionMatrix⟩ := action_transforms_structure_and_metric γ τ hτ
  have hDetOne : (extendModuli τ).det = 1 := ((complex_structure_properties g).1 τ hτ).2.2.2.1
  have hInvMul : (extendModuli τ)⁻¹ * extendModuli τ = 1 := Matrix.nonsing_inv_mul _ (by rw [hDetOne]; exact isUnit_one)
  have hInvAction : (extendModuli (act2 γ.1 τ))⁻¹ = intMatrixToReal2 γ.1 * (extendModuli τ)⁻¹ * (intMatrixToReal2 γ.1)ᵀ := by
    rw [hActionMatrix]
    refine Matrix.inv_eq_left_inv ?_
    have hT : (intMatrixToReal2 γ.1)ᵀ * (intMatrixToReal2 (γ⁻¹).1)ᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (intMatrixToReal2 γ.1)ᵀ, hT, Matrix.one_mul, ← Matrix.mul_assoc (extendModuli τ)⁻¹, hInvMul,
      Matrix.one_mul, hGH]
  have hAdjProps : ∀ i : (↑(F₀ : Set (MatrixFamily g ℤ))),
      (∀ B ∈ 𝔩, adj i.1 * toR B = toR B * adj i.1) ∧ (extendModuli τ)⁻¹ * (intMatrixToReal2 i.1)ᵀ * extendModuli τ = adj i.1 :=
    fun i => by
      obtain ⟨h1, h2⟩ := hodge_conj_commutant_constant g 𝔩 τ₀ (intMatrixToReal2 i.1) hN (hCommute10 i.1 i.2)
      exact ⟨h1, h2 τ hTauSpec⟩
  let 𝒜 : Set (MatrixFamily g ℤ) := Set.range fun i : (↑(F₀ : Set (MatrixFamily g ℤ))) => γ.1 * i.1 * (γ⁻¹).1
  have hMapConj : ∀ z : MatrixFamily g ℤ, intMatrixToReal2 (γ.1 * z * (γ⁻¹).1) = intMatrixToReal2 γ.1 * intMatrixToReal2 z * intMatrixToReal2 (γ⁻¹).1 :=
    fun z => by rw [intToReal_mul, intToReal_mul]
  have hTraceLeAll : ∀ A ∈ 𝒜, ((intMatrixToReal2 A)ᵀ * extendModuli (act2 γ.1 τ) * intMatrixToReal2 A * (extendModuli (act2 γ.1 τ))⁻¹).trace ≤ ν := by
    rintro _ ⟨i, rfl⟩
    rw [hInvAction, hActionMatrix, hMapConj, trace_conj_transpose_eq2 _ _ _ _ hHG, (hAdjProps i).2]
    exact hTraceLe i.1 i.2
  have hadj : ∀ A ∈ 𝒜, (extendModuli (act2 γ.1 τ))⁻¹ * (intMatrixToReal2 A)ᵀ * extendModuli (act2 γ.1 τ) ∈
      Submodule.span ℝ (intMatrixToReal2 '' 𝒜) := by
    rintro _ ⟨i, rfl⟩
    rw [hInvAction, hActionMatrix, hMapConj, conj_metric_product_identity _ _ _ _ hHG, (hAdjProps i).2]
    obtain ⟨b, hb⟩ := hCommCentral (adj i.1) (hAdjProps i).1
    rw [← hb, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← hMapConj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  refine ⟨(liePrime, linearCombo fun i => γ.1 * i.1 * (γ⁻¹).1), ⟨⟨hLieSpec γ rfl N hNSpec, act2 γ.1 τ, hσ, ?_⟩,
    _, ?_, rfl⟩, ?_⟩
  · rw [hact]; exact (hTauImage τ hτ).1 hLieTau
  · intro i _ p q
    have hCApplied := hC (extendModuli (act2 γ.1 τ)) _ ν 𝒜 (hCPrime _ hσ).1 hν hTraceLeAll _ ⟨i, rfl⟩ (hadj _ ⟨i, rfl⟩) p q
    have h := abs_le.1 (hCApplied.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · have hW : linearCombo (fun i => γ.1 * i.1 * (γ⁻¹).1) = intMatrixToReal2 γ.1 * (hcLe2 τ₀ - A₀) * intMatrixToReal2 (γ⁻¹).1 := by
      simp only [linearCombo, ← ha, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hMapConj]
    have hImageEq : act2 γ.1 '' lieLocus 𝔩 τ₀ = lieLocus liePrime (rationalSymplecticAction (intToRat γ.1) τ₀) := by
      rw [← (hTauImage τ₀ hTauMem).2.2.2.1]
      exact Set.image_congr fun x _ => hact _ _
    obtain ⟨hActionCompat, -⟩ := action_transforms_structure_and_metric γ τ₀ hTauMem
    have hConjAction : hcLe2 (rationalSymplecticAction (intToRat γ.1) τ₀) = intMatrixToReal2 γ.1 * hcLe2 τ₀ * intMatrixToReal2 (γ⁻¹).1 := by
      rw [← hact]; exact hActionCompat
    have hA' := hconj A₀ hA₀
    rw [hImageEq]
    ext σ'
    simp only [fiberSet, lieLocus, Set.mem_ofPred_eq, hW, hConjAction]
    have hsplit : hcLe2 σ' - intMatrixToReal2 γ.1 * (hcLe2 τ₀ - A₀) * intMatrixToReal2 (γ⁻¹).1 =
        (hcLe2 σ' - intMatrixToReal2 γ.1 * hcLe2 τ₀ * intMatrixToReal2 (γ⁻¹).1) + intMatrixToReal2 γ.1 * A₀ * intMatrixToReal2 (γ⁻¹).1 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by simpa using (project2 liePrime).sub_mem h2 hA'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (project2 liePrime).add_mem h2 hA'⟩

end Siegel2
