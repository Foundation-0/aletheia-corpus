/- Reading edition
Prove nonvanishing, scalar compatibility and proportionality for
regular models of top forms. Choose a finite Galois compositum containing
the required coefficients and descend a regular model from it.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import P.AbelianHeights.R.RegularDifferentialModelDescent
public import P.AbelianHeights.G.GaloisDescentOfCompositumEigenvectors
public import P.AbelianHeights.L.LiftingAutomorphismsToComposita
public import P.AbelianHeights.C.CompositumFixedFieldByTensorProduct
public import P.AbelianHeights.T.TransportModelAlongAutomorphism
public import P.AbelianHeights.T.TopFormProportionalityByDifferentials
public import P.AbelianHeights.C.ConjugationOfTopFormRelations
public import P.AbelianHeights.T.TopFormModelExistenceDescent
public import P.AbelianHeights.D.DifferentialModelBaseChange
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.OptimalFormRegularModel

open Module NumberField

section Approximation3

variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

theorem triple_form_mul (u φ : F) (x : Fin g → F) : tripleForm L (u * φ) x = u • tripleForm L φ x := mul_smul _ _ _

theorem triple_form_ne_zero3 [CharZero L] (hB : TopFormCoordinates) {φ : F} {x : Fin g → F} (hx : AlgebraicIndependent L x)
    (hφ : φ ≠ 0) : tripleForm L φ x ≠ 0 := by
  rw [← mul_one φ, triple_form_mul]
  exact smul_ne_zero hφ ((hB L F g x).2.1.1 hx)

end Approximation3

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicNumbers3 F]
  {a : L →+* AlgebraicNumbers3} {ψ : K →+* F} {g : ℕ}

theorem exists_base_preimage_of_const_image (hc : IsScalarExtensionCompositum a ψ) {h : K} {c : AlgebraicNumbers3} (e : ψ h = algebraMap AlgebraicNumbers3 F c) :
    ∃ l : L, algebraMap L K l = h := by
  obtain ⟨-, lin, -⟩ := hc
  have hLinIndep (x : Fin 2 → K) (hx : ∀ s t : L, algebraMap L K s * x 0 + algebraMap L K t * x 1 = 0 → s = 0 ∧ t = 0)
      (s t : AlgebraicNumbers3) (hst : algebraMap AlgebraicNumbers3 F s * ψ (x 0) + algebraMap AlgebraicNumbers3 F t * ψ (x 1) = 0) : s = 0 ∧ t = 0 := by
    letI : Algebra L K := (algebraMap L K).toAlgebra
    letI : Algebra AlgebraicNumbers3 F := (algebraMap AlgebraicNumbers3 F).toAlgebra
    have k := lin 2 x (Fintype.linearIndependent_iff.2 fun v hSumZero i => by
      rw [Fin.sum_univ_two] at hSumZero
      have := hx (v 0) (v 1) hSumZero
      fin_cases i
      exacts [this.1, this.2])
    have := Fintype.linearIndependent_iff.1 k ![s, t] (by rw [Fin.sum_univ_two]; exact hst)
    exact ⟨by simpa using this 0, by simpa using this 1⟩
  by_contra hn
  push_neg at hn
  have z := hLinIndep ![1, h] (fun s t hst => by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at hst
    by_cases ht : t = 0
    · subst ht
      exact ⟨by simpa using hst, rfl⟩
    · have t0 : algebraMap L K t ≠ 0 := by simpa using ht
      refine (hn (-s / t) ?_).elim
      rw [map_div₀, map_neg, div_eq_iff t0]
      linear_combination -hst) c (-1) (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, mul_one, e, map_neg]
    ring)
  exact absurd z.2 (by simp)

theorem map_tripleForm (hM : TopFormBaseChange) (hc : IsScalarExtensionCompositum a ψ) {φ φ' : K} {x x' : Fin g → K}
    (h : tripleForm L φ x = tripleForm L φ' x') : tripleForm AlgebraicNumbers3 (ψ φ) (ψ ∘ x) = tripleForm AlgebraicNumbers3 (ψ φ') (ψ ∘ x') := by
  have neg {L F : Type} [Field L] [Field F] [Algebra L F] (u : F) (y : Fin g → F) : tripleForm L (-u) y = -tripleForm L u y :=
    neg_smul _ _
  have k := (hM L K AlgebraicNumbers3 F a ψ g 2 ![φ, -φ'] ![x, x'] hc.1).1 (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h, neg, add_neg_cancel])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at k
  rwa [map_neg, neg, add_neg_eq_zero] at k

theorem model_triple_form_ne_zero (hB : TopFormCoordinates) (m : ImportedTopFormModel L K g) : m.tripleForm ≠ 0 :=
  triple_form_ne_zero3 hB m.isTranscendenceBasis.1 fun h => m.coeff_ne_zero (Subtype.ext h)

variable {φ₀ : F} {x₀ : Fin g → F}

theorem isRegular_iff2 (hB : TopFormCoordinates) (hA : ModelNormCompat) (hAB : CompositumDescent) (hS : AlgebraicValuationBasics) (hc : IsScalarExtensionCompositum a ψ)
    (hBase48 : isOptimalTopForm φ₀ x₀) (m : ImportedTopFormModel L K g) : m.Regular2 ↔ ∃ c : AlgebraicNumbers3, c ≠ 0 ∧
      tripleForm AlgebraicNumbers3 (ψ m.coeff) (ψ ∘ fun j => (m.coord j : K)) = tripleForm AlgebraicNumbers3 (algebraMap AlgebraicNumbers3 F c * φ₀) x₀ := by
  obtain ⟨basis, norm⟩ := (hA L K g).1 m
  have hCoeffNeZero : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have base := hAB L K F a ψ hc g (m.coeff : K) (fun j => (m.coord j : K))
  have hb : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 (ψ ∘ fun j => (m.coord j : K)) := base.1.1 basis
  have hn : ψ m.coeff ≠ 0 := (map_ne_zero ψ).2 hCoeffNeZero
  have arch (σ : AlgebraicNumbers3 →+* ℂ) :
      archimedeanFormNorm σ (ψ m.coeff) (ψ ∘ fun j => (m.coord j : K)) = m.archSqNorm2 (σ.comp a) := by
    rw [base.2 basis hCoeffNeZero σ, norm]
  constructor
  · intro r
    obtain ⟨c, e⟩ := (hBase48.2.2 _ _).1 ⟨hb, hn, fun σ => by rw [arch]; exact r _⟩
    refine ⟨c, fun c0 => triple_form_ne_zero3 hB hb.1 hn ?_, e⟩
    rw [e, c0, map_zero, zero_mul]
    exact zero_smul _ _
  · rintro ⟨c, c0, e⟩ s
    obtain ⟨σ, rfl⟩ := (hS L a).2.2.1 s
    rw [← arch, (hBase48.2.2 _ _).2 c hb hn e σ]
    have p := hBase48.1.2.2 σ
    refine ⟨ENNReal.mul_pos ?_ p.1.ne', ENNReal.mul_lt_top (by simp) p.2⟩
    simpa using c0

theorem regular_of_scalar_multiple (hB : TopFormCoordinates) (hM : TopFormBaseChange) (hA : ModelNormCompat) (hAB : CompositumDescent) (hS : AlgebraicValuationBasics)
    (hc : IsScalarExtensionCompositum a ψ) (hBase48 : isOptimalTopForm φ₀ x₀) {m m' : ImportedTopFormModel L K g} {l : L} (hl : l ≠ 0)
    (e : m.tripleForm = algebraMap L K l • m'.tripleForm) (r : m'.Regular2) : m.Regular2 := by
  obtain ⟨c, c0, e'⟩ := (isRegular_iff2 hB hA hAB hS hc hBase48 m').1 r
  refine (isRegular_iff2 hB hA hAB hS hc hBase48 m).2 ⟨a l * c, mul_ne_zero ((map_ne_zero a).2 hl) c0, ?_⟩
  have k := map_tripleForm hM hc (φ := (m.coeff : K)) (φ' := algebraMap L K l * m'.coeff)
    (x := fun j => (m.coord j : K)) (x' := fun j => (m'.coord j : K)) (by rw [triple_form_mul]; exact e)
  have hl' : ψ (algebraMap L K l) = algebraMap AlgebraicNumbers3 F (a l) := RingHom.congr_fun hc.1 l
  rw [k, map_mul, hl', triple_form_mul, e', ← triple_form_mul, ← mul_assoc, ← map_mul]

theorem regular_models_proportional (hB : TopFormCoordinates) (hM : TopFormBaseChange) (hA : ModelNormCompat) (hAB : CompositumDescent) (hS : AlgebraicValuationBasics)
    (hc : IsScalarExtensionCompositum a ψ) (hBase48 : isOptimalTopForm φ₀ x₀) {m m' : ImportedTopFormModel L K g} (r : m.Regular2)
    (r' : m'.Regular2) : ∃ l : L, l ≠ 0 ∧ m.tripleForm = algebraMap L K l • m'.tripleForm := by
  obtain ⟨c, c0, e⟩ := (isRegular_iff2 hB hA hAB hS hc hBase48 m).1 r
  obtain ⟨c', hcPrimeNeZero, e'⟩ := (isRegular_iff2 hB hA hAB hS hc hBase48 m').1 r'
  have basis' := ((hA L K g).1 m').1
  have hne' : (m'.coeff : K) ≠ 0 := fun h => m'.coeff_ne_zero (Subtype.ext h)
  obtain ⟨h, hh, -⟩ := ((hB L K g fun j => (m'.coord j : K)).2.2 basis').1 m.tripleForm
  obtain ⟨u, hu⟩ : ∃ u, h = u * m'.coeff := ⟨h / m'.coeff, (div_mul_cancel₀ h hne').symm⟩
  have k := map_tripleForm hM hc (φ := (m.coeff : K)) (φ' := h) (x := fun j => (m.coord j : K))
    (x' := fun j => (m'.coord j : K)) hh
  have k' : algebraMap AlgebraicNumbers3 F c • tripleForm AlgebraicNumbers3 φ₀ x₀ = (ψ u * algebraMap AlgebraicNumbers3 F c') • tripleForm AlgebraicNumbers3 φ₀ x₀ := by
    rw [← triple_form_mul, ← triple_form_mul, ← e, mul_assoc, triple_form_mul (ψ u), ← e', ← triple_form_mul, ← map_mul, ← hu]
    exact k
  have hSmulInj := smul_left_injective F (triple_form_ne_zero3 (L := AlgebraicNumbers3) hB hBase48.1.1.1 hBase48.1.2.1) k'
  obtain ⟨l, hl⟩ := exists_base_preimage_of_const_image hc (h := u) (c := c / c') (by
    rw [map_div₀, eq_div_iff ((map_ne_zero _).2 hcPrimeNeZero), ← hSmulInj])
  refine ⟨l, fun hlEqZero => c0 ?_, ?_⟩
  · rw [hlEqZero, map_zero] at hl
    rw [← hl, map_zero, zero_mul] at hSmulInj
    exact (map_eq_zero _).1 hSmulInj
  · rw [hh, hl, hu, triple_form_mul]
    rfl

theorem exists_galois_compositum_covering (galoisExtensionExists : BaseChangeCompositum) (hc : IsScalarExtensionCompositum a ψ) (S : Finset F) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (_ : IsGalois L L')
      (_ : FiniteDimensional L L') (a' : L' →+* AlgebraicNumbers3) (K' : Type) (_ : Field K') (_ : Algebra L' K')
      (_ : Algebra K K') (ψ' : K' →+* F), IsCompositum2 (algebraMap L L') (algebraMap L K) (algebraMap L' K')
        (algebraMap K K') ∧ IsScalarExtensionCompositum a' ψ' ∧ (S : Set F) ⊆ Set.range ψ' := by
  obtain ⟨L₁, _, -, hL1, hS⟩ := (galoisExtensionExists L K F a ψ hc).1 S ∅
  let L₂ := IntermediateField.normalClosure ℚ L₁ AlgebraicNumbers3
  have le : L₁ ≤ L₂ := IntermediateField.le_normalClosure L₁
  haveI : NumberField L₂ := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L₂).injective }
  let b : L →+* L₂ := a.codRestrict L₂.toSubfield fun x => le (hL1 ⟨x, rfl⟩)
  letI : Algebra L L₂ := b.toAlgebra
  have hb : (algebraMap L₂ AlgebraicNumbers3).comp (algebraMap L L₂) = a := by ext; rfl
  obtain ⟨⟨K', _, _, _, hK'⟩, hL2⟩ := (galoisExtensionExists L K F a ψ hc).2 L₂ (algebraMap L L₂) (algebraMap L₂ AlgebraicNumbers3) hb
  obtain ⟨ψ', hc', -, hrange⟩ := hL2 K' hK'
  haveI : IsGalois L L₂ := IsGalois.tower_top_of_isGalois ℚ L L₂
  haveI : FiniteDimensional L L₂ := Module.Finite.of_restrictScalars_finite ℚ L L₂
  refine ⟨L₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, algebraMap L₂ AlgebraicNumbers3, K',
    inferInstance, inferInstance, inferInstance, ψ', hK', hc', fun y hy => ?_⟩
  rw [← RingHom.coe_fieldRange, hrange]
  exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
    (show (L₁ : Set AlgebraicNumbers3) ⊆ Set.range (algebraMap L₂ AlgebraicNumbers3) from fun z hz => ⟨⟨z, le hz⟩, rfl⟩)))
    (hS hy)

end ArithmeticCore.AbelianHeights2.Dual.OptimalFormRegularModel

namespace ArithmeticCore.AbelianHeights2.Dual

open OptimalFormRegularModel

theorem regular_model_descent_holds : familyModelStep := by
  classical
  intro hB hM hA hAB hS galoisExtensionExists L K F _ _ _ _ _ _ a ψ hc g φ₀ x₀ hBase48
  have hExistence5 : regularModelGaloisDescent := regular_model_descent_reduction differential_model_base_change
    (eigenvector_descent_of_lift_and_fixed compositum_automorphism_lift compositum_fixed_field) exists_transported_model
    triple_form_nonzero_and_proportional triple_form_relation_conjugation
  obtain ⟨L', _, _, _, _, _, a', K', _, _, _, ψ', hK', hc', hsub⟩ :=
    exists_galois_compositum_covering galoisExtensionExists hc (insert φ₀ (Finset.univ.image x₀))
  obtain ⟨φ₁, hφ₁⟩ := hsub (Finset.mem_insert_self _ _)
  choose x₁ hx₁ using fun j => hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₀ (Finset.mem_univ j)))
  have hx : ψ' ∘ x₁ = x₀ := funext hx₁
  have hxValid : IsFiniteTranscendenceBasis2 L' x₁ := ((hAB L' K' F a' ψ' hc' g φ₁ x₁).1).2 (hx ▸ hBase48.1.1)
  have hPhiNeZero5 : φ₁ ≠ 0 := fun h => hBase48.1.2.1 (by rw [← hφ₁, h, map_zero])
  obtain ⟨m₁, hmValid, hmSpec⟩ := ((hA L' K' g).2 φ₁ x₁ hxValid hPhiNeZero5).1
  have hmRegular : m₁.Regular2 := (isRegular_iff2 hB hA hAB hS hc' hBase48 m₁).2 ⟨1, one_ne_zero, by
    rw [map_one, one_mul, hmValid, hφ₁, ← hx]
    congr 1
    exact funext fun j => by simp [hmSpec]⟩
  obtain ⟨m, hmBase, -⟩ := hExistence5 g L L' K K' (algebraMap K K') hK'
    (fun _ _ r r' => regular_models_proportional hB hM hA hAB hS hc' hBase48 r r')
    (fun _ _ _ hlNeZero3 e r' => regular_of_scalar_multiple hB hM hA hAB hS hc' hBase48 hlNeZero3 e r') ⟨m₁, hmRegular⟩
    (top_form_model_existence_descent g L L' K K' (algebraMap K K') hK' ⟨m₁⟩)
  refine ⟨m, hmBase, fun m' => ⟨fun r' => ?_, fun ⟨l, e⟩ => ?_⟩⟩
  · obtain ⟨l, -, e⟩ := regular_models_proportional hB hM hA hAB hS hc hBase48 r' hmBase
    exact ⟨l, e⟩
  · have hlNeZero3 : l ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_smul] at e
      exact model_triple_form_ne_zero hB m' e
    exact regular_of_scalar_multiple hB hM hA hAB hS hc hBase48 hlNeZero3 e hmBase

end ArithmeticCore.AbelianHeights2.Dual
