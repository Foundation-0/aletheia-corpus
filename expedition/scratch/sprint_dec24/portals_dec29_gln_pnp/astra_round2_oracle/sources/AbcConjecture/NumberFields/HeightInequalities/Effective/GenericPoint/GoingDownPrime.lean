module

public import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.Statement
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Ideal.GoingDown

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Effective.SharpAdjoin
open MvPolynomial

namespace GoingDownPrime

variable {ι A : Type} [DecidableEq ι] [CommRing A] (T : Finset ι)

def splitVars : ι ≃ {l // l ∉ T} ⊕ T :=
  (Equiv.sumCompl (· ∈ T)).symm.trans (Equiv.sumComm _ _)

lemma splitVars_off (j : {l // l ∉ T}) : splitVars T j.1 = Sum.inl j := by
  simp [splitVars, Equiv.sumCompl_symm_apply_of_neg, j.2]

lemma splitVars_on (t : T) : splitVars T t.1 = Sum.inr t := by
  simp [splitVars, Equiv.sumCompl_symm_apply_of_pos, t.2]

def split : MvPolynomial ι A ≃ₐ[A] MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  (renameEquiv A (splitVars T)).trans (sumAlgEquiv A _ _)

lemma split_rename (f : MvPolynomial T A) : split T (rename Subtype.val f) = C f := by
  have h : ((split T).toAlgHom.comp (rename Subtype.val) : MvPolynomial T A →ₐ[A] _) =
      IsScalarTower.toAlgHom A (MvPolynomial T A) _ := by
    ext t
    simp [split, splitVars_on, sumAlgEquiv_X_inr]
  simpa using congr($h f)

lemma pderiv_split (j : {l // l ∉ T}) (p : MvPolynomial ι A) :
    pderiv j (split T p) = split T (pderiv (j : ι) p) := by
  simp only [split, AlgEquiv.trans_apply, renameEquiv_apply, pderiv_sumAlgEquiv]
  rw [← splitVars_off, pderiv_rename (splitVars T).injective]

variable [Fintype ι] (ρ : ι → MvPolynomial ι A)

def equations (i : {l // l ∉ T}) : MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  split T (ρ i)

abbrev EquationQuotient := MvPolynomial {l // l ∉ T} (MvPolynomial T A) ⧸ Ideal.span (Set.range (equations T ρ))

def presentation : Algebra.PreSubmersivePresentation (MvPolynomial T A) (EquationQuotient T ρ) {l // l ∉ T} {l // l ∉ T} :=
  .naive id Function.injective_id

lemma presentation_jacobian :
    (presentation T ρ).jacobian = Ideal.Quotient.mk _ (split T (offJac T ρ)) := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  have hM : (presentation T ρ).jacobiMatrix =
      (Matrix.map (fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)) (split T)).transpose := by
    ext i j : 1
    change _ = split T (pderiv (i : ι) (ρ j))
    simp [presentation, equations, pderiv_split]
  have h := RingHom.map_det (split T).toRingHom fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)
  rw [hM, Matrix.det_transpose, offJac]
  exact congrArg (Ideal.Quotient.mk _) h.symm

abbrev Localized := Localization.Away (presentation T ρ).jacobian

instance flat : Module.Flat (MvPolynomial T A) (Localized T ρ) := by
  have hunit : IsUnit ((Algebra.PreSubmersivePresentation.localizationAway (Localized T ρ)
      (presentation T ρ).jacobian).comp (presentation T ρ)).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    have h := IsLocalization.map_units (Localized T ρ)
      (⟨_, 1, pow_one _⟩ : Submonoid.powers (presentation T ρ).jacobian)
    exact h.mul h
  have : Algebra.IsStandardSmooth (MvPolynomial T A) (Localized T ρ) :=
    ⟨_, _, inferInstance, inferInstance, ⟨⟨_, hunit⟩⟩⟩
  exact Algebra.Smooth.flat _ _

end GoingDownPrime
open GoingDownPrime in
theorem goingDownPrime : GoingDownPrime := by
  intro ι A _ _ _ _ T ρ P hP hρ hJ
  let J := Ideal.span (Set.range (equations T ρ))
  let P' : Ideal (MvPolynomial {l // l ∉ T} (MvPolynomial T A)) := P.comap (split T).symm
  have hP' : P'.IsPrime := Ideal.comap_isPrime _ _
  have hJP : J ≤ P' := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simpa [P', equations] using hρ i i.2
  have hker : RingHom.ker (Ideal.Quotient.mk J) ≤ P' := by rw [Ideal.mk_ker]; exact hJP
  let P'' := P'.map (Ideal.Quotient.mk J)
  have hP'' : P''.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hcomap : P''.comap (Ideal.Quotient.mk J) = P' := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.2 hker]
  have hr : (presentation T ρ).jacobian ∉ P'' := by
    rw [presentation_jacobian]
    intro h
    have h' : split T (offJac T ρ) ∈ P' := by rw [← hcomap]; exact h
    exact hJ (by simpa [P'] using h')
  have hdisj : Disjoint (Submonoid.powers (presentation T ρ).jacobian : Set (EquationQuotient T ρ)) P'' := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ h
    exact hr (hP''.mem_of_pow_mem n h)
  let PB := P''.map (algebraMap (EquationQuotient T ρ) (Localized T ρ))
  have hPB : PB.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ _ hP'' hdisj
  have hunder : PB.under (EquationQuotient T ρ) = P'' := IsLocalization.under_map_of_isPrime_disjoint _ _ hP'' hdisj
  have : Algebra.HasGoingDown (MvPolynomial T A) (Localized T ρ) := Algebra.HasGoingDown.of_flat
  obtain ⟨Q, hQle, hQ, hQbot⟩ : ∃ Q ≤ PB, Q.IsPrime ∧ Q.under (MvPolynomial T A) = ⊥ := by
    by_cases h : PB.under (MvPolynomial T A) = ⊥
    · exact ⟨PB, le_rfl, hPB, h⟩
    · obtain ⟨Q, hQle, hQ, hQo⟩ := Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt
        (p := (⊥ : Ideal (MvPolynomial T A))) PB (bot_lt_iff_ne_bot.2 h)
      exact ⟨Q, hQle, hQ, hQo.over.symm⟩
  let φ : MvPolynomial ι A →+* Localized T ρ :=
    (algebraMap (EquationQuotient T ρ) (Localized T ρ)).comp ((Ideal.Quotient.mk J).comp (split T).toRingHom)
  refine ⟨Q.comap φ, Ideal.comap_isPrime _ _, fun x hx => ?_, fun i hi => ?_, fun f hf => ?_⟩
  · have h1 : Ideal.Quotient.mk J (split T x) ∈ P'' := by rw [← hunder]; exact hQle hx
    have h2 : split T x ∈ P' := by rw [← hcomap]; exact h1
    simpa [P'] using h2
  · have h0 : Ideal.Quotient.mk J (split T (ρ i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩)
    change algebraMap (EquationQuotient T ρ) (Localized T ρ) (Ideal.Quotient.mk J (split T (ρ i))) ∈ Q
    rw [h0, map_zero]
    exact Q.zero_mem
  · have h1 : φ (rename Subtype.val f) = algebraMap (MvPolynomial T A) (Localized T ρ) f := by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial T A) (EquationQuotient T ρ) (Localized T ρ)]
      change algebraMap (EquationQuotient T ρ) (Localized T ρ) (Ideal.Quotient.mk J (split T (rename Subtype.val f))) = _
      rw [split_rename]
      rfl
    have h2 : f ∈ Q.under (MvPolynomial T A) := by
      rw [Ideal.under, Ideal.mem_comap, ← h1]
      exact hf
    rwa [hQbot, Ideal.mem_bot] at h2

end AbcNumberFields.Extra.Effective.SharpAdjoin
