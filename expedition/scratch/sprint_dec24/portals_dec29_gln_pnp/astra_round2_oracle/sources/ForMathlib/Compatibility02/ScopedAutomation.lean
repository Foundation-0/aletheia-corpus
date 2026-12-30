import ForMathlib.Compatibility02.Aliases

namespace GeneralLemmas
open TopologicalSpace

instance essFiniteType_adjoin {k K : Type*} [Field k] [Field K] [Algebra k K] (S : Set K)
    [Finite S] : Algebra.EssFiniteType k (IntermediateField.adjoin k S) :=
  IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite S.toFinite)

instance smooth_mvPolynomial (A ι : Type*) [CommRing A] [Finite ι] :
    Algebra.Smooth A (MvPolynomial ι A) := ⟨inferInstance, inferInstance⟩

instance isTrivialOn_valuation {k R K : Type*} [Field k] [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Algebra k R] [Algebra k K] [IsScalarTower k R K]
    (v : IsDedekindDomain.HeightOneSpectrum R) : (v.valuation K).IsTrivialOn k :=
  .of_le_one _ fun a => by rw [IsScalarTower.algebraMap_apply k R K]; exact v.valuation_le_one _

instance isAlgebraic_rat_algebraicClosure (K : Type*) [Field K] [CharZero K] :
    Algebra.IsAlgebraic ℚ (algebraicClosure ℚ K) := by
  convert! algebraicClosure.isAlgebraic ℚ K

instance isAlgebraic_rat_AlgebraicClosure : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) :=
  AlgebraicClosure.isAlgebraic ℚ

instance orderClosed_nonemptyCompacts {α : Type*} [TopologicalSpace α] [T2Space α] :
    OrderClosedTopology (NonemptyCompacts α) where
  isClosed_le' := by
    simp_rw [← sup_eq_right]
    exact isClosed_eq (by fun_prop) (by fun_prop)

instance closedIci_nonemptyCompacts {α : Type*} [TopologicalSpace α] [T1Space α] :
    ClosedIciTopology (NonemptyCompacts α) where
  isClosed_Ici K := by
    convert! isClosed_biInter (s := (K : Set α)) fun x _ =>
      NonemptyCompacts.isClosed_inter_nonempty_of_isClosed (isClosed_singleton (x := x))
    ext L
    simp [SetLike.le_def]

scoped instance instCoeValuationMonoidWithZeroHom {R Γ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ] :
    Coe (Valuation R Γ) (R →*₀ Γ) := ⟨Valuation.toMonoidWithZeroHom⟩

@[elab_as_elim, scoped induction_eliminator] theorem tensorInduction {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {motive : TensorProduct R M N → Prop} (z : TensorProduct R M N)
    (tmul : ∀ x y, motive (TensorProduct.tmul R x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (TensorProduct.zero_tmul (R := R) M (0 : N) ▸ tmul 0 0) tmul add

@[scoped simp] theorem derivation_sum_apply {ι R A M : Type*} [CommSemiring R] [CommSemiring A]
    [AddCommMonoid M] [Algebra R A] [Module A M] [Module R M] (s : Finset ι)
    (D : ι → Derivation R A M) (a : A) : (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  induction s using Finset.cons_induction <;> simp [*]

@[scoped simp] theorem toAbsoluteValue_apply {K : Type*} [NormedField K] (x : K) :
    NormedField.toAbsoluteValue K x = ‖x‖ := rfl

@[scoped simp] theorem absoluteValue_comp_apply {R S T : Type*} [Semiring T] [Semiring R]
    [Semiring S] [PartialOrder S] (v : AbsoluteValue R S) {f : T →+* R} (hf : Function.Injective f)
    (x : T) : v.comp hf x = v (f x) := rfl

@[scoped simp] theorem one_le_exp_iff (n : ℤ) : 1 ≤ WithZero.exp n ↔ 0 ≤ n := by
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]

@[scoped simp] theorem abs_pi : |Real.pi| = Real.pi := abs_of_pos Real.pi_pos

@[scoped simp] theorem fin_Iic_zero (n : ℕ) : Finset.Iic (0 : Fin (n + 1)) = {0} := by ext; simp

attribute [scoped simp] WithZero.inv_exp MvPolynomial.coeff_sum Circle.norm_coe Matrix.sum_apply
  Polynomial.coeff_monomial Set.image_insert_eq Function.extend_zero Function.extend_one
  Finsupp.ofSupportFinite_coe Matrix.SpecialLinearGroup.coe_mk Ideal.absNorm_eq_zero_iff

scoped macro_rules
  | `(tactic| gcongr_discharger) => `(tactic| (show (1 : ℕ) ≤ _; apply Nat.succ_le_of_lt; positivity))

end GeneralLemmas

set_option hygiene false in
macro "later_mathlib" : command => `(
  open scoped GeneralLemmas
  attribute [-simp] WithZero.exp_neg
  set_option synthInstance.maxHeartbeats 100000)
