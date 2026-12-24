/- Reading edition
Shows that compatible specialization of basis coordinates preserves products and traces,
and establishes spanning when the specialized field has a suitable algebra generator.
-/

module
public import P.Arithmetic.R.RegularDifferentialSpecialization

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Module Polynomial IntermediateField ArithmeticResults.Curves2 ArithmeticCore.V

namespace BasisSpecialization

section Point
variable {R S : Type} [Field R] [Field S] (w : RationalPoint2 R S)

theorem val_of_mem18 {x : R} (hx : x ∈ w.A) : w.val x = w.φ ⟨x, hx⟩ := by
  simp [RationalPoint2.val, hx]

theorem mem_and_val_add {x y : R} (hx : x ∈ w.A) (hy : y ∈ w.A) : w.val (x + y) = w.val x + w.val y := by
  rw [val_of_mem18 w hx, val_of_mem18 w hy, val_of_mem18 w (w.A.add_mem hx hy), ← map_add]; rfl

theorem mem_and_val_mul {x y : R} (hx : x ∈ w.A) (hy : y ∈ w.A) : w.val (x * y) = w.val x * w.val y := by
  rw [val_of_mem18 w hx, val_of_mem18 w hy, val_of_mem18 w (w.A.mul_mem hx hy), ← map_mul]; rfl

theorem val_one2 : w.val 1 = 1 := by
  rw [val_of_mem18 w w.A.one_mem]; exact map_one w.φ

theorem val_zero2 : w.val 0 = 0 := by
  rw [val_of_mem18 w w.A.zero_mem]; exact map_zero w.φ

theorem val_pow2 {x : R} (hx : x ∈ w.A) (n : ℕ) : w.val (x ^ n) = w.val x ^ n := by
  induction n with
  | zero => simp [val_one2]
  | succ n ih => rw [pow_succ, mem_and_val_mul w (w.A.pow_mem hx n) hx, ih, pow_succ]

theorem mem_and_val_sum2 {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ w.A) :
    ∑ i ∈ s, f i ∈ w.A ∧ w.val (∑ i ∈ s, f i) = ∑ i ∈ s, w.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_zero2, w.A.zero_mem]
  | insert a s ha ih =>
    have ih := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hAtInserted := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨w.A.add_mem hAtInserted ih.1, by rw [mem_and_val_add w hAtInserted ih.1, ih.2]⟩

theorem val_inv20 {x : R} (hx : x ∈ w.A) (hx' : x⁻¹ ∈ w.A) (h0 : x ≠ 0) : w.val x⁻¹ = (w.val x)⁻¹ := by
  have h := mem_and_val_mul w hx hx'
  rw [mul_inv_cancel₀ h0, val_one2] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem val_ne_zero9 {x : R} (hx : x ∈ w.A) (hx' : x⁻¹ ∈ w.A) (h0 : x ≠ 0) : w.val x ≠ 0 := by
  intro h
  have h1 := mem_and_val_mul w hx hx'
  rw [mul_inv_cancel₀ h0, val_one2, h, zero_mul] at h1
  exact one_ne_zero h1

end Point

section Spec
variable {k F : Type} [Field k] [Field F] (z : RationalPoint2 k F)

theorem coeff_specializePolynomial (B : k[X]) (j : ℕ) : (specializePolynomial z B).coeff j = z.val (B.coeff j) := by
  classical
  simp only [specializePolynomial, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, val_zero2]

theorem nat_degree_specialize_le2 (B : k[X]) : (specializePolynomial z B).natDegree ≤ B.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rw [coeff_specializePolynomial, coeff_eq_zero_of_natDegree_lt hj, val_zero2]

theorem specializePolynomial_zero : specializePolynomial z 0 = 0 := by simp [specializePolynomial]

theorem specializePolynomial_ne_zero {B : k[X]} (h : z.val B.leadingCoeff ≠ 0) : specializePolynomial z B ≠ 0 := fun h0 => h (by
  rw [Polynomial.leadingCoeff, ← coeff_specializePolynomial, h0, coeff_zero])

theorem coeff_spec (G : k[X][X]) (i : ℕ) : (spec z G).coeff i = specializePolynomial z (G.coeff i) := by
  classical
  simp only [spec, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, specializePolynomial_zero]

theorem natDegree_spec (G : k[X][X]) (h : z.val G.leadingCoeff.leadingCoeff ≠ 0) :
    (spec z G).natDegree = G.natDegree :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [coeff_spec, coeff_eq_zero_of_natDegree_lt hj, specializePolynomial_zero])
    (by rw [coeff_spec]; exact specializePolynomial_ne_zero z h)

variable {K K' : Type} [Field K] [Algebra k K] [Field K'] [Algebra F K'] (w : RationalPoint2 K K')

theorem aeval_mem_and_val2
    (hz : ∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c))
    {t : K} (ht : t ∈ w.A) {B : k[X]} (hB : ∀ j, B.coeff j ∈ z.A) :
    aeval t B ∈ w.A ∧ w.val (aeval t B) = aeval (w.val t) (specializePolynomial z B) := by
  have hValLe7 : ∀ j ∈ B.support, algebraMap k K (B.coeff j) * t ^ j ∈ w.A := fun j _ =>
    w.A.mul_mem (hz _ (hB j)).1 (w.A.pow_mem ht j)
  have hs := mem_and_val_sum2 w B.support _ hValLe7
  have heq : aeval t B = ∑ j ∈ B.support, algebraMap k K (B.coeff j) * t ^ j := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  refine ⟨heq ▸ hs.1, ?_⟩
  rw [heq, hs.2, specializePolynomial, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mem_and_val_mul w (hz _ (hB j)).1 (w.A.pow_mem ht j), (hz _ (hB j)).2, val_pow2 w ht, aeval_monomial]

end Spec

section Basis
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']

variable (F) in
def Specialises2 (w : RationalPoint2 K K') (t' : K') (x : K) : Prop := x ∈ w.A ∧ w.val x ∈ F⟮t'⟯

variable (F) in
def coordinatesSpecialise {t : K} {ι : Type} (b : Basis ι k⟮t⟯ K) (w : RationalPoint2 K K') (t' : K') (x : K) : Prop :=
  ∀ a, Specialises2 F w t' (b.repr x a : K)

variable {w : RationalPoint2 K K'} {t' : K'}

theorem Specialises2.add {x y : K} (hx : Specialises2 F w t' x) (hy : Specialises2 F w t' y) :
    Specialises2 F w t' (x + y) :=
  ⟨w.A.add_mem hx.1 hy.1, by rw [mem_and_val_add w hx.1 hy.1]; exact add_mem hx.2 hy.2⟩

theorem Specialises2.mul {x y : K} (hx : Specialises2 F w t' x) (hy : Specialises2 F w t' y) :
    Specialises2 F w t' (x * y) :=
  ⟨w.A.mul_mem hx.1 hy.1, by rw [mem_and_val_mul w hx.1 hy.1]; exact mul_mem hx.2 hy.2⟩

theorem zero_specialises : Specialises2 F w t' 0 := ⟨w.A.zero_mem, by rw [val_zero2]; exact zero_mem _⟩

theorem one_specialises : Specialises2 F w t' 1 := ⟨w.A.one_mem, by rw [val_one2]; exact one_mem _⟩

theorem sum_specialises {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Specialises2 F w t' (f i)) :
    Specialises2 F w t' (∑ i ∈ s, f i) := by
  have hs := mem_and_val_sum2 w s f fun i hi => (h i hi).1
  exact ⟨hs.1, by rw [hs.2]; exact sum_mem fun i hi => (h i hi).2⟩

variable {t : K} {ι : Type} (b : Basis ι k⟮t⟯ K)

theorem val_eq_sum_coeff [Fintype ι] (hb : ∀ a, b a ∈ w.A) {x : K} (hx : coordinatesSpecialise F b w t' x) :
    x ∈ w.A ∧ w.val x = ∑ a, (⟨w.val (b.repr x a), (hx a).2⟩ : F⟮t'⟯) • w.val (b a) := by
  have hValLe7 : ∀ a ∈ Finset.univ, ((b.repr x a : k⟮t⟯) : K) * b a ∈ w.A := fun a _ =>
    w.A.mul_mem (hx a).1 (hb a)
  have hs := mem_and_val_sum2 w Finset.univ _ hValLe7
  have heq : x = ∑ a, ((b.repr x a : k⟮t⟯) : K) * b a := by
    conv_lhs => rw [← b.sum_repr x]
    rfl
  refine ⟨heq ▸ hs.1, ?_⟩
  calc w.val x = w.val (∑ a, ((b.repr x a : k⟮t⟯) : K) * b a) := congrArg w.val heq
    _ = _ := by
      rw [hs.2]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mem_and_val_mul w (hx a).1 (hb a)]
      rfl

theorem repr_val_eq_val_repr [Fintype ι] (hb : ∀ a, b a ∈ w.A) (b' : Basis ι F⟮t'⟯ K') (hb' : ∀ a, b' a = w.val (b a)) {x : K}
    (hx : coordinatesSpecialise F b w t' x) (a : ι) : (b'.repr (w.val x) a : K') = w.val (b.repr x a) := by
  rw [(val_eq_sum_coeff b hb hx).2]
  simp_rw [← hb']
  rw [b'.repr_sum_self]

theorem basis_coordinates_specialise [DecidableEq ι] (l : ι) : coordinatesSpecialise F b w t' (b l) := fun a => by
  rw [b.repr_self, Finsupp.single_apply]
  split_ifs
  · exact one_specialises
  · exact zero_specialises

theorem coordinatesSpecialise.add {x y : K} (hx : coordinatesSpecialise F b w t' x) (hy : coordinatesSpecialise F b w t' y) :
    coordinatesSpecialise F b w t' (x + y) := fun a => by
  rw [map_add, Finsupp.add_apply, IntermediateField.coe_add]
  exact (hx a).add (hy a)

theorem coordinatesSpecialise.smul {x : K} (hx : coordinatesSpecialise F b w t' x) {s : k⟮t⟯}
    (hs : Specialises2 F w t' (s : K)) : coordinatesSpecialise F b w t' (s • x) := fun a => by
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
  exact hs.mul (hx a)

theorem sum_coordinates_specialise {κ : Type} (s : Finset κ) (f : κ → K) (h : ∀ i ∈ s, coordinatesSpecialise F b w t' (f i)) :
    coordinatesSpecialise F b w t' (∑ i ∈ s, f i) := fun a => by
  rw [map_sum, Finsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  exact sum_specialises s _ fun i hi => h i hi a

theorem coordinates_specialise_of_expansion [Fintype ι] (c : ι → K) (hc : ∀ a, c a ∈ k⟮t⟯) (hs : ∀ a, Specialises2 F w t' (c a)) :
    coordinatesSpecialise F b w t' (∑ a, c a * b a) := by
  classical
  refine sum_coordinates_specialise b _ _ fun a _ => ?_
  have h := (basis_coordinates_specialise (w := w) (t' := t') (F := F) b a).smul b (s := ⟨c a, hc a⟩) (hs a)
  exact h

theorem coordinatesSpecialise.mul [Fintype ι] (hMulCoords : ∀ l l', coordinatesSpecialise F b w t' (b l * b l')) {x y : K}
    (hx : coordinatesSpecialise F b w t' x) (hy : coordinatesSpecialise F b w t' y) : coordinatesSpecialise F b w t' (x * y) := by
  have hbx : ∀ l, coordinatesSpecialise F b w t' (b l * y) := by
    intro l
    rw [← b.sum_repr y, Finset.mul_sum]
    refine sum_coordinates_specialise b _ _ fun l' _ => ?_
    rw [mul_smul_comm]
    exact (hMulCoords l l').smul b (hy l')
  rw [← b.sum_repr x, Finset.sum_mul]
  refine sum_coordinates_specialise b _ _ fun l _ => ?_
  rw [smul_mul_assoc]
  exact (hbx l).smul b (hx l)

end Basis

section Trace
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']
  {w : RationalPoint2 K K'} {t' : K'} {t : K} {ι : Type} [Fintype ι] (b : Basis ι k⟮t⟯ K)

theorem val_trace_eq_trace_val [DecidableEq ι] (hb : ∀ a, b a ∈ w.A) (b' : Basis ι F⟮t'⟯ K') (hb' : ∀ a, b' a = w.val (b a))
    (hMulCoords : ∀ l l', coordinatesSpecialise F b w t' (b l * b l')) {x : K} (hx : coordinatesSpecialise F b w t' x) :
    w.val (Algebra.trace k⟮t⟯ K x : K) = (Algebra.trace F⟮t'⟯ K' (w.val x) : K') := by
  have hxa : ∀ a, coordinatesSpecialise F b w t' (x * b a) := fun a => hx.mul b hMulCoords (basis_coordinates_specialise b a)
  rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b', Matrix.trace, Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum,
    (mem_and_val_sum2 w _ _ fun a _ => (hxa a a).1).2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hb' a, ← mem_and_val_mul w (val_eq_sum_coeff b hb hx).1 (hb a), repr_val_eq_val_repr b hb b' hb' (hxa a)]

theorem specialized_basis_spans_of_generator (hb : ∀ a, b a ∈ w.A) (hMulCoords : ∀ l l', coordinatesSpecialise F b w t' (b l * b l'))
    (h1 : coordinatesSpecialise F b w t' 1) {y : K} (hy : coordinatesSpecialise F b w t' y) {y' : K'} (hyv : w.val y = y')
    (hadj : Algebra.adjoin F⟮t'⟯ {y'} = ⊤) :
    ⊤ ≤ Submodule.span F⟮t'⟯ (Set.range fun a => w.val (b a)) := by
  have hPowersSpecialise : ∀ n : ℕ, coordinatesSpecialise F b w t' (y ^ n) := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact ih.mul b hMulCoords hy
  have hmem : ∀ n : ℕ, y' ^ n ∈ Submodule.span F⟮t'⟯ (Set.range fun a => w.val (b a)) := by
    intro n
    rw [← hyv, ← val_pow2 w (val_eq_sum_coeff b hb hy).1, (val_eq_sum_coeff b hb (hPowersSpecialise n)).2]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  intro v _
  have hVMemAdjoin : v ∈ Algebra.adjoin F⟮t'⟯ {y'} := hadj ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hVMemAdjoin
  obtain ⟨p, rfl⟩ := hVMemAdjoin
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_sum_range]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i)

end Trace

section Rational
variable {k K F K' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Field K'] [Algebra F K']

theorem exists_aeval_ratio_of_adjoin_simple {t : K} (s : k⟮t⟯) :
    ∃ p q : k[X], aeval t q ≠ 0 ∧ (s : K) = aeval t p * (aeval t q)⁻¹ := by
  obtain ⟨p, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff k (s : K)).mp s.2
  by_cases hq : aeval t q = 0
  · exact ⟨0, 1, by simp, by rw [h, hq, div_zero]; simp⟩
  · exact ⟨p, q, hq, by rw [h, div_eq_mul_inv]⟩

theorem aeval_ratio_specialises (z : RationalPoint2 k F) (w : RationalPoint2 K K')
    (hz : ∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c))
    {t : K} (ht : t ∈ w.A) {t' : K'} (htv : w.val t = t') {p q : k[X]}
    (hp : ∀ j, p.coeff j ∈ z.A) (hq : ∀ j, q.coeff j ∈ z.A) (hEvalNe55 : aeval t q ≠ 0) (hinv : (aeval t q)⁻¹ ∈ w.A) :
    Specialises2 F w t' (aeval t p * (aeval t q)⁻¹) := by
  have hP := aeval_mem_and_val2 z w hz ht hp
  have hQ := aeval_mem_and_val2 z w hz ht hq
  refine ⟨w.A.mul_mem hP.1 hinv, ?_⟩
  rw [mem_and_val_mul w hP.1 hinv, val_inv20 w hQ.1 hinv hEvalNe55, hP.2, hQ.2, htv]
  exact mul_mem (algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _))
    (inv_mem (algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)))

end Rational

section Derivation
open TrivSqZeroExt

theorem exists_derivation_eq_one {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] {t : K}
    (ht : Transcendental F t) [FiniteDimensional F⟮t⟯ K] : ∃ D : Derivation F K K, D t = 1 := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hx : AlgebraicIndependent F (fun _ : Unit => t) := algebraicIndependent_unique_type_iff.mpr ht
  let evalSqZero : MvPolynomial Unit F →ₐ[F] TrivSqZeroExt K K := MvPolynomial.aeval fun _ => inl t + inr 1
  have h0 : (fstHom F K K).comp evalSqZero = MvPolynomial.aeval fun _ : Unit => t :=
    MvPolynomial.algHom_ext fun i => by simp [evalSqZero]
  have hFstEvalEq : ∀ p, (evalSqZero p).fst = MvPolynomial.aeval (fun _ : Unit => t) p := fun p => by
    rw [← h0]; rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial Unit F), IsUnit (evalSqZero y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, hFstEvalEq, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hx (by rw [h, map_zero]))
  let σ1 : FractionRing (MvPolynomial Unit F) →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial Unit F)) (g := evalSqZero.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p) = evalSqZero p :=
    fun p => IsLocalization.lift_eq _ _
  let : Algebra F (FractionRing (MvPolynomial Unit F)) := OreLocalization.instAlgebra
  let L := IntermediateField.adjoin F (Set.range fun _ : Unit => t)
  let e : FractionRing (MvPolynomial Unit F) ≃+* L := hx.aevalEquivField.toRingEquiv
  have he : ∀ p, (e (algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p) : K) =
      MvPolynomial.aeval (fun _ : Unit => t) p := hx.aevalEquivField_algebraMap_apply_coe
  let sigmaDual : L →+* TrivSqZeroExt K K := σ1.comp e.symm.toRingHom
  have hfst : ∀ l : L, (sigmaDual l).fst = l := by
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    have key : (fstHom F K K).toRingHom.comp σ1 = L.val.toRingHom.comp e.toRingHom := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial Unit F)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = ((e (algebraMap _ _ p) : L) : K)
      rw [hσ1, hFstEvalEq, he]
    show (σ1 (e.symm (e a))).fst = ((e a : L) : K)
    rw [RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun key a
  have hEvalMemLift : ∀ (p : MvPolynomial Unit F) (y : K) (hy : y ∈ L), MvPolynomial.aeval (fun _ : Unit => t) p = y →
      sigmaDual ⟨y, hy⟩ = evalSqZero p := by
    intro p y hy hpy
    have : e.symm ⟨y, hy⟩ = algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext ((he p).trans hpy).symm
    show σ1 (e.symm _) = _
    rw [this, hσ1]
  have hL : L = F⟮t⟯ := by simp only [L, Set.range_const]
  have : FiniteDimensional L K := by rw [hL]; infer_instance
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let : Algebra L (TrivSqZeroExt K K) := sigmaDual.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[L] K :=
    { (fstHom F K K).toRingHom with commutes' := fun l => hfst l }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have hKerNilpotent : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha c hc
    rw [RingHom.mem_ker] at ha hc
    change a.fst = 0 at ha
    change c.fst = 0 at hc
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hc]
  let σ : K →ₐ[L] TrivSqZeroExt K K := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) π hπ hKerNilpotent
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ hKerNilpotent y
  have hSigmaOnL : ∀ (y : K) (hy : y ∈ L), σ y = sigmaDual ⟨y, hy⟩ := fun y hy => σ.commutes ⟨y, hy⟩
  have hC : ∀ c : F, σ (algebraMap F K c) = inl (algebraMap F K c) := by
    intro c
    have hCMem : algebraMap F K c ∈ L := L.algebraMap_mem c
    rw [hSigmaOnL _ hCMem, hEvalMemLift (MvPolynomial.C c) _ hCMem (MvPolynomial.aeval_C _ _)]
    simp only [evalSqZero, MvPolynomial.aeval_C]
    rfl
  let f : K →ₗ[F] K :=
    { toFun := fun y => (σ y).snd
      map_add' := fun a c => by simp
      map_smul' := fun c y => by
        simp only [Algebra.smul_def, map_mul, hC, snd_mul, fst_inl, snd_inl, smul_zero, add_zero,
          RingHom.id_apply]
        rfl }
  refine ⟨Derivation.mk' f fun a c => ?_, ?_⟩
  · simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_mul, snd_mul, hσ, smul_eq_mul, op_smul_eq_mul]
    ring
  · have hTMemL : t ∈ L := IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
    show (σ t).snd = 1
    rw [hSigmaOnL t hTMemL, hEvalMemLift (MvPolynomial.X ()) t hTMemL (MvPolynomial.aeval_X _ _)]
    simp only [evalSqZero, MvPolynomial.aeval_X, snd_add, snd_inl, snd_inr, zero_add]

end Derivation

end BasisSpecialization

open BasisSpecialization in
theorem establish_basis_specialization : BasisSpecialization := by
  intro k K _ _ _ _ G t y 𝓑 hM hSubstEq
  subst hSubstEq
  classical
  let target : Option (Fin (𝓑.m + 1)) → K := fun o => o.elim y 𝓑.dual
  have hquot : ∀ r : Option (Fin (𝓑.m + 1)) × Fin (𝓑.m + 1), ∃ p q : k[X], aeval 𝓑.t q ≠ 0 ∧
      ((𝓑.ω.repr (target r.1) r.2 : k⟮𝓑.t⟯) : K) = aeval 𝓑.t p * (aeval 𝓑.t q)⁻¹ := fun r => exists_aeval_ratio_of_adjoin_simple _
  choose num den hden hnd using hquot
  let c₀ := G.leadingCoeff.leadingCoeff
  let coeffSet : Finset k := Finset.univ.biUnion fun l => Finset.univ.biUnion fun l' =>
    Finset.univ.biUnion fun a => (𝓑.table l l' a).coeffs
  let quotientBound : Finset k := Finset.univ.biUnion fun r => (num r).coeffs ∪ (den r).coeffs
  refine ⟨insert c₀ (insert c₀⁻¹ (coeffSet ∪ quotientBound)),
    insert 𝓑.t (Finset.univ.image 𝓑.ω ∪ Finset.univ.image fun r => (aeval 𝓑.t (den r))⁻¹), ?_⟩
  intro F _ _ z hZAux K' _ _ t' y' hM' w hValMem3 hz htv hyv
  have hCoeffMem : ∀ B : k[X], B.coeffs ⊆ coeffSet ∪ quotientBound → ∀ j, B.coeff j ∈ z.A := by
    intro B hB j
    by_cases hj : B.coeff j = 0
    · rw [hj]; exact z.A.zero_mem
    · exact hZAux.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hB (coeff_mem_coeffs hj))))
  have hTableCoeffMem : ∀ l l' a j, (𝓑.table l l' a).coeff j ∈ z.A := fun l l' a =>
    hCoeffMem _ fun x hx => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨l', Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩⟩⟩)
  have hNumCoeffMem : ∀ r j, (num r).coeff j ∈ z.A := fun r => hCoeffMem _ fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_left _ hx⟩)
  have hDenCoeffMem : ∀ r j, (den r).coeff j ∈ z.A := fun r => hCoeffMem _ fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_union_right _ hx⟩)
  have ht : 𝓑.t ∈ w.A := hValMem3.1 _ (Finset.mem_insert_self _ _)
  have hb : ∀ a, 𝓑.ω a ∈ w.A := fun a => hValMem3.1 _ (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  have hinv : ∀ r, (aeval 𝓑.t (den r))⁻¹ ∈ w.A := fun r => hValMem3.1 _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))))
  have hspec : ∀ r : Option (Fin (𝓑.m + 1)) × Fin (𝓑.m + 1), Specialises2 F w t' (𝓑.ω.repr (target r.1) r.2 : K) := fun r => by
    rw [hnd r]
    exact aeval_ratio_specialises z w hz ht htv (hNumCoeffMem r) (hDenCoeffMem r) (hden r) (hinv r)
  have hTableEval : ∀ l l' a, Specialises2 F w t' (aeval 𝓑.t (𝓑.table l l' a)) := fun l l' a => by
    have h := aeval_mem_and_val2 z w hz ht (hTableCoeffMem l l' a)
    exact ⟨h.1, by rw [h.2, htv]; exact algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)⟩
  have hMulCoords : ∀ l l', coordinatesSpecialise F 𝓑.ω w t' (𝓑.ω l * 𝓑.ω l') := fun l l' => by
    rw [𝓑.mul_eq]
    exact coordinates_specialise_of_expansion _ _ (fun a => algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k _))
      (hTableEval l l')
  have hy : coordinatesSpecialise F 𝓑.ω w t' y := fun a => hspec (none, a)
  have hDualSpecialise : ∀ l, coordinatesSpecialise F 𝓑.ω w t' (𝓑.dual l) := fun l a => hspec (some l, a)
  have h1 : coordinatesSpecialise F 𝓑.ω w t' 1 := 𝓑.atZero ▸ basis_coordinates_specialise _ 0
  have hGNe : G ≠ 0 := ne_zero_of_natDegree_gt hM.natDegree_pos
  have hc₀ : c₀ ≠ 0 := leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hGNe)
  have hcZeroValNe : z.val c₀ ≠ 0 := val_ne_zero9 z (hZAux.1 _ (Finset.mem_insert_self _ _))
    (hZAux.1 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hc₀
  have hrank : finrank F⟮t'⟯ K' = 𝓑.m + 1 := by
    rw [← hM'.natDegree_eq, natDegree_spec z G hcZeroValNe, hM.natDegree_eq, finrank_eq_card_basis 𝓑.ω,
      Fintype.card_fin]
  have : FiniteDimensional F⟮t'⟯ K' := Module.finite_of_finrank_pos (by rw [hrank]; omega)
  have hadj : Algebra.adjoin F⟮t'⟯ {y'} = ⊤ := by
    have htop : IntermediateField.adjoin F⟮t'⟯ {y'} = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [adjoin_simple_adjoin_simple, restrictScalars_top]
      exact hM'.adjoin_eq
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite _ _).isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  have hSpecialisationResult := specialized_basis_spans_of_generator 𝓑.ω hb hMulCoords h1 hy hyv hadj
  have hli : LinearIndependent F⟮t'⟯ (fun a => w.val (𝓑.ω a)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hSpecialisationResult (by rw [hrank, Fintype.card_fin])
  let b' := Basis.mk hli hSpecialisationResult
  have hb' : ∀ a, b' a = w.val (𝓑.ω a) := fun a => Basis.mk_apply hli hSpecialisationResult a
  obtain ⟨D, hD⟩ := exists_derivation_eq_one hM'.transcendental
  refine ⟨{
      t := t'
      transcendental := hM'.transcendental
      m := 𝓑.m
      ω := b'
      d := 𝓑.d
      atZero := by rw [hb', 𝓑.atZero, val_one2]
      d_zero := 𝓑.d_zero
      d_pos := 𝓑.d_pos
      traceZero := fun l hl => ?_
      table := fun l l' a => specializePolynomial z (𝓑.table l l' a)
      mul_eq := fun l l' => ?_
      tableIntegral := fun l l' a h => ?_
      dual := fun l => w.val (𝓑.dual l)
      deltaBound := fun l l' => ?_
      D := D
      hTrans4 := hD }, Equiv.refl _, rfl, fun a => ?_⟩
  · apply Subtype.ext
    rw [hb', ← val_trace_eq_trace_val 𝓑.ω hb b' hb' hMulCoords (basis_coordinates_specialise _ l), 𝓑.traceZero l hl]
    simp [val_zero2]
  · rw [hb', hb', ← mem_and_val_mul w (hb l) (hb l'), 𝓑.mul_eq,
      (mem_and_val_sum2 w _ _ fun a _ => w.A.mul_mem (hTableEval l l' a).1 (hb a)).2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mem_and_val_mul w (hTableEval l l' a).1 (hb a), (aeval_mem_and_val2 z w hz ht (hTableCoeffMem l l' a)).2, htv, hb']
  · have hT : 𝓑.table l l' a ≠ 0 := fun h0 => h (by rw [h0, specializePolynomial_zero])
    exact (Nat.add_le_add_right (nat_degree_specialize_le2 z _) _).trans (𝓑.tableIntegral l l' a hT)
  · apply Subtype.ext
    rw [hb', ← mem_and_val_mul w (hb l) (val_eq_sum_coeff 𝓑.ω hb (hDualSpecialise l')).1,
      ← val_trace_eq_trace_val 𝓑.ω hb b' hb' hMulCoords ((basis_coordinates_specialise _ l).mul _ hMulCoords (hDualSpecialise l')), 𝓑.deltaBound]
    split_ifs <;> simp [val_one2, val_zero2]
  · show w.val (𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1) = t' ^ (a.2 : ℕ) * w.val (𝓑.dual a.1)
    rw [mem_and_val_mul w (w.A.pow_mem ht _) (val_eq_sum_coeff 𝓑.ω hb (hDualSpecialise a.1)).1, val_pow2 w ht, htv]

end ArithmeticCore.HankelDeterminantsAndCurves
