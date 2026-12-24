/- Reading edition
Transfers conditions determined by coordinate valuation comparisons from all but finitely
many primes to an explicit prime threshold, including conditions on extended coordinate
images.
-/

import P.SpecialPoints.E.EffectiveModelAndReductionSpecs
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.SpecialPoints.A.AckermannIterateAndEquivalence
import P.PureShimura.A.AlmostAllPrimesCombinators
import P.PureShimura.V.ValuationSubringBasics

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M.ValuationComparisonTransfer
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3 Matrix MvPolynomial AlgebraicHeight
attribute [local irreducible] scale2
variable {R R' : ℕ} {V V' : ValuationSubring ℂ} {κ ι : Type}
section
variable {α β γ : Type} [FiniteCoords ℂ α] [FiniteCoords ℂ β] [FiniteCoords ℂ γ] {a a' : α}
def FieldInequalityAt (V : ValuationSubring ℂ) (a : α) (V' : ValuationSubring ℂ) (a' : α) : Prop := ∀ i j : Option (FiniteCoords.ι ℂ α),
  V.valuation (i.elim 1 (FiniteCoords.e a)) ≤ V.valuation (j.elim 1 (FiniteCoords.e a)) ↔ V'.valuation (i.elim 1 (FiniteCoords.e a')) ≤ V'.valuation (j.elim 1 (FiniteCoords.e a'))
def unitMonomialSupport (χ : Finset (κ →₀ ℕ)) (V : ValuationSubring ℂ) (w : κ → ℂ) : Prop := (∀ i, V.valuation (w i) ≤ V.valuation 1) ∧
  ∃ c ∈ χ, ∀ i ∈ c.support, V.valuation 1 ≤ V.valuation (w i)
theorem FieldInequalityAt.unitMonomialSupport_iff (h : FieldInequalityAt V a V' a') (χ : Finset (κ →₀ ℕ)) (k : κ → FiniteCoords.ι ℂ α) : unitMonomialSupport χ V (FiniteCoords.e a ∘ k) ↔ unitMonomialSupport χ V' (FiniteCoords.e a' ∘ k) :=
  (forall_congr' fun i => h (some (k i)) none).and (exists_congr fun _ => and_congr_right' (forall₂_congr fun i _ => h none (some (k i))))
theorem translateWitt (b : ScaleAtLeast65536 R) (c : lexKey ℂ α ≤ R) {G : α → Prop} (g : coeffBound2 R G) {Φ : ValuationSubring ℂ → α → Prop}
    (φ : ∀ V a V' a', FieldInequalityAt V a V' a' → Φ V a → Φ V' a') (h : ForAlmostAllPrimes fun _ V => ∀ a, G a → Φ V a) : Ab (A 2 R) fun _ V => ∀ a, G a → Φ V a := by
  have l := le_ack_iterate2 1 R
  have b' : 65536 ≤ R := b
  refine K.everyAtom.equivariant_exponent_bounds _ (fun V _ => ∀ a, G a → Φ V a) (b'.trans (le_ack_iterate2 2 R)) (fun w _ w' _ e s a' u => ?_) fun n => ?_
  · obtain ⟨a, e⟩ := K.everyAtom.valuation_equivalence_extension Unit α (A 1 R) (b'.trans l) (Nat.zero_le _) (c.trans l) w' () w () (fun P Q p q => (e P Q p q).symm) a'
    replace e : Eqv valuationOrder (A 1 R) w' a' w a := eqv_snd (a := ((), a')) (a' := ((), a)) e
    have k : ∀ i : Option (FiniteCoords.ι ℂ α), productCoeff (A 1 R) (i.elim (C ((1 : ℤ) : ℂ)) X : MvPolynomial _ ℂ) ∧
        ∀ a : α, PureShimuraBounds2.ev a (i.elim (C ((1 : ℤ) : ℂ)) X) = i.elim 1 (FiniteCoords.e a) := by
      rintro (_ | i)
      exacts [⟨boundedPoly_C (of_int_cast_abs_le (abs_le.2 ⟨by omega, by omega⟩) (by omega)), fun _ => by simp [PureShimuraBounds2.ev]⟩, ⟨poly_bound_X (by omega) i, fun _ => eval_X _⟩]
    refine φ _ a _ a' (fun i j => ?_) (s a (g () a' () a (fun P Q p q => ?_) u))
    · rw [← (k i).2, ← (k i).2, ← (k j).2, ← (k j).2]; exact (e _ _ (k i).1 (k j).1).symm
    · simpa [valuationOrder, complexEquality, PureShimuraBounds2.ev, sub_eq_zero] using e _ _ (permutation_expansion_mono (FieldClosureComparison.productCoeff_sub p q (by omega)) (iterate_le_A_one_of_large b)) (boundedPoly_C (bounded_zero3 (by omega)))
  obtain ⟨N, o, h⟩ := h
  obtain ⟨p, u, v⟩ := Nat.exists_infinite_primes (n + N + 1)
  have := (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 v.ne_zero)).2 (Nat.prime_iff_prime_int.1 v)
  obtain ⟨W, w⟩ := AsympMonotone.T.exists_valuationSubring_of_prime (Int.castRingHom ℂ).injective_int (.span {(p : ℤ)})
  replace w : W.valuation p < 1 := by simpa using (w p).2.2 (Ideal.mem_span_singleton_self _)
  exact ⟨p, v, by omega, W, w, h p v (Nat.not_dvd_of_pos_of_lt o (by omega)) W w⟩
theorem isAlgebraicOverCoords_mono2 {b : β} (h : firstRadius ℂ R a b) (l : R ≤ R') : firstRadius ℂ R' a b := fun j => (h j).imp fun _ h => ⟨permutation_expansion_mono h.1 l, h.2⟩
theorem bounded_dependence_pair_left {b : β} {c : γ} (h : firstRadius ℂ R b c) : firstRadius ℂ R (a, b) c := fun j => by
  obtain ⟨P, p, q, t, u⟩ := h j
  have e : ∀ t : ℂ, PureShimuraBounds2.ev ((a, b), t) (rename (Sum.map .inr id) P) = PureShimuraBounds2.ev (b, t) P := fun t =>
    (eval_rename _ _ P).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  exact ⟨_, boundedPoly_rename (Sum.inr_injective.sumMap Function.injective_id) p, (e _).trans q, t, (e t).trans_ne u⟩
theorem coordinate_count_function [Fintype κ] : lexKey ℂ (κ → ℂ) = Fintype.card κ := (Fintype.card_prod κ Unit).trans (by simp)
theorem lexKey_prod_le [Fintype κ] [Fintype ι] (p : Fintype.card κ ≤ R) (q : Fintype.card ι ≤ R) : lexKey ℂ ((κ → ℂ) × (ι → ℂ)) ≤ A 1 R :=
  (Fintype.card_sum.trans_le (add_le_add (coordinate_count_function.trans_le p) (coordinate_count_function.trans_le q))).trans
    (le_trans (by omega) ((FieldClosureComparison.leading_block_matrix_bound le_rfl).trans (ack_le_ack (by omega) (le_refl R))))
end
theorem prime_threshold_mono {P} (h : Ab R P) (l : R ≤ R') : Ab R' P := fun p a b => h p a (l.trans_lt b)
variable {T T₁ : AuxiliaryBounds} {m m' : T.termModel} {f : T.R} {x : T.X}
theorem frobeniusNorm_mono (h : FrobeniusNorm m R) (l : R ≤ R') : FrobeniusNorm m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, fun _ _ _ _ e => h.2.2.2.2.2 _ _ _ _ (FieldClosureComparison.eqv_mono2 e l)⟩
theorem isBoundedIntegral_mono (h : IsBoundedIntegral m R f) (l : R ≤ R') : IsBoundedIntegral m R' f :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).imp fun _ k => ⟨permutation_expansion_mono k.1 l, k.2⟩, h.2.2.2⟩
theorem model_condition_iff_unit_support : m.CoordinateFamily V x ↔ unitMonomialSupport m.χ V (hCrossIntegral m x) := by
  simp only [unitMonomialSupport, map_one, termModel.CoordinateFamily, ← V.valuation_le_one_iff]
  refine and_congr_right fun h => exists_congr fun c => and_congr_right' ?_
  simp only [termModel.generatorMonomial, Finsupp.prod, map_prod, map_pow]
  exact (Finset.prod_eq_one_iff_of_le_one' fun i _ => pow_le_one₀ zero_le' (h i)).trans (forall₂_congr fun i a =>
    (pow_eq_one_iff_of_nonneg zero_le' (Finsupp.mem_support_iff.1 a)).trans (h i).ge_iff_eq.symm)
theorem map_mem_integral_ring {m₁ : T₁.termModel} (φ : T.R →ₐ[AlgNumbers] T₁.R) (a : ∀ i, φ (m.z i) ∈ m₁.B V ⊥) (h : f ∈ m.B V ⊥) : φ f ∈ m₁.B V ⊥ :=
  have k : ∀ f ∈ m.A V ⊤, φ f ∈ m₁.B V ⊥ := m.aLeM (S := (m₁.B V ⊥).comap (φ : T.R →+* T₁.R))
    (fun c h => show φ _ ∈ m₁.B V ⊥ from φ.commutes c ▸ m₁.A_top_le_B bot_le (m₁.algebraMap_mem5 h)) a
  m₁.mem_integral_iff.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, isIntegral_trans (A := integralClosure (m₁.A V ⊤) T₁.R) _
    ((m.mem_integral_iff.1 h).2.map_of_comp_eq (((φ : T.R →+* T₁.R).comp (m.A V ⊤).subtype).codRestrict _ fun b => (m₁.mem_integral_iff.1 (k _ b.2)).2)
      (φ : T.R →+* T₁.R) rfl)⟩
theorem taggedConsistencyRows (g : T.G) (f : T.R) : T.ρ g (T.ρ g⁻¹ f) = f := by rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
theorem eval_inverse_action (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [← T.ev_smul_action g, taggedConsistencyRows]
theorem eval2 (m : T.termModel) (f : T.R) (x : T.X) : {b | ∃ y, hCrossIntegral m y = hCrossIntegral m x ∧ T.ev y f = b}.Finite := by
  obtain ⟨P, a, b, c⟩ := m.exists_polynomial_simple_root f
  refine (Polynomial.finite_setOf_isRoot (a.map (T.ev x : T.R →+* ℂ)).ne_zero).subset ?_
  rintro _ ⟨y, e, rfl⟩
  rw [show P.map (T.ev x : T.R →+* ℂ) = P.map (T.ev y : T.R →+* ℂ) from Polynomial.ext fun n => by
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact Algebra.adjoin_le (S := AlgHom.equalizer (T.ev x) (T.ev y)) (by rintro _ ⟨i, rfl⟩; exact (congrFun e i).symm) ((m.full _).1 (c n).1)]
  exact Polynomial.IsRoot.map b
variable {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F)
include g
theorem A_le (j : ℕ) (x : ℕ) (h : j ≤ 9 := by omega) : A j x ≤ F x := (monotone_A h x).trans (g.le x)
theorem smul_up_eq_self (j : ℕ) (h : j ≤ 99 := by omega) : F^[j] R ≤ hxPolar F R := Function.monotone_iterate_of_id_le (A_le g 0) h R
theorem inducedMap (compatibleVectors : IntegralEvaluationRangeCoefficientBound F) (h : FrobeniusNorm m R) [Fintype ι] (u : ι → T.R) (c : Fintype.card ι ≤ R) (s : ∀ i, IsBoundedIntegral m R (u i))
    (Φ : ValuationSubring ℂ → (m.κ → ℂ) × (ι → ℂ) → Prop) (φ : ∀ V a V' a', FieldInequalityAt V a V' a' → Φ V a → Φ V' a')
    (a : ForAlmostAllPrimes fun _ V => ∀ x, Φ V (hCrossIntegral m x, fun i => T.ev x (u i))) : Ab (F (F R)) fun _ V => ∀ x, Φ V (hCrossIntegral m x, fun i => T.ev x (u i)) :=
  fun p b d V e x => prime_threshold_mono (translateWitt (le_trans h.1 (A_le g 0 R)) ((lexKey_prod_le h.2.1 c).trans (A_le g 1 R)) (compatibleVectors T m R h ι u c s) φ
    (SpanProof.mono22 a fun _ _ k => Set.forall_mem_range.2 k)) (A_le g 2 _) p b d V e _ ⟨x, rfl⟩
theorem pow_bound_le_counting_bound (compatibleVectors : IntegralEvaluationRangeCoefficientBound F) : BoundedPolynomialForIntegrality (hxPolar F) := fun T m R h ι _ f u c a b P e o => by
  subst e
  exact prime_threshold_mono (inducedMap g compatibleVectors (frobeniusNorm_mono h (A_le g 0 R)) (fun o : Option ι => o.elim f u) (Fintype.card_option.trans_le
    ((c.trans_lt (lt_ack_right 6 R)).trans_le (A_le g 1 R))) (by rintro (_ | i); exacts [isBoundedIntegral_mono a (A_le g 0 R), isBoundedIntegral_mono (b i) (A_le g 0 R)])
    (fun V w => ∃ i, V.valuation (w.2 none) ≤ V.valuation (w.2 (some i)))
    (fun _ _ _ _ k => .imp fun i => (k (some (.inr (none, ()))) (some (.inr (some i, ())))).1) o) (smul_up_eq_self g 3)
theorem exists_iterated_contraction (hBranch8 : PureShimura2.Lattice3.BoundedSymplecticDiagonalization) (en : BoundedIntegralProps F) (compatibleVectors : IntegralEvaluationRangeCoefficientBound F) : M.BoundedSymplecticDiagonalization (hxPolar F) := fun T₁ m₁ R h T m L h' l p a b V c => by
  have e : ∀ V y j, (∃ t : ℂˣ, t.1 = L.s j y ∧ m.CoordinateFamily V (t • L.l y)) ↔ unitMonomialSupport m.χ V fun i => T₁.ev y (L.lam j (m.z i)) := fun V y j => by
    refine ⟨fun ⟨t, u, v⟩ => by simp only [SpanProof.ev_lam_eq_ev_smul L u]; exact model_condition_iff_unit_support.1 v, fun v => ?_⟩
    obtain ⟨c, u, w⟩ := v.2
    obtain ⟨i, k⟩ := Finsupp.support_nonempty_iff.2 fun o : c = 0 => m.mapSub.1.ne' ((m.mapSub.2 c u).symm.trans (by rw [o, map_zero]))
    have n : L.s j y ≠ 0 := fun o => by simpa [(L.ev.2 j 1 _ (m.hOneLeZ2 i)).2 y, o] using w i k
    simp only [SpanProof.ev_lam_eq_ev_smul L (t := .mk0 _ n) rfl] at v
    exact ⟨.mk0 _ n, rfl, model_condition_iff_unit_support.2 v⟩
  refine ⟨fun j f => map_mem_integral_ring _ fun i => prime_threshold_mono ((en T₁ m₁ R h _).2 (l.2 j i)).2.1 (smul_up_eq_self g 0) p a b V c, fun y k => ?_⟩
  exact (prime_threshold_mono (inducedMap g compatibleVectors (frobeniusNorm_mono h (A_le g 0 R)) (fun i : Fin L.N × m.κ => L.lam i.1 (m.z i.2)) ((Fintype.card_prod _ _).trans_le
    ((FieldClosureComparison.mul_le_tensor_pow ((Fintype.card_fin _).trans_le l.1) h'.2.1).trans ((iterate_le_A_one_of_large (k := 1) h.1).trans (A_le g 1 R))))
    (fun i => isBoundedIntegral_mono (l.2 i.1 i.2) (A_le g 0 R)) (fun V w => unitMonomialSupport m₁.χ V w.1 → ∃ j, unitMonomialSupport m.χ V fun i => w.2 (j, i))
    (fun _ _ _ _ k u v => (u ((k.unitMonomialSupport_iff _ fun i => .inl (i, ())).2 v)).imp fun j => (k.unitMonomialSupport_iff _ fun i => .inr ((j, i), ())).1)
    (SpanProof.mono22 (hBranch8 T T₁ m m₁ L).1 fun _ V k y u => (k.2 y (model_condition_iff_unit_support.2 u)).imp fun j => (e V y j).1)) (smul_up_eq_self g 3) p a b V c y
      (model_condition_iff_unit_support.1 k)).imp fun j => (e V y j).2
end PureShimuraBounds2.M.ValuationComparisonTransfer
