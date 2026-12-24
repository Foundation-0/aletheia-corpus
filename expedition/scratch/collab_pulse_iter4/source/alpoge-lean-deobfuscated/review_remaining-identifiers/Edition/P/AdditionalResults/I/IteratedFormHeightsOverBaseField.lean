/- Reading edition
Repeats the bookkeeping for form evaluation over a general base field. It covers valuation
bounds, tower cardinality estimates, affine height inequalities, and how iterated form
maps scale valuations and projective membership.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.A.ArithmeticReductionPropositions
import P.AdditionalResults.B.BoundedIntegerPolynomialArithmetic
import P.AdditionalResults.A.AffineWeightedSystemHeightBounds
import P.AdditionalResults.E.ExceptionalityTransfersAlongInjections
set_option autoImplicit false

namespace ValuationHeights3.P
end ValuationHeights3.P
namespace DynamicalHeightDescent.P
open ValuationHeights3 ValuationHeights3.P
variable [HeightEliminationData]
open MvPolynomial hiding funext
open BoundContext ArithmeticBackground DerivationHeights SupplementaryConsequences ArithmeticCore.V.Vojta SupplementaryConsequences.C.Construction16 Finset
noncomputable section
attribute [local irreducible] SupplementaryConsequences.slotDegree
variable {A B : Type} {M e : ℕ}
theorem map_homogeneous_eval3 [CommRing A] [CommRing B] (φ : A →+* B) (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → A) :
    φ (hFixedPair c x) = hFixedPair (fun μ => φ (c μ)) fun l => φ (x l) := by
  simp only [hFixedPair, map_sum, map_mul, apply_ite φ, map_prod, map_pow, map_zero]
theorem aeval_homogeneous_form [Field A] [CommRing B] [Algebra A B] (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → B) :
    aeval x (C.polynomialFromCoefficients c) = hFixedPair (fun μ => algebraMap A B (c μ)) x := by
  simp only [C.polynomialFromCoefficients, hFixedPair, SupplementaryConditions.combinedGeneratorSystem, map_sum, map_smul, Algebra.smul_def, apply_ite (aeval x), map_prod, map_pow, map_zero, aeval_X,
    map_mul, AlgHom.commutes]
theorem is_homogeneous_form [Field A] (c : (Fin (M + 1) → Fin (e + 1)) → A) : (C.polynomialFromCoefficients c).IsHomogeneous e :=
  (homogeneousSubmodule _ A e).sum_mem fun μ _ => (homogeneousSubmodule _ A e).smul_mem _ (SupplementaryConditions.monomial_isHomogeneous μ)
theorem valuation_homogeneous_eval_le [Field A] (O : ValuationSubring A) {c : (Fin (M + 1) → Fin (e + 1)) → A} (h : ∀ μ, c μ ∈ O) (x : Fin (M + 1) → A) :
    O.valuation (hFixedPair c x) ≤ maxValuation2 O x ^ e := O.valuation.map_sum_le fun μ _ => by
  rw [map_mul]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h μ))).trans ?_
  split_ifs with q
  · rw [map_prod]
    exact (prod_le_prod fun l _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (InfiniteDepthScaling.valuation_le_sup_valuation O x l) _)).trans_eq
      ((prod_pow_eq_pow_sum _ _ _).trans (congrArg _ q))
  · exact (map_zero _).trans_le zero_le
theorem exists_valuation_eq_coordinate [Field A] {ι : Type} [Fintype ι] [Nonempty ι] (O : ValuationSubring A) (x : ι → A) : ∃ i, maxValuation2 O x = O.valuation (x i) :=
  (exists_mem_eq_sup univ univ_nonempty fun i => O.valuation (x i)).imp fun _ h => h.2

section
variable {σ τ τ' : Type} [Fintype τ] [Fintype τ'] {j m : ℕ} {P Q : MvPolynomial σ ℤ}
def TowerBounded (j m : ℕ) (P : MvPolynomial σ ℤ) : Prop := Bounded2 (T j m) P
theorem add_le_tower_succ {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a + b ≤ T (j + 1) m := boostedConfig 1 j ((Le.pairSub p).add (Le.pairSub q))
theorem mul_le_tower_succ {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a * b ≤ T (j + 1) m := boostedConfig 1 j ((Le.pairSub p).mul (Le.pairSub q))
theorem pow_le_tower_add_two2 {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a ^ b ≤ T (j + 2) m := boostedConfig 2 j ((Le.pairSub p).pow (Le.pairSub q))
theorem special_sets_and_minimal_closure {a : ℕ} (h : a ≤ m + 65536 := by omega) : a ≤ T j m := h.trans (exponent_le_slotDegree j _)
theorem TowerBounded.up {i : ℕ} (p : TowerBounded j m P) (h : j ≤ i := by omega) : TowerBounded i m P := bounded_mono184 (T_mono h le_rfl) p
theorem bounded_variable4 (i : σ) : TowerBounded j m (X i) := bounded_mono184 special_sets_and_minimal_closure (bounded_X8 i)
theorem bounded_one11 : TowerBounded j m (1 : MvPolynomial σ ℤ) := bounded_mono184 zero_le bounded_one6
theorem TowerBounded.mul (p : TowerBounded j m P) (q : TowerBounded j m Q) : TowerBounded (j + 1) m (P * Q) := bounded_mono184 (add_le_tower_succ le_rfl le_rfl) (bounded_mul50 p q)
theorem TowerBounded.sub2 (p : TowerBounded j m P) (q : TowerBounded j m Q) : TowerBounded (j + 1) m (P - Q) := bounded_mono184 (add_le_tower_succ le_rfl special_sets_and_minimal_closure) (bounded_sub7 p q)
theorem TowerBounded.pow (p : TowerBounded j m P) {n : ℕ} (h : n ≤ T j m) : TowerBounded (j + 1) m (P ^ n) := bounded_mono184 (mul_le_tower_succ h le_rfl) (bounded_pow3 p n)
theorem bounded_sum22 {f : τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i, TowerBounded j m (f i)) : TowerBounded (j + 1) m (∑ i, f i) :=
  bounded_mono184 (add_le_tower_succ le_rfl h) (bounded_sum_and_prod2 p).1
theorem bounded_prod21 {f : τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i, TowerBounded j m (f i)) : TowerBounded (j + 1) m (∏ i, f i) :=
  bounded_mono184 (mul_le_tower_succ h le_rfl) (bounded_sum_and_prod2 p).2
theorem bounded_det4 [DecidableEq τ] {f : τ → τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i l, TowerBounded j m (f i l)) :
    TowerBounded (j + 2) m (Matrix.of f).det := bounded_mono184 (mul_le_tower_succ (le_T_of_le_T h) (add_le_tower_succ le_rfl h)) (bounded_det5 p)
theorem card_fin_le_tower {n : ℕ} (h : n ≤ m + 65536 := by omega) : Fintype.card (Fin n) ≤ T j m := (Fintype.card_fin n).trans_le (special_sets_and_minimal_closure h)
theorem card_fun_le_tower [DecidableEq τ] (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ → τ') ≤ T (j + 2) m :=
  Fintype.card_fun.trans_le (pow_le_tower_add_two2 q p)
theorem card_prod_le_tower (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ × τ') ≤ T (j + 1) m :=
  (Fintype.card_prod _ _).trans_le (mul_le_tower_succ p q)
theorem card_sum_le_tower (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ ⊕ τ') ≤ T (j + 1) m :=
  Fintype.card_sum.trans_le (add_le_tower_succ p q)
theorem card_option_le_tower (p : Fintype.card τ ≤ T j m) : Fintype.card (Option τ) ≤ T (j + 1) m := Fintype.card_option.trans_le (add_le_tower_succ p special_sets_and_minimal_closure)
theorem card_sigma_fin_two_le_tower {ρ : Fin 2 → Type} [∀ a, Fintype (ρ a)] (p : ∀ a, Fintype.card (ρ a) ≤ T j m) : Fintype.card (Σ a, ρ a) ≤ T (j + 1) m :=
  (Fintype.card_sigma.trans (Fin.sum_univ_two _)).trans_le (add_le_tower_succ (p 0) (p 1))
theorem bounded_homogeneous_eval (h : M ≤ m) (h' : e ≤ m + 9) {c : (Fin (M + 1) → Fin (e + 1)) → MvPolynomial σ ℤ} {x : Fin (M + 1) → MvPolynomial σ ℤ}
    (p : ∀ μ, TowerBounded j m (c μ)) (q : ∀ l, TowerBounded j m (x l)) : TowerBounded (j + 4) m (hFixedPair c x) := bounded_sum22 (card_fun_le_tower (j := j + 1) card_fin_le_tower card_fin_le_tower) fun μ =>
  TowerBounded.mul (j := j + 2) (p μ).up (by
    split_ifs
    exacts [bounded_prod21 card_fin_le_tower fun l => (q l).pow (special_sets_and_minimal_closure (by have := (μ l).2; omega)), busemann_zero_left])
end

theorem affineHeight_outer_mul_le {ι ι' : Type} [Fintype ι] [Fintype ι'] (x : ι → Qbar) (y : ι' → Qbar) :
    algebraicTupleLogHeight (fun p : ι × ι' => x p.1 * y p.2) ≤ algebraicTupleLogHeight x + algebraicTupleLogHeight y := by
  by_cases h : x = 0 ∨ y = 0
  · rw [show (fun p : ι × ι' => x p.1 * y p.2) = fun _ => 0 from funext fun p => by rcases h with rfl | rfl <;> simp, affineHeight_const]
    exact add_nonneg (normalized_log_height_nonneg3 _) (normalized_log_height_nonneg3 _)
  · exact (affineHeight_mul_outer (not_or.1 h).1 (not_or.1 h).2).le
theorem affine_height_tensor_le_sum {ι : Type} [Fintype ι] (d : ℕ) (v : Fin d → ι → Qbar) : algebraicTupleLogHeight (fun J : Fin d → ι => ∏ s, v s (J s)) ≤ ∑ s, algebraicTupleLogHeight (v s) := by
  induction d with
  | zero => exact ((congrArg algebraicTupleLogHeight (funext fun J => Fin.prod_univ_zero _)).trans (affineHeight_const 1)).trans_le (Fin.sum_univ_zero _).ge
  | succ d ih =>
    rw [show (fun J : Fin (d + 1) → ι => ∏ s, v s (J s)) = (fun p : ι × (Fin d → ι) => v 0 p.1 * ∏ s : Fin d, v s.succ (p.2 s)) ∘
      fun J => (J 0, fun s => J s.succ) from funext fun J => Fin.prod_univ_succ _, Fin.sum_univ_succ]
    exact (ProjPolynomial.affine_height_comp_le _ _).trans ((affineHeight_outer_mul_le (v 0) fun J : Fin d → ι => ∏ s : Fin d, v s.succ (J s)).trans
      (add_le_add le_rfl (ih fun s => v s.succ)))
theorem affine_height_option_le_sum {d : ℕ} (b : Fin d → Qbar) : algebraicTupleLogHeight (fun o : Option (Fin d) => o.elim 1 b) ≤ ∑ s, algebraicTupleLogHeight ![1, b s] := by
  refine le_trans (le_of_eq (congrArg algebraicTupleLogHeight (funext fun o => ?_))) ((ProjPolynomial.affine_height_comp_le _ fun (o : Option (Fin d)) s =>
    if o = some s then 1 else 0).trans (affine_height_tensor_le_sum d fun s => ![1, b s]))
  cases o <;> simp [apply_ite (Matrix.vecCons (1 : Qbar) _)]
theorem affine_height_smul_le {ι : Type} [Fintype ι] (t : Qbar) (x : ι → Qbar) : algebraicTupleLogHeight (t • x) ≤ algebraicTupleLogHeight x := by
  rcases eq_or_ne t 0 with rfl | h
  exacts [(congrArg algebraicTupleLogHeight (zero_smul _ _)).trans_le ((affineHeight_const 0).trans_le (normalized_log_height_nonneg3 x)), (affineHeight_smul3 x h).le]

variable {κ δ k j G m : ℕ} {U : ℝ} {D : depth4 M κ δ} (R : ArithmeticDescentData D k j G U)
theorem exists_normalized_point_of_coord_ne_zero {x : ProjCoords M} (h : x ∈ D.P G) {l} (z : x l ≠ 0) : ∃ y : Fin (M + 1) → BaseField, y l = 1 ∧ (fun l => (y l : Qbar)) ∈ D.P G ∧
    x = x l • fun l => (y l : Qbar) := by
  choose q hq using h.2.2.1
  have e : (fun i => ((q i / q l : BaseField) : Qbar)) = (x l)⁻¹ • x := funext fun i => by
    rw [Pi.smul_apply, hq i, hq l, smul_eq_mul, ← div_eq_inv_mul]; rfl
  refine ⟨fun i => q i / q l, div_self fun c => z (by rw [hq, c]; rfl), ⟨e ▸ smul_ne_zero (inv_ne_zero z) h.1,
    e ▸ Homogeneous3.ideal_le_smul_of_homogeneous D.hom h.2.1 _, fun i => ⟨_, rfl⟩, ?_⟩, by rw [e, smul_inv_smul₀ z]⟩
  rw [e]
  exact D.heightGrowth_smul (inv_ne_zero z) h.2.2.2
theorem iterate_map_smul_comp [CommRing A] [CommRing B] (φ : A →+* B) (b : Fin R.s → A) (ν : ℕ) (x : Fin (M + 1) → A) :
    φ ∘ (fun x l => hFixedPair (b ∘ R.f l) x)^[ν] x = (fun x l => hFixedPair ((φ ∘ b) ∘ R.f l) x)^[ν] (φ ∘ x) :=
  ν.rec rfl fun ν i => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← i]
    exact funext fun _ => map_homogeneous_eval3 φ _ _
theorem map_fibre_interp_int [CommRing A] [CommRing B] (φ : A →+* B) (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o) :
    φ (intStep R w ν v o) = intStep R w ν (φ ∘ v) o := by
  simp only [intStep, map_mul, map_pow, map_prod]
  exact congrArg₂ _ (congrArg (· ^ _) (o.1.rec (map_one φ) fun _ => rfl)) (prod_congr rfl fun i _ =>
    congrArg (· ^ w) (congrFun (iterate_map_smul_comp R φ (v ∘ .inl) ν _) _))
theorem aeval_fibre_interp_int [CommRing A] [Algebra ℤ A] (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o) : aeval (R := ℤ) v (intStep R w ν X o) = intStep R w ν v o :=
  (map_fibre_interp_int R (aeval v : MvPolynomial _ ℤ →ₐ[ℤ] A).toRingHom w ν X o).trans (congrArg (intStep R w ν · o) (funext (aeval_X v)))
attribute [local irreducible] TowerBounded hFixedPair in
theorem bounded_fibre_interp_int {n w ν : ℕ} (h : M + δ ≤ n) (h' : R.s ≤ n) (q : m ≤ n) (q' : ν ≤ n) (hw : w ≤ T 3 n) (o) :
    TowerBounded (4 * ν + 7) n (intStep R (m := m) w ν X o) := by
  obtain ⟨v, e, p⟩ : ∃ v : Fin R.s ⊕ Fin m × Fin (M + 1) → MvPolynomial _ ℤ, X = v ∧ ∀ a l, TowerBounded a n (v l) := ⟨X, rfl, fun _ => bounded_variable4⟩
  have hIterTail : ∀ ν i l, TowerBounded (4 * ν + 3) n ((fun x l => hFixedPair (v ∘ .inl ∘ R.f l) x)^[ν] (fun l => v (.inr (i, l))) l) := fun ν i => by
    induction ν with
    | zero => exact fun _ => p _ _
    | succ ν ih =>
      intro l
      rw [Function.iterate_succ_apply']
      exact (bounded_homogeneous_eval (c := v ∘ .inl ∘ R.f l) (by omega) (by omega) (fun _ => p _ _) ih).up
  have hBaseTail : TowerBounded 3 n (o.1.elim 1 (v ∘ .inl)) := by
    cases o.1
    exacts [bounded_one11, p _ _]
  have hDeltaBound : (R.s + 1) * δ ^ ν ≤ T 3 n := mul_le_tower_succ (j := 2) special_sets_and_minimal_closure (pow_le_tower_add_two2 (j := 0) special_sets_and_minimal_closure special_sets_and_minimal_closure)
  have hProdBound := bounded_prod21 (τ := Fin m) card_fin_le_tower fun i => (hIterTail ν i (o.2 i)).pow (le_T_of_le_T hw)
  rw [e, intStep]
  exact (((hBaseTail.pow hDeltaBound).up (i := 4 * ν + 3 + 1 + 1)).mul hProdBound).up
theorem valuation_fibre_interp_int [Field A] (O : ValuationSubring A) (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) : maxValuation2 O (intStep R w ν v) =
    max 1 (maxValuation2 O (v ∘ .inl)) ^ ((R.s + 1) * δ ^ ν) * ∏ i, maxValuation2 O ((fun x l => hFixedPair (v ∘ .inl ∘ R.f l) x)^[ν] fun l => v (.inr (i, l))) ^ w := by
  rw [← TensorHeightEstimates.max_valuation_option_one]
  obtain ⟨o, p⟩ := exists_valuation_eq_coordinate O fun o : Option (Fin R.s) => o.elim 1 (v ∘ .inl)
  choose J q using fun i => exists_valuation_eq_coordinate O ((fun x l => hFixedPair (v ∘ .inl ∘ R.f l) x)^[ν] fun l => v (.inr (i, l)))
  refine le_antisymm (Finset.sup_le fun u _ => ?_) (le_trans (le_of_eq ?_) (InfiniteDepthScaling.valuation_le_sup_valuation O _ (o, J))) <;>
    simp only [intStep, map_mul, map_pow, map_prod]
  · exact mul_le_mul' (pow_le_pow_left' (InfiniteDepthScaling.valuation_le_sup_valuation O (fun o : Option (Fin R.s) => o.elim 1 (v ∘ .inl)) u.1) _)
      (prod_le_prod fun i _ => pow_le_pow_left' (InfiniteDepthScaling.valuation_le_sup_valuation O _ _) _)
  · rw [p, prod_congr rfl fun i _ => congrArg (· ^ w) (q i)]
theorem iterate_eq_smul_of_mem_scaled_points {k' G' : ℕ} (ok : D.withinBounds k' G') {x : ProjCoords M} (ν : ℕ) : ∀ n, x ∈ D.P (δ ^ ν * n) → ∃ c : Qbar, ∃ y ∈ D.P n,
    (fun x l => hFixedPair ((fun i => (R.b i : Qbar)) ∘ R.f l) x)^[ν] x = c • y := by
  obtain ⟨a, -, sp⟩ := R.sp
  refine ν.rec (fun n h => ⟨1, x, D.lower_left_trace_eq_zero (by simp) h, (one_smul _ _).symm⟩) fun ν ih n h => ?_
  obtain ⟨c, y, p, e⟩ := ih (δ * n) (by rwa [← mul_assoc, ← pow_succ])
  obtain ⟨t, q⟩ := ok.next p
  refine ⟨a * c ^ δ * t⁻¹, _, q, ?_⟩
  rw [Function.iterate_succ_apply', e, smul_smul, inv_mul_cancel_right₀ fun z => q.1 (by rw [z, zero_smul]), mul_smul,
    ← Homogeneous3.eval_smul2 D.mapFilt]
  refine funext fun l => ?_
  have := RingHom.mem_ker.1 (Homogeneous3.ideal_le_smul_of_homogeneous D.hom p.2.1 c (sp l).1)
  rw [map_sub, map_mul, aeval_C, sub_eq_zero, aeval_homogeneous_form] at this
  exact this
theorem right_base_of_compatible_forms {k' G' : ℕ} (ok : D.withinBounds k' G') {z : Fin (M + 1) → BaseField} (h : (fun l => (z l : Qbar)) ∈ D.P m) (O : ValuationSubring BaseField)
    (hb : ∀ l, R.b l ∈ O) (ν : ℕ) : maxValuation2 O ((fun x l => hFixedPair (R.b ∘ R.f l) x)^[ν] z) = maxValuation2 O z ^ δ ^ ν := by
  refine ν.rec (pow_one _).symm fun ν ih => ?_
  obtain ⟨c, y, p, e⟩ := iterate_eq_smul_of_mem_scaled_points R ok ν 0 (D.lower_left_trace_eq_zero m.zero_le h)
  replace e := (iterate_map_smul_comp R (algebraMap BaseField Qbar) R.b ν z).trans e
  rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
  generalize (fun x l => hFixedPair (R.b ∘ R.f l) x)^[ν] z = u at e
  refine le_antisymm (Finset.sup_le fun l _ => valuation_homogeneous_eval_le O (fun _ => hb _) u) ?_
  obtain ⟨i, q⟩ := exists_valuation_eq_coordinate O u
  have := RingHom.mem_ker.1 ((e ▸ Homogeneous3.ideal_le_smul_of_homogeneous D.hom p.2.1 c) (R.sp.choose_spec.2 i).2)
  simp only [map_sub, map_sum, map_mul, map_pow, aeval_X, aeval_homogeneous_form, sub_eq_zero] at this
  replace : u i ^ (R.t + δ) = ∑ l, hFixedPair (R.b ∘ R.c i l) u * hFixedPair (R.b ∘ R.f l) u := (algebraMap BaseField Qbar).injective (by
    simp only [map_sum, map_mul, map_pow, map_homogeneous_eval3]; exact this)
  rcases eq_or_ne (maxValuation2 O u) 0 with c | c
  · rw [c, zero_pow (by have := D.two; omega)]; exact zero_le
  refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 c) R.t)
  refine ((pow_add _ _ _).symm.trans ((congrArg (· ^ _) q).trans ((map_pow _ _ _).symm.trans (congrArg _ this)))).trans_le
    (O.valuation.map_sum_le fun l _ => (map_mul _ _ _).trans_le (mul_le_mul' (valuation_homogeneous_eval_le O (fun _ => hb _) u) ?_))
  exact InfiniteDepthScaling.valuation_le_sup_valuation O (fun l => hFixedPair (R.b ∘ R.f l) u) l

end
end DynamicalHeightDescent.P
