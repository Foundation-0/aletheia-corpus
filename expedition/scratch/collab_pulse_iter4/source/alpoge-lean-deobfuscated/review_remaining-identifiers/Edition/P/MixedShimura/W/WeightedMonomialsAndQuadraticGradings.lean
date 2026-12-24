/- Reading edition
Develops multiplicative monomials in complex coordinates, a rational weight on exponent
vectors from symmetric quadratic data, and shows translating the period matrix multiplies
each monomial by an exponential of a linear grading.
-/

import P.MixedShimura.A.AnalyticContinuityAndVanishingTransfer

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.C
open Matrix Complex Siegel2 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
open Finsupp (degree mapDomain)

section
variable {κ : Type} (x : κ → ℂ)
def normExponent (β : κ →₀ ℕ) : ℂ := β.prod fun k e => x k ^ e
@[simp] theorem monomial_zero3 : normExponent x 0 = 1 := rfl
@[simp] theorem monomial_add3 (β β' : κ →₀ ℕ) : normExponent x (β + β') = normExponent x β * normExponent x β' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
@[simp] theorem monomial_single (k : κ) (e : ℕ) : normExponent x (Finsupp.single k e) = x k ^ e := Finsupp.prod_single_index (pow_zero _)
theorem weighted_monomial_nsmul (n : ℕ) (β : κ →₀ ℕ) : normExponent x (n • β) = normExponent x β ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, monomial_add3, ih, pow_succ]
theorem monomial_finset_sum {ι : Type} (s : Finset ι) (f : ι → κ →₀ ℕ) : normExponent x (∑ i ∈ s, f i) = ∏ i ∈ s, normExponent x (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, monomial_add3, ih]
theorem monomial_mul_pointwise (y : κ → ℂ) (β : κ →₀ ℕ) : normExponent (fun k => x k * y k) β = normExponent x β * normExponent y β := by
  simp only [normExponent, mul_pow, Finsupp.prod_mul]
theorem monomial_smul_eq_pow_degree (s : ℂ) (β : κ →₀ ℕ) : normExponent (s • x) β = s ^ degree β * normExponent x β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => rw [monomial_add3, monomial_add3, h, h', map_add, pow_add]; ring
  | single k e => simp [mul_pow]
theorem monomial_mapDomain {κ' : Type} (f : κ' → κ) (β : κ' →₀ ℕ) : normExponent x (mapDomain f β) = normExponent (fun k => x (f k)) β :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem eval_monomial_eq_mul (β : κ →₀ ℕ) (a : ℂ) : eval x (monomial β a) = a * normExponent x β := eval_monomial
variable {x}
theorem monomial_ne_zero_iff {β : κ →₀ ℕ} : normExponent x β ≠ 0 ↔ ∀ k ∈ β.support, x k ≠ 0 :=
  Finset.prod_ne_zero_iff.trans (forall₂_congr fun _ h => pow_ne_zero_iff (Finsupp.mem_support_iff.1 h))
theorem proportional_homogeneous_monomials {ι : Type} {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) {y : κ → ℂ} (p : NonzeroScalarProportional x y) :
    NonzeroScalarProportional (monomialMap α x) (monomialMap α y) := by
  obtain ⟨s, s0, rfl⟩ := p
  exact ⟨s ^ N, pow_ne_zero _ s0, funext fun i => h i ▸ monomial_smul_eq_pow_degree x s (α i)⟩
end

theorem hIdentityBlock {O : Type} [Fintype O] (G : Set (O → ℚ)) (y : O → ℂ) (hyPos : ∀ o, y o ≠ 0)
    (h : ∀ p q : O → ℕ, (∀ v ∈ G, ∑ o, (p o : ℚ) * v o = ∑ o, (q o : ℚ) * v o) → ∏ o, y o ^ p o = ∏ o, y o ^ q o) :
    ∃ w ∈ Submodule.span ℂ ((fun (v : O → ℚ) o => (v o : ℂ)) '' G), ∀ o, y o = ex (w o) := by
  choose w hw using fun o => (⟨_, ex_log_div (hyPos o)⟩ : ∃ w, ex w = y o)
  have e : ∀ (R : Type) [CommRing R] (a : O → ℤ) (v : O → R), ∑ o, (a o : R) * v o =
      ∑ o, ((a o).toNat : R) * v o - ∑ o, ((-a o).toNat : R) * v o := fun R _ a v => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by
      rw [← sub_mul, ← Int.cast_natCast, ← Int.cast_natCast (-a o).toNat, ← Int.cast_sub, Int.toNat_sub_toNat_neg]
  obtain ⟨n, hn⟩ := exists_int_sub_mem_complex_span G w fun a ha => by
    rw [e]
    refine exists_int_sub_eq_of_ex_eq ?_
    simp only [ex_sum2, ex_nat_mul2, hw]
    exact h _ _ fun v hVCondition => sub_eq_zero.1 ((e ℚ a v).symm.trans (ha v hVCondition))
  exact ⟨_, hn, fun o => by rw [sub_eq_add_neg, ex_add, ← Int.cast_neg, ex_intCast, mul_one, hw]⟩

def rowSchedule : (PreservesUpper g r M →₀ ℕ) →+ (UpperIndex r → ℕ) := Finsupp.liftAddHom fun k => AddMonoidHom.single (fun _ => ℕ) k.1
@[simp] theorem aggregate_exponents_single (k : PreservesUpper g r M) (e : ℕ) : rowSchedule (Finsupp.single k e) = Pi.single k.1 e :=
  Finsupp.liftAddHom_apply_single _ _ _
def toGeometricPoint3 (c : UpperIndex r → LayeredIndex g M) : (UpperIndex r → ℕ) →+ (PreservesUpper g r M →₀ ℕ) :=
  ⟨⟨fun d => ∑ o, Finsupp.single (o, c o) (d o), by simp⟩, fun a b => by
    simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]⟩
theorem lift_apply_eq_sum (c : UpperIndex r → LayeredIndex g M) (d : UpperIndex r → ℕ) : toGeometricPoint3 c d = ∑ o, Finsupp.single (o, c o) (d o) := rfl
@[simp] theorem lift_pi_single (c : UpperIndex r → LayeredIndex g M) (o : UpperIndex r) (e : ℕ) : toGeometricPoint3 c (Pi.single o e) = Finsupp.single (o, c o) e := by
  rw [lift_apply_eq_sum, Finset.sum_eq_single o (fun b _ h => by simp [h]) (by simp), Pi.single_eq_same]
@[simp] theorem rowSchedule_lift (c : UpperIndex r → LayeredIndex g M) (d : UpperIndex r → ℕ) : rowSchedule (toGeometricPoint3 c d) = d := by
  simp only [lift_apply_eq_sum, map_sum, aggregate_exponents_single, Finset.univ_sum_single]
theorem monomial_lift_eq_prod (x : PreservesUpper g r M → ℂ) (c : UpperIndex r → LayeredIndex g M) (d : UpperIndex r → ℕ) : normExponent x (toGeometricPoint3 c d) = ∏ o, x (o, c o) ^ d o := by
  simp only [lift_apply_eq_sum, monomial_finset_sum, monomial_single]
def wt {R : Type} [CommRing R] (v : UpperIndex r → R) : (PreservesUpper g r M →₀ ℕ) →+ R :=
  ⟨⟨fun β => ∑ o, (rowSchedule β o : R) * v o, by simp⟩, fun a b => by
    simp only [map_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]⟩
theorem wt_apply {R : Type} [CommRing R] (v : UpperIndex r → R) (β : PreservesUpper g r M →₀ ℕ) : wt v β = ∑ o, (rowSchedule β o : R) * v o := rfl
@[simp] theorem wt_single {R : Type} [CommRing R] (v : UpperIndex r → R) (k : PreservesUpper g r M) (e : ℕ) :
    wt v (Finsupp.single k e) = e * v k.1 := by
  rw [wt_apply, aggregate_exponents_single, Finset.sum_eq_single k.1 (fun b _ h => by simp [h]) (by simp), Pi.single_eq_same]
theorem sum_mul_eq_weight (v : UpperIndex r → ℚ) (β : PreservesUpper g r M →₀ ℕ) : (β.sum fun k e => (e : ℚ) * v k.1) = wt v β := by
  conv_rhs => rw [← β.sum_single, map_finsuppSum]
  simp only [wt_single]
theorem weight_one_eq_degree (β : PreservesUpper g r M →₀ ℕ) : wt (1 : UpperIndex r → ℚ) β = degree β := by
  rw [← sum_mul_eq_weight]; simp [Finsupp.sum, Finsupp.degree_apply]
theorem monomial_exp_eq_exp_wt (w : UpperIndex r → ℂ) (β : PreservesUpper g r M →₀ ℕ) : normExponent (fun k => ex (w k.1)) β = ex (wt w β) := by
  induction β using Finsupp.induction_linear with
  | zero => simp [ex_zero]
  | add a b h h' => rw [monomial_add3, h, h', map_add, ex_add]
  | single k e => simp [ex_nat_mul2]
def countable_algebraicClosure_rat (S : ReducedFourVertexData r ℚ) (o : UpperIndex r) : ℚ := pairIndicator o ⬝ᵥ S *ᵥ pairIndicator o
def augmentedCoordinates (𝔲 : Sub r) : Set (UpperIndex r → ℚ) := insert 1 (countable_algebraicClosure_rat '' 𝔲)
theorem isWeightCompatible_iff_wt {𝔲 : Sub r} {β β' : PreservesUpper g r M →₀ ℕ} : IsWeightCompatible 𝔲 β β' ↔ ∀ v ∈ augmentedCoordinates 𝔲, wt v β = wt v β' := by
  rw [augmentedCoordinates, Set.forall_mem_insert, Set.forall_mem_image, weight_one_eq_degree, weight_one_eq_degree, Nat.cast_inj]
  exact and_congr_right' (forall₂_congr fun S _ => by rw [← sum_mul_eq_weight, ← sum_mul_eq_weight]; rfl)
theorem isWeightCompatible_of_rowSchedule_eq {𝔲 : Sub r} {β β' : PreservesUpper g r M →₀ ℕ} (h : rowSchedule β = rowSchedule β') : IsWeightCompatible 𝔲 β β' :=
  isWeightCompatible_iff_wt.2 fun v _ => by rw [wt_apply, wt_apply, h]
theorem quadratic_coordinate_add (S S' : CoordinateFamily r) (o : UpperIndex r) : selectCoordinateBlock (S + S') o = selectCoordinateBlock S o + selectCoordinateBlock S' o := by
  rw [selectCoordinateBlock, selectCoordinateBlock, selectCoordinateBlock, add_mulVec, dotProduct_add, add_div]
theorem quadratic_coordinate_smul (a : ℂ) (S : CoordinateFamily r) (o : UpperIndex r) : selectCoordinateBlock (a • S) o = a * selectCoordinateBlock S o := by
  rw [selectCoordinateBlock, selectCoordinateBlock, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc]
theorem selectBlock_ratCast (S : ReducedFourVertexData r ℚ) (o : UpperIndex r) : selectCoordinateBlock (S.map Rat.cast) o = countable_algebraicClosure_rat S o / 2 := by
  simp [selectCoordinateBlock, countable_algebraicClosure_rat, dotProduct, mulVec]
theorem selectBlock_none (S : CoordinateFamily r) : selectCoordinateBlock S none = 0 := by simp [selectCoordinateBlock, pairIndicator, dotProduct]
theorem selectBlock_diag (S : CoordinateFamily r) (i : Fin r) (h) : selectCoordinateBlock S (some ⟨(i, i), h⟩) = S i i / 2 := by
  simp [selectCoordinateBlock, pairIndicator, dotProduct, mulVec, apply_ite (Rat.cast : ℚ → ℂ)]
theorem selectBlock_offdiag (S : CoordinateFamily r) {i j : Fin r} (n : i ≠ j) (h) :
    selectCoordinateBlock S (some ⟨(i, j), h⟩) = (S i i + S i j + S j i + S j j) / 2 := by
  rw [selectCoordinateBlock, show (fun k => (pairIndicator (some ⟨(i, j), h⟩) k : ℂ)) = Pi.single i 1 + Pi.single j 1 from funext fun k => by
    by_cases a : k = i
    · simp [pairIndicator, a, n]
    · by_cases b : k = j <;> simp [pairIndicator, a, b, n.symm]]
  simp [mulVec_add]
  ring
theorem exists_symm_selectBlock_rep (w : UpperIndex r → ℂ) : ∃ S : CoordinateFamily r, S.IsSymm ∧ ∀ o, w o = w none + selectCoordinateBlock S o := by
  let u : Fin r → Fin r → ℂ := fun i j => w (some ⟨(min i j, max i j), min_le_max⟩) - w none
  have hUSymm : ∀ i j, u j i = u i j := fun i j => by simp only [u, min_comm j, max_comm j]
  refine ⟨Matrix.of fun i j => if i = j then 2 * u i i else u i j - u i i - u j j, ?_, ?_⟩
  · ext i j
    by_cases h : i = j
    · simp [h]
    · simp only [transpose_apply, of_apply, h, Ne.symm h, if_false, hUSymm i j]; ring
  · rintro (_ | ⟨⟨i, j⟩, h⟩)
    · rw [selectBlock_none, add_zero]
    have : u i j = w (some ⟨(i, j), h⟩) - w none := by
      have h' : i ≤ j := h
      simp only [u, min_eq_left h', max_eq_right h']
    by_cases n : i = j
    · subst n; rw [selectBlock_diag, of_apply, if_pos rfl, this]; ring
    · rw [selectBlock_offdiag _ n]
      simp only [of_apply, n, Ne.symm n, if_false, if_true, hUSymm i j, this]; ring
theorem eq_zero_of_symmetric_weights_eq_zero {S : ReducedFourVertexData r ℚ} (h : S.IsSymm) (e : countable_algebraicClosure_rat S = 0) : S = 0 := by
  have z : ∀ o, selectCoordinateBlock (S.map Rat.cast) o = 0 := fun o => by simp [selectBlock_ratCast, e]
  have d : ∀ i, S i i = 0 := fun i => by simpa [selectBlock_diag] using z (some ⟨(i, i), le_rfl⟩)
  have o : ∀ i j, i < j → S i j = 0 := fun i j a => by
    simpa [selectBlock_offdiag _ a.ne, d, h.apply i j] using z (some ⟨(i, j), a.le⟩)
  ext i j
  rcases lt_trichotomy i j with a | rfl | a
  exacts [o i j a, d i, (h.apply j i).trans (o j i a)]
def complexWeightForm (β : PreservesUpper g r M →₀ ℕ) : CoordinateFamily r →ₗ[ℂ] ℂ where
  toFun S := wt (selectCoordinateBlock S) β
  map_add' S S' := by simp only [wt_apply, quadratic_coordinate_add, mul_add, Finset.sum_add_distrib]
  map_smul' a S := by simp only [wt_apply, quadratic_coordinate_smul, Finset.mul_sum, mul_left_comm, smul_eq_mul, RingHom.id_apply]
theorem gradingOf_ratCast (β : PreservesUpper g r M →₀ ℕ) (S : ReducedFourVertexData r ℚ) : complexWeightForm β (S.map Rat.cast) = (wt (countable_algebraicClosure_rat S) β / 2 : ℚ) := by
  change wt _ _ = _
  simp only [wt_apply, selectBlock_ratCast, Finset.sum_div, mul_div_assoc]
  push_cast; rfl
theorem gradingOf_eq_of_compatible {𝔲 : Sub r} {β β' : PreservesUpper g r M →₀ ℕ} (h : IsWeightCompatible 𝔲 β β') {S : CoordinateFamily r} (m : S ∈ baseChangeSubmodule ℂ 𝔲) : complexWeightForm β S = complexWeightForm β' S :=
  LinearMap.eqOn_span (by rintro _ ⟨A, a, rfl⟩; rw [gradingOf_ratCast, gradingOf_ratCast, isWeightCompatible_iff_wt.1 h _ (.inr ⟨A, a, rfl⟩)]) m
theorem exists_rep_of_mem_span {𝔲 : Sub r} {w : UpperIndex r → ℂ} (h : w ∈ Submodule.span ℂ ((fun (v : UpperIndex r → ℚ) o => (v o : ℂ)) '' augmentedCoordinates 𝔲)) :
    ∃ a, ∃ S ∈ baseChangeSubmodule ℂ 𝔲, ∀ o, w o = a + selectCoordinateBlock S o := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, rfl | ⟨A, a, rfl⟩, rfl⟩ := hx
    · exact ⟨1, 0, zero_mem _, fun o => by simp [selectCoordinateBlock]⟩
    · exact ⟨0, (2 : ℂ) • A.map Rat.cast, Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, a, rfl⟩), fun o => by
        rw [quadratic_coordinate_smul, selectBlock_ratCast]; ring⟩
  | zero => exact ⟨0, 0, zero_mem _, fun o => by simp [selectCoordinateBlock]⟩
  | add x y _ _ a b =>
    obtain ⟨a, S, m, e⟩ := a
    obtain ⟨a', S', m', e'⟩ := b
    exact ⟨a + a', _, add_mem m m', fun o => by rw [Pi.add_apply, e, e', quadratic_coordinate_add]; ring⟩
  | smul t x _ a =>
    obtain ⟨a, S, m, e⟩ := a
    exact ⟨t * a, _, Submodule.smul_mem _ t m, fun o => by rw [Pi.smul_apply, e, quadratic_coordinate_smul, smul_eq_mul]; ring⟩
theorem monomial_translate_eq_exp_mul (l : auxiliaryForms) (b1 : hBOne) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) {S : CoordinateFamily r} (hS : S.IsSymm)
    (β : PreservesUpper g r M →₀ ℕ) : normExponent (co M (T + idempotent_combination_mul g S)) β = ex (complexWeightForm β S) * normExponent (co M T) β := by
  rw [funext ((corner_shift_mem_and_coord l b1 h hS).2 M), monomial_mul_pointwise, monomial_exp_eq_exp_wt (selectCoordinateBlock S)]; rfl
theorem generated_lie_orbit_eq_grid_translates (l : auxiliaryForms) {𝔲 : Sub r} (h : ∀ S ∈ 𝔲, S.IsSymm) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    lieLocus (modular_uniform_below_budget g 𝔲) T = {T' | ∃ S ∈ baseChangeSubmodule ℂ 𝔲, T' = T + idempotent_combination_mul g S} := (((l.hMatrixInput g r).2.2 T hT).2.2.2.2.2 𝔲 h).2.2.2
theorem pairSet {𝔲 : Sub r} {x : PreservesUpper g r M → ℂ} {n : ℕ} {α : Fin n → PreservesUpper g r M →₀ ℕ}
    (h : ∀ s : Finset (PreservesUpper g r M →₀ ℕ), (∀ β ∈ s, ∀ β' ∈ s, IsWeightCompatible 𝔲 β β') → ∃ (γ : PreservesUpper g r M →₀ ℕ) (e : ℕ),
      (∀ k ∈ γ.support, x k ≠ 0) ∧ ∀ β ∈ s, ∃ j : Fin e → Fin n, β + γ = ∑ i, α (j i)) {β β' : PreservesUpper g r M →₀ ℕ}
    (k : IsWeightCompatible 𝔲 β β') : ∃ (γ : PreservesUpper g r M →₀ ℕ) (e : ℕ) (j j' : Fin e → Fin n), normExponent x γ ≠ 0 ∧ ∀ y,
      normExponent y β * normExponent y γ = ∏ i, monomialMap α y (j i) ∧ normExponent y β' * normExponent y γ = ∏ i, monomialMap α y (j' i) := by
  classical
  obtain ⟨γ, e, a, b⟩ := h {β, β'} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [isWeightCompatible_of_rowSchedule_eq rfl, k, isWeightCompatible_iff_wt.2 fun v h => (isWeightCompatible_iff_wt.1 k v h).symm, isWeightCompatible_of_rowSchedule_eq rfl])
  obtain ⟨j, hj⟩ := b β (by simp)
  obtain ⟨j', hj'⟩ := b β' (by simp)
  exact ⟨γ, e, j, j', monomial_ne_zero_iff.2 a, fun y => ⟨by rw [← monomial_add3, hj, monomial_finset_sum]; rfl, by rw [← monomial_add3, hj', monomial_finset_sum]; rfl⟩⟩

end MixedShimura2.C
