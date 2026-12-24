/- Reading edition
Establishes eventual finite-place bounds for specialized functions, transfers vanishing
orders to valuation estimates, and constructs auxiliary functions with controlled
logarithmic height.
-/

import P.AdditionalResults.U.UltrafilterSpecializationsToNumberFields
import P.AdditionalResults.D.DerivationsAndCanonicalDegree

namespace ArithmeticBackground.FinitePlaceSpecialization
open MvPolynomial NumberField Height Filter
noncomputable section
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra Qbar Φ] (σ : UltrafilterSpecialization2 U Φ) (t : Φ)

def EventuallyAwayFromFinitePlaces (P : ∀ (K : Subfield Qbar) [NumberField K], ℕ → FinitePlace K → Prop) : Prop :=
  ∃ G' : Finset Φ, ∀ (K : Subfield Qbar) [NumberField K], (∀ g ∈ G', g ∈ σ.eventualPreimage K) →
    ∃ T₁ : Finset (FinitePlace K), ∀ᶠ n in U, ∀ w ∉ T₁, w (σ.valInSubfield K n t) ≤ 1 → P K n w

variable {σ t} {P Q : ∀ (K : Subfield Qbar) [NumberField K], ℕ → FinitePlace K → Prop}

theorem EventuallyAwayFromFinitePlaces.mono (h : EventuallyAwayFromFinitePlaces σ t P) (hPQ : ∀ (K : Subfield Qbar) [NumberField K] n w, P K n w → Q K n w) : EventuallyAwayFromFinitePlaces σ t Q :=
  h.imp fun _ h K _ hK => (h K hK).imp fun _ h => h.mono fun n h w hw hi => hPQ K n w (h w hw hi)

theorem eventually_at_places_forall_finite {ι : Type} [Finite ι] {P : ι → ∀ (K : Subfield Qbar) [NumberField K], ℕ → FinitePlace K → Prop}
    (h : ∀ i, EventuallyAwayFromFinitePlaces σ t (P i)) : EventuallyAwayFromFinitePlaces σ t fun K _ n w => ∀ i, P i K n w := by
  classical
  have := Fintype.ofFinite ι
  choose G hG using h
  refine ⟨Finset.univ.biUnion G, fun K _ hK => ?_⟩
  choose T hT using fun i => hG i K fun g hg => hK g (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hg⟩)
  exact ⟨Finset.univ.biUnion T, (eventually_all.2 hT).mono fun n h w hw hi i =>
    h i w (fun h' => hw (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, h'⟩)) hi⟩

theorem EventuallyAwayFromFinitePlaces.and4 (h : EventuallyAwayFromFinitePlaces σ t P) (h' : EventuallyAwayFromFinitePlaces σ t Q) : EventuallyAwayFromFinitePlaces σ t fun K _ n w => P K n w ∧ Q K n w := by
  classical
  obtain ⟨G, hG⟩ := h
  obtain ⟨G', hG'⟩ := h'
  refine ⟨G ∪ G', fun K _ hK => ?_⟩
  obtain ⟨T, hT⟩ := hG K fun g hg => hK g (Finset.mem_union_left _ hg)
  obtain ⟨T', hT'⟩ := hG' K fun g hg => hK g (Finset.mem_union_right _ hg)
  exact ⟨T ∪ T', (hT.and hT').mono fun n h w hw hi => ⟨h.1 w (fun e => hw (Finset.mem_union_left _ e)) hi,
    h.2 w (fun e => hw (Finset.mem_union_right _ e)) hi⟩⟩

theorem aeval_eq_of_int_polynomial_relation {ι : Type} [Fintype ι] (y : ι → Φ) (A B : MvPolynomial ι ℤ) (h : aeval y A = aeval y B) :
    EventuallyAwayFromFinitePlaces σ t fun K _ n _ => aeval (fun i => σ.valInSubfield K n (y i)) A = aeval (fun i => σ.valInSubfield K n (y i)) B := by
  classical
  refine ⟨Finset.univ.image y, fun K _ hK => ⟨∅, ?_⟩⟩
  have hy := fun i => hK _ (Finset.mem_image_of_mem y (Finset.mem_univ i))
  exact ((σ.toSubfield_aeval_int y hy A).and (σ.toSubfield_aeval_int y hy B)).mono fun n hn _ _ _ =>
    hn.1.symm.trans ((congrArg (σ.valInSubfield K n) h).trans hn.2)

theorem eventually_val_in_subfield_algebra_map (σ : UltrafilterSpecialization2 U Φ) (K : Subfield Qbar) (c : Qbar) :
    ∀ᶠ n in U, σ.valInSubfield K n (algebraMap Qbar Φ c) = toSubfieldOrZero K c := (σ.const c).mono fun _ h => congrArg (toSubfieldOrZero K) h

theorem finite_place_le_one_outside_finset {K : Type} [Field K] [NumberField K] (c : K) :
    ∃ T : Finset (FinitePlace K), ∀ w ∉ T, w c ≤ 1 := by
  by_cases h : c = 0
  · exact ⟨∅, fun w _ => by rw [h, map_zero]; exact zero_le_one⟩
  · exact ⟨(finite_place_ne_one h).toFinset, fun w hw => (not_not.1 ((finite_place_ne_one h).mem_toFinset.not.1 hw)).le⟩

theorem eventually_integral_of_mem_adjoin {g : Φ} (hg : g ∈ Algebra.adjoin Qbar {t}) : EventuallyAwayFromFinitePlaces σ t fun K _ n w => w (σ.valInSubfield K n g) ≤ 1 := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact ⟨∅, fun K _ _ => ⟨∅, .of_forall fun n w _ h => Set.mem_singleton_iff.1 hx ▸ h⟩⟩
  | algebraMap c =>
    refine ⟨∅, fun K _ _ => (finite_place_le_one_outside_finset (toSubfieldOrZero K c)).imp fun T hT => (eventually_val_in_subfield_algebra_map σ K c).mono fun n h w hw _ => ?_⟩
    beta_reduce
    rw [h]
    exact hT w hw
  | add x y _ _ hx hy =>
    refine ((hx.and4 hy).and4 (aeval_eq_of_int_polynomial_relation ![x, y, x + y] (X 2) (X 0 + X 1) (by simp))).mono fun K _ n w h => ?_
    have e : σ.valInSubfield K n (x + y) = σ.valInSubfield K n x + σ.valInSubfield K n y := by simpa using h.2
    rw [e]
    exact (w.add_le _ _).trans (max_le h.1.1 h.1.2)
  | mul x y _ _ hx hy =>
    refine ((hx.and4 hy).and4 (aeval_eq_of_int_polynomial_relation ![x, y, x * y] (X 2) (X 0 * X 1) (by simp))).mono fun K _ n w h => ?_
    have e : σ.valInSubfield K n (x * y) = σ.valInSubfield K n x * σ.valInSubfield K n y := by simpa using h.2
    rw [e, map_mul]
    exact mul_le_one₀ h.1.1 (apply_nonneg _ _) h.1.2

theorem finite_place_sum_lt {K ι : Type} [Field K] [NumberField K] (w : FinitePlace K) (s : Finset ι) (f : ι → K) {c : ℝ}
    (hc : 0 < c) (h : ∀ i ∈ s, w (f i) < c) : w (∑ i ∈ s, f i) < c :=
  Finset.sum_induction f (fun x => w x < c) (fun a b ha hb => (w.add_le a b).trans_lt (max_lt ha hb))
    (by rwa [map_zero]) h

theorem finite_place_le_one_of_is_integral15 {g : Φ} (hg : IsIntegral (Algebra.adjoin Qbar {t}) g) :
    EventuallyAwayFromFinitePlaces σ t fun K _ n w => w (σ.valInSubfield K n g) ≤ 1 := by
  obtain ⟨p, hp, h0⟩ := hg
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    Finset.sum_range] at h0
  refine ((eventually_at_places_forall_finite fun i : Fin p.natDegree => eventually_integral_of_mem_adjoin (σ := σ) (p.coeff i).2).and4
    (aeval_eq_of_int_polynomial_relation (fun o : Option (Fin p.natDegree) => o.elim g fun i => (p.coeff i : Φ)) (-X none ^ p.natDegree)
      (∑ i : Fin p.natDegree, X (some i) * X none ^ (i : ℕ)) ?_)).mono fun K _ n w h => not_lt.1 fun hlt => ?_
  · simp only [map_neg, map_pow, map_sum, map_mul, aeval_X, Option.elim_none, Option.elim_some]
    exact neg_eq_of_add_eq_zero_left h0
  · have e := h.2
    simp only [map_neg, map_pow, map_sum, map_mul, aeval_X, Option.elim_none, Option.elim_some] at e
    have := finite_place_sum_lt w Finset.univ (fun i : Fin p.natDegree => σ.valInSubfield K n (p.coeff i) * σ.valInSubfield K n g ^ (i : ℕ))
      (pow_pos (zero_lt_one.trans hlt) p.natDegree) fun i _ => by
        rw [map_mul, map_pow]
        exact (mul_le_of_le_one_left (by positivity) (h.1 i)).trans_lt (pow_lt_pow_right₀ hlt i.2)
    rw [← e, map_neg_eq_map, map_pow] at this
    exact lt_irrefl _ this

variable [OneVariableFunctionField Qbar Φ] (ht : Transcendental Qbar t)
include ht

theorem exists_common_small_values_of_small {f : Φ} (hf : f ≠ 0) (Z : Finset (IndexSet Qbar Φ)) (hDataZ : ∀ v : IndexSet Qbar Φ, v.OrderGE f 1 → v ∈ Z)
    {κ : Type} [Finite κ] (γ : Z → κ → Φ) (h0 : ∀ z k, ∀ v : IndexSet Qbar Φ, v.OrderGE t 0 → v.OrderGE (γ z k) 0)
    (h1 : ∀ (z : Z) k, z.1.OrderGE (γ z k) 1) :
    EventuallyAwayFromFinitePlaces σ t fun K _ n w => w (σ.valInSubfield K n f) < 1 → ∃ z, ∀ k, w (σ.valInSubfield K n (γ z k)) < 1 := by
  classical
  obtain ⟨N, hN⟩ := Finite.exists_le fun z : Z => (z.1.ord2 f).toNat
  have key : ∀ ch : Z → κ, EventuallyAwayFromFinitePlaces σ t fun K _ n w => w (σ.valInSubfield K n f) < 1 → ∃ z, w (σ.valInSubfield K n (γ z (ch z))) < 1 := fun ch => by
    have hb : IsIntegral (Algebra.adjoin Qbar {t}) ((∏ z, γ z (ch z)) ^ N * f⁻¹) := (is_integral_iff_mem_all_valuation_rings ht _).2 fun v hWitness => by
      have h2 := v.ordGe_ord_self f⁻¹
      rw [IndexSet.order_inv2] at h2
      by_cases hvMem13 : v ∈ Z
      · have h3 := IndexSet.OrderGE.abelianProd (v := v) (s := Finset.univ) (u := fun z => γ z (ch z))
          (n := fun z : Z => if z = ⟨v, hvMem13⟩ then 1 else 0) fun z _ => by
            beta_reduce
            split_ifs with e
            · subst e
              exact h1 ⟨v, hvMem13⟩ _
            · exact h0 _ _ v hWitness
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at h3
        have h4 : (v.ord2 f).toNat ≤ N := hN ⟨v, hvMem13⟩
        exact ((h3.pow N).mul h2).mono (by omega)
      · have h3 := IndexSet.OrderGE.abelianProd (v := v) (s := Finset.univ) (u := fun z => γ z (ch z)) (n := fun _ => 0)
          fun z _ => h0 _ _ v hWitness
        have h4 := mt (v.ordGe_iff_le_ord hf).2 (mt (hDataZ v) hvMem13)
        rw [Finset.sum_const_zero] at h3
        exact ((h3.pow N).mul h2).mono (by omega)
    refine ((finite_place_le_one_of_is_integral15 hb).and4 (aeval_eq_of_int_polynomial_relation (Sum.elim (fun z => γ z (ch z)) ![f, (∏ z, γ z (ch z)) ^ N * f⁻¹])
      ((∏ z : Z, X (.inl z)) ^ N) (X (.inr 1) * X (.inr 0)) (by simp [hf]))).mono fun K _ n w h hlt => ?_
    have e := congrArg w h.2
    simp only [map_pow, map_prod, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val] at e
    by_contra hno
    refine (mul_lt_one_of_nonneg_of_lt_one_right h.1 (apply_nonneg _ _) hlt).not_ge (e ▸ one_le_pow₀ ?_)
    exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun z _ => not_lt.1 fun h => hno ⟨z, h⟩
  refine (eventually_at_places_forall_finite key).mono fun K _ n w h hlt => by_contra fun hno => ?_
  push Not at hno
  choose ch hch using hno
  obtain ⟨z, hz⟩ := h ch hlt
  exact hz.not_ge (hch z)

theorem exists_place_with_order_bounds {f : Φ} (hf : f ≠ 0) (Z : Finset (IndexSet Qbar Φ)) (hDataZ : ∀ v : IndexSet Qbar Φ, v.OrderGE f 1 → v ∈ Z)
    (hZDom : ∀ v ∈ Z, v.OrderGE t 0) (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : IndexSet Qbar Φ, v.OrderGE t 0 → v.OrderGE g 0) :
    EventuallyAwayFromFinitePlaces σ t fun K _ n w => w (σ.valInSubfield K n f) < 1 →
      ∃ v ∈ Z, ∀ g ∈ G, ∀ M : ℕ, v.OrderGE g M → w (σ.valInSubfield K n g) ≤ (norm2 w)⁻¹ ^ M := by
  have hτ : ∀ z : Z, ∃ τ, IsIntegral (Algebra.adjoin Qbar {t}) τ ∧ z.1.OrderGE τ 1 ∧ ¬ z.1.OrderGE τ 2 := fun z => by
    have h1 : z.1.OrderGE z.1.uniformizer 1 := (z.1.ordGe_iff_le_ord z.1.uniformizer_ne_zero3).2 z.1.ord_uniformizer.ge
    obtain ⟨b, s, hb, hs, hs1, e⟩ := z.1.exists_integral_fraction_of_regular ht (hZDom _ z.2) (h1.mono zero_le_one)
    refine ⟨b, hb, e ▸ h1.mul ((is_integral_iff_mem_all_valuation_rings ht s).1 hs _ (hZDom _ z.2)), fun h => ?_⟩
    have h2 := h.sub2 (h1.mul hs1)
    rw [← e, ← mul_sub, sub_sub_cancel, mul_one, z.1.ordGe_iff_le_ord z.1.uniformizer_ne_zero3, z.1.ord_uniformizer] at h2
    omega
  choose τ hTauNonneg hτ1 hτ2 using hτ
  have hfr : ∀ (z : Z) (g : G), ∃ b s, IsIntegral (Algebra.adjoin Qbar {t}) b ∧ IsIntegral (Algebra.adjoin Qbar {t}) s ∧
      z.1.OrderGE (s - 1) 1 ∧ g * s = b * τ z ^ (z.1.ord2 g).toNat := fun z g => by
    have h0 : τ z ≠ 0 := fun e => hτ2 z (e ▸ z.1.order_ge_zero_left _)
    have h1 : z.1.OrderGE (τ z)⁻¹ (-1) := (z.1.ordGe_iff_le_ord (inv_ne_zero h0)).2 (by
      have := mt (z.1.ordGe_iff_le_ord h0).2 (hτ2 z)
      rw [IndexSet.order_inv2]
      omega)
    have h2 : z.1.OrderGE g (z.1.ord2 g).toNat := z.1.ordGe_iff.2 ((z.1.ordGe_iff.1 (hG g g.2 _ (hZDom _ z.2))).imp_right fun h => by
      omega)
    obtain ⟨b, s, hb, hs, hs1, e⟩ := z.1.exists_integral_fraction_of_regular ht (hZDom _ z.2) ((h2.mul (h1.pow (z.1.ord2 g).toNat)).mono (by omega))
    refine ⟨b, s, hb, hs, hs1, ?_⟩
    rw [← e, mul_right_comm, mul_assoc g.1, ← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one]
  choose b s hb hs hs1 e using hfr
  refine (((exists_common_small_values_of_small (σ := σ) ht hf Z hDataZ (fun z (o : Option G) => o.elim (τ z) fun g => s z g - 1) ?_ ?_).and4
    (aeval_eq_of_int_polynomial_relation ![(0 : Φ)] (X 0) 0 (by simp))).and4 ((eventually_at_places_forall_finite fun z => eventually_at_places_forall_finite fun g => finite_place_le_one_of_is_integral15 (hb z g)).and4
    (eventually_at_places_forall_finite fun z => eventually_at_places_forall_finite fun g : G => aeval_eq_of_int_polynomial_relation ![g.1, s z g - 1, b z g, τ z] (X 0 * (X 1 + 1))
      (X 2 * X 3 ^ (z.1.ord2 g).toNat) (by simpa using e z g)))).mono fun K _ n w h hlt => ?_
  · rintro z (_ | g) v hWitness
    exacts [(is_integral_iff_mem_all_valuation_rings ht _).1 (hTauNonneg z) v hWitness, ((is_integral_iff_mem_all_valuation_rings ht _).1 (hs z g) v hWitness).sub2 v.ordGe_zero_one]
  · rintro z (_ | g)
    exacts [hτ1 z, hs1 z g]
  obtain ⟨z, hz⟩ := h.1.1 hlt
  have hN := one_lt_prime_norm w
  refine ⟨z, z.2, fun g hg M hM => ?_⟩
  rcases z.1.ordGe_iff.1 hM with rfl | hM
  · have : σ.valInSubfield K n 0 = 0 := by simpa using h.1.2
    rw [this, map_zero]
    positivity
  have e1 := congrArg w (h.2.2 z ⟨g, hg⟩)
  simp only [map_pow, map_mul, map_add, map_one, aeval_X, Matrix.cons_val] at e1
  have e2 : 1 ≤ w (σ.valInSubfield K n (s z ⟨g, hg⟩ - 1) + 1) := by
    have := w.add_le (σ.valInSubfield K n (s z ⟨g, hg⟩ - 1) + 1) (-σ.valInSubfield K n (s z ⟨g, hg⟩ - 1))
    rw [add_neg_cancel_comm, map_one, map_neg_eq_map] at this
    exact (le_max_iff.1 this).resolve_right (hz (some ⟨g, hg⟩)).not_ge
  calc w (σ.valInSubfield K n g) ≤ _ := le_mul_of_one_le_right (apply_nonneg _ _) e2
    _ = _ := e1
    _ ≤ w (σ.valInSubfield K n (τ z)) ^ (z.1.ord2 g).toNat := mul_le_of_le_one_left (by positivity) (h.2.1 z ⟨g, hg⟩)
    _ ≤ (norm2 w)⁻¹ ^ (z.1.ord2 g).toNat := pow_le_pow_left₀ (apply_nonneg _ _) (le_inv_norm_of_lt_one w (hz none)) _
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hN.le) (by omega)

omit [OneVariableFunctionField Qbar Φ] ht in
theorem log_height_polynomial_linear_bound {K κ : Type} [Field K] [NumberField K] [Fintype κ] (a : ℕ) (c : Fin (a + 1) × κ → K) :
    ∃ C : ℝ, ∀ (x : K) (ω : κ → K),
      logHeight₁ (∑ p, c p * (x ^ (p.1 : ℕ) * ω p.2)) ≤ a * logHeight₁ x + ∑ j, logHeight₁ (ω j) + C := by
  obtain ⟨C₁, h1⟩ := logHeight_eval_le' (K := K) (N := a)
    (p := fun i : Fin (a + 1) => (X 0 ^ (i : ℕ) * X 1 ^ (a - i) : MvPolynomial (Fin 2) K)) fun i => by
      have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow (R := K) (1 : Fin 2) (a - i))
      rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)] at this
  obtain ⟨C₂, h2⟩ := logHeight_eval_le' (K := K) (N := 1)
    (p := ![∑ p, C (c p) * X (p.1, some p.2), (X (0, none) : MvPolynomial (Fin (a + 1) × Option κ) K)])
    (Fin.forall_fin_two.2 ⟨IsHomogeneous.sum _ _ _ fun p _ => isHomogeneous_C_mul_X _ _, isHomogeneous_X _ _⟩)
  refine ⟨C₁ + C₂, fun x ω => ?_⟩
  have e1 := h1 ![x, 1]
  have e2 := h2 fun p => x ^ (p.1 : ℕ) * p.2.elim 1 ω
  have hCoeff19 := log_height_le_sum_ratio_heights (fun o : Option κ => o.elim 1 ω) (j := none) one_ne_zero
  have hNotEq2 : (fun j => eval (fun p : Fin (a + 1) × Option κ => x ^ (p.1 : ℕ) * p.2.elim 1 ω)
      (![∑ p, C (c p) * X (p.1, some p.2), X (0, none)] j)) = ![∑ p, c p * (x ^ (p.1 : ℕ) * ω p.2), 1] := by
    funext j
    fin_cases j <;> simp
  rw [hNotEq2, ← logHeight₁_eq_logHeight, logHeight_fun_mul_eq (x := fun i : Fin (a + 1) => x ^ (i : ℕ))
    (fun h => by simpa using congrFun h 0) (y := fun o : Option κ => o.elim 1 ω) fun h => by simpa using congrFun h none]
    at e2
  simp only [map_mul, map_pow, eval_X, Matrix.cons_val, one_pow, mul_one, ← logHeight₁_eq_logHeight] at e1
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, div_one, logHeight₁_one, zero_add] at hCoeff19
  push_cast at e2
  linarith

theorem exists_regular_vanishing_with_height_bound : ∃ c : ℝ, ∀ (S : Finset (IndexSet Qbar Φ)) (M : ℕ), (∀ v ∈ S, v.OrderGE t 0) → ∃ (A : Φ) (G' : Finset Φ),
    (∀ v : IndexSet Qbar Φ, v.OrderGE t 0 → v.OrderGE A 0) ∧ (∀ v ∈ S, v.OrderGE A M) ∧
    ∀ (K : Subfield Qbar) [NumberField K], (∀ g ∈ G', g ∈ σ.eventualPreimage K) → ∃ C : ℝ, ∀ᶠ n in U, σ.valInSubfield K n A ≠ 0 ∧
      logHeight₁ (σ.valInSubfield K n A) ≤ (M * (S.card / indexWeight Qbar t) + c) * logHeight₁ (σ.valInSubfield K n t) + C := by
  classical
  obtain ⟨ω, hω, hli⟩ := exists_integral_linear_independent_powers ht
  choose c G hc using fun j => σ.eventually_log_height_le_mul_of_transcendental ht (ω j)
  refine ⟨∑ j, c j, fun S M hS => ?_⟩
  have hδ := index_weight_pos_of_transcendental ht
  have hm : ∀ v : IndexSet Qbar Φ, v.OrderGE t 0 → ∀ p : Fin (M * S.card / indexWeight Qbar t + 1) × Fin (indexWeight Qbar t),
      v.OrderGE (t ^ (p.1 : ℕ) * ω p.2) 0 := fun v hWitness p => by
    simpa using (hWitness.pow p.1).mul ((is_integral_iff_mem_all_valuation_rings ht _).1 (hω p.2) v hWitness)
  obtain ⟨e, he0, he⟩ := exists_combination_high_order _ S M (fun v hWitness => hm v (hS v hWitness)) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm _ (indexWeight Qbar t)]
    exact Nat.lt_mul_div_succ _ hδ)
  have ha : ((M * S.card / indexWeight Qbar t : ℕ) : ℝ) ≤ M * (S.card / indexWeight Qbar t) := by
    rw [← mul_div_assoc, ← Nat.cast_mul]
    exact Nat.cast_div_le
  generalize M * S.card / indexWeight Qbar t = a at hm e he0 he ha
  have hSumNe : ∑ p : Fin (a + 1) × Fin (indexWeight Qbar t), e p • (t ^ (p.1 : ℕ) * ω p.2) ≠ 0 := fun h =>
    he0 (funext (Fintype.linearIndependent_iff.1 (hli.comp (Prod.map Fin.val id)
      (Fin.val_injective.prodMap Function.injective_id)) e h))
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ p : Fin (a + 1) × Fin (indexWeight Qbar t), e p • (t ^ (p.1 : ℕ) * ω p.2) := ⟨_, rfl⟩
  let y : (Fin (a + 1) × Fin (indexWeight Qbar t)) ⊕ Option (Fin (indexWeight Qbar t)) → Φ :=
    Sum.elim (fun p => algebraMap Qbar Φ (e p)) fun o => o.elim t ω
  refine ⟨A, insert A (Finset.univ.image y ∪ Finset.univ.biUnion G),
    fun v hWitness => hA ▸ IndexSet.OrderGE.sum2 fun p _ => (hm v hWitness p).smul _, hA ▸ he, fun K _ hK => ?_⟩
  obtain ⟨C, hC⟩ := log_height_polynomial_linear_bound a fun p => toSubfieldOrZero K (e p)
  have h1 := σ.toSubfield_aeval_int y (fun i => hK _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem y (Finset.mem_univ i)))))
    (∑ p, X (.inl p) * (X (.inr none) ^ (p.1 : ℕ) * X (.inr (some p.2))))
  have h2 := eventually_all.2 fun j => hc j K fun g hg => hK g (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hg⟩)))
  have h3 : ∀ᶠ n in U, σ.val n A ∈ K := hK A (Finset.mem_insert_self _ _)
  simp only [map_sum, map_mul, map_pow, aeval_X, y, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some,
    ← Algebra.smul_def, ← hA] at h1
  refine ⟨C, ?_⟩
  filter_upwards [h1, h2, h3, σ.eventually_val_ne_zero (hA ▸ hSumNe : A ≠ 0), eventually_all.2 fun p => eventually_val_in_subfield_algebra_map σ K (e p)]
    with n e1 e2 hCoeff19 hNotEq2 hRelBound
  refine ⟨fun h => hNotEq2 ((toSubfield_coe_of_mem hCoeff19).symm.trans (congrArg Subtype.val h)), ?_⟩
  have hSumLe := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => e2 j
  have hMulLe := mul_le_mul_of_nonneg_right ha (zero_le_logHeight₁ (σ.valInSubfield K n t))
  have hHeightBound := hC (σ.valInSubfield K n t) fun j => σ.valInSubfield K n (ω j)
  rw [← Finset.sum_mul] at hSumLe
  simp only [hRelBound] at e1
  rw [e1]
  linarith

end
end ArithmeticBackground.FinitePlaceSpecialization
