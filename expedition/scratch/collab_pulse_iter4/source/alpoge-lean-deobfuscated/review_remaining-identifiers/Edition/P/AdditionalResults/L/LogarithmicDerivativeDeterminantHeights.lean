/- Reading edition
Defines quotients of integer polynomial pairs and their logarithmic partial derivatives,
proves block-triangular determinant factorization and valuation-normalized local pairs,
and bounds adjusted place sums of logarithmic-derivative determinants by heights.
-/

import P.AdditionalResults.B.BoundedQuotientsAndPlaceHeightEstimates
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConsequences.B.FrameRouting
open MvPolynomial IntermediateField Module BoundContext ArithmeticBackground SupplementaryConditions SupportingContext.HeightAndValuationLemmas ArithmeticCore.V.Vojta Height NumberField Sum ArithmeticCore ArithmeticCore.V ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open Fintype (card)
noncomputable section

variable {σ α β ι K F : Type} [Field K] [Field F]
abbrev BinaryPolynomial2 (σ : Type) := MvPolynomial σ ℤ × MvPolynomial σ ℤ
def evalFraction2 (x : σ → K) (p : BinaryPolynomial2 σ) : K := aeval x p.1 * (aeval x p.2)⁻¹
def routedValue (x : σ → K) (l : σ) (p : BinaryPolynomial2 σ) : K := aeval x (pderiv l p.1) * (aeval x p.1)⁻¹ - aeval x (pderiv l p.2) * (aeval x p.2)⁻¹
def lam (x : σ ⊕ ι → K) (I : σ → BinaryPolynomial2 (σ ⊕ ι)) : Matrix σ σ K := .of fun s t => routedValue x (inl s) (I t)
def Frame2 (l : σ) (p : BinaryPolynomial2 σ) : Prop := pderiv l p.1 = 0 ∧ pderiv l p.2 = 0
theorem Frame2.routedValue {l : σ} {p} (h : Frame2 l p) (x : σ → K) : routedValue x l p = 0 := by simp [FrameRouting.routedValue, h.1, h.2]
theorem agreeOff (e : α → σ) (P : MvPolynomial α ℤ) {l} (h : ∀ o, e o ≠ l) : pderiv l (rename e P) = 0 := by
  classical exact pderiv_eq_zero_of_notMem_vars fun m => let ⟨o, _, k⟩ := mem_vars_rename _ _ m; h o k
theorem base_proof (O : ValuationSubring K) (x : σ → K) (l : σ) (h0 : x l ≠ 0) (h1 : 1 + x l ≠ 0) : ∃ p : BinaryPolynomial2 σ, (Bounded2 2 p.1 ∧ Bounded2 2 p.2) ∧
    (aeval x p.1 ≠ 0 ∧ aeval x p.2 ≠ 0) ∧ (∀ l', l ≠ l' → Frame2 l' p) ∧ O.valuation (evalFraction2 x p) = 1 ∧ 1 ≤ O.valuation (routedValue x l p) * maxValuation2 O ![1, x l] ^ 2 := by
  obtain ⟨k, a, b⟩ := exists_unit_among_three_shifts O h0 (m := maxValuation2 O ![1, x l]) ((map_one O.valuation).ge.trans
    (Finset.le_sup (f := fun o => O.valuation (![1, x l] o)) (Finset.mem_univ 0))) (Finset.le_sup (f := fun o => O.valuation (![1, x l] o)) (Finset.mem_univ 1))
  have c := bounded_mono183 (bounded_X7 l) one_le_two
  have d := bounded_add6 b1 (bounded_X7 l)
  have e : 1 + (x l)⁻¹ = (1 + x l) * (x l)⁻¹ := by field_simp; ring
  fin_cases k
  · exact ⟨(X l, 1), ⟨c, b1⟩, by simpa using h0, fun _ n => ⟨pderiv_X_of_ne n, by simp⟩, by simpa [evalFraction2] using a, by simpa [routedValue] using b⟩
  · exact ⟨(1 + X l, 1), ⟨d, b1⟩, by simpa using h1, fun _ n => ⟨by simp [pderiv_X_of_ne n], by simp⟩, by simpa [evalFraction2] using a, by simpa [routedValue] using b⟩
  refine ⟨(1 + X l, X l), ⟨d, c⟩, by simpa using ⟨h1, h0⟩, fun _ n => ⟨by simp [pderiv_X_of_ne n], pderiv_X_of_ne n⟩,
    (congrArg _ (by simp [evalFraction2, e])).trans a, b.trans_eq (congrArg (O.valuation · * _) ?_)⟩
  simp only [routedValue, map_add, map_one, aeval_X, Derivation.map_one_eq_zero, pderiv_X_self, zero_add]
  show -(x l)⁻¹ ^ 2 / (1 + (x l)⁻¹) = _
  rw [e]; field_simp; ring
theorem logDerivVector {R : Type} [CommRing R] [Algebra R K] [Fintype σ] [DecidableEq σ] (D : Derivation R K K) {x : σ → K} {l : σ}
    (h : ∀ l', D (x l') = if l = l' then 1 else 0) {p : BinaryPolynomial2 σ} (a : aeval x p.1 ≠ 0) (b : aeval x p.2 ≠ 0) : D (evalFraction2 x p) / evalFraction2 x p = routedValue x l p := by
  have c : ∀ P : MvPolynomial σ ℤ, D (aeval x P) = aeval x (pderiv l P) := fun P => by simp [LinearVojtaBound.chain_of_normal, h]
  rw [evalFraction2, routedValue, D.leibniz, D.leibniz_inv, c, c, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp; ring
variable [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
theorem degree_blockSum_ge (A : Matrix (α ⊕ β) (α ⊕ β) K) (P : Matrix α α K) (Q : Matrix β β K) (h : ∀ q t, A (inr q) (inl t) = 0)
    (h₁ : ∀ s t, A (inl s) (inl t) = P s t) (h₂ : ∀ s t, A (inr s) (inr t) = Q s t) : A.det = P.det * Q.det := by
  rw [← Matrix.fromBlocks_toBlocks A, show A.toBlocks₂₁ = 0 from Matrix.ext h, Matrix.det_fromBlocks_zero₂₁,
    show A.toBlocks₁₁ = P from Matrix.ext h₁, show A.toBlocks₂₂ = Q from Matrix.ext h₂]
variable [NumberField F]
theorem dyadicThreshold (B : ℕ) : parameterBound4 B F ≤ (B * B.factorial * 3 : ℕ) * (finrank ℚ F + logDiscr F) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have f1 : (1 : ℝ) ≤ B.factorial := Nat.one_le_cast.2 B.factorial_pos
  have relativeMass : 0 ≤ logDiscr F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at h1
  have h2 : logRootDiscriminant F ≤ logDiscr F := div_le_self relativeMass d1
  have h3 := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.trans (by norm_num : (_ : ℝ) < 3)).le (mul_nonneg (zero_le_one.trans d1) (zero_le_one.trans f1))
  rw [parameterBound4, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  push_cast; nlinarith
theorem spec {E : ℕ → ℕ} (hGrowth48 : PointBounds2.QuotientMinorHeightBound E) {G : ℕ} (x : (α ⊕ β) ⊕ ι → F) {κ B : Type} [Fintype κ] (p : κ → BinaryPolynomial2 ((α ⊕ β) ⊕ ι))
    (c : card ((α ⊕ β) ⊕ ι) + card κ ≤ G) (r : ∀ i, ∃ ρ : MvPolynomial (Option α) ℤ, Bounded2 G ρ ∧
      aeval (fun o : Option α => o.elim (x (inr i)) fun t => x (inl (inl t))) ρ = 0 ∧
      aeval (fun o : Option α => o.elim (x (inr i)) fun t => x (inl (inl t))) (pderiv none ρ) ≠ 0)
    (b : ∀ k, Bounded2 G (p k).1 ∧ Bounded2 G (p k).2) (z : ∀ k, aeval x (p k).1 ≠ 0 ∧ aeval x (p k).2 ≠ 0) (ne : ¬ Exceptional2 (E G) (x ∘ inl))
    (I : B → α ⊕ β → κ) (st : ∀ γ t l, inl (inl t) ≠ l → Frame2 l (p (I γ (inl t)))) (nz : ∀ γ, (lam x (p ∘ I γ)).det ≠ 0) (a a') :
    weightedPlaceSum2 (fun v => Real.log (norm2 v)) (fun γ => (lam x (p ∘ I γ)).det) (fun γ s => evalFraction2 x (p (I γ s))) a a' ≤
      (1 / (G + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * parameterBound4 (E G) F := by
  choose Q q0 quotOfSize_one hDvd28 using r
  let e : ι → Option α → (α ⊕ β) ⊕ ι := fun i o => o.elim (inr i) (inl ∘ inl)
  have hEInj : ∀ i, Function.Injective (e i) := by
    rintro i (_ | a) (_ | b) h
    exacts [rfl, absurd h inr_ne_inl, absurd h inl_ne_inr, congrArg some (inl_injective (inl_injective h))]
  have hXComp : ∀ i, x ∘ e i = fun o => o.elim (x (inr i)) fun t => x (inl (inl t)) := fun k => _root_.funext fun o => by cases o <;> rfl
  obtain ⟨ρ, hRhoBounded, r1, r2, hImageEq, hEvalFour⟩ : ∃ ρ : ι → MvPolynomial ((α ⊕ β) ⊕ ι) ℤ, (∀ i, Bounded2 G (ρ i)) ∧ (∀ i, aeval x (ρ i) = 0) ∧
      (∀ i, aeval x (pderiv (inr i) (ρ i)) ≠ 0) ∧ (∀ i j, j ≠ i → pderiv (inr j) (ρ i) = 0) ∧ ∀ i q, pderiv (inl (inr q)) (ρ i) = 0 :=
    ⟨fun i => rename (e i) (Q i), fun i => bounded_rename23 (q0 i) _, fun i => by rw [aeval_rename, hXComp, quotOfSize_one], fun i => by
      rw [show pderiv (inr i) (rename (e i) (Q i)) = _ from pderiv_rename (hEInj i) none _, aeval_rename, hXComp]
      exact hDvd28 i, fun i j h => agreeOff _ _ (by rintro (_ | o) <;> simp [e, h.symm]), fun i q => agreeOff _ _ (by rintro (_ | o) <;> simp [e])⟩
  let v : α ⊕ β → (α ⊕ β) ⊕ ι → F := fun s => Sum.elim (fun t => if s = t then 1 else 0) fun i =>
    -aeval x (pderiv (inl s) (ρ i)) / aeval x (pderiv (inr i) (ρ i))
  let v' : α ⊕ β → κ → F := fun s k => (aeval x (p k).2)⁻¹ * ∑ l, v s l * (aeval x (pderiv l (p k).1) - aeval x (pderiv l (p k).2) * evalFraction2 x (p k))
  have en : ∀ s k, (∀ j, v s (inr j) = 0 ∨ Frame2 (inr j) (p k)) → v' s k / evalFraction2 x (p k) = routedValue x (inl s) (p k) := fun s k h => by
    have := (z k).1; have := (z k).2
    simp only [v']
    rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := .univ (α := ι)) fun j _ => (h j).elim (fun e => by rw [e, zero_mul]) fun e => by simp [e.1, e.2]]
    simp only [v, elim_inl, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, evalFraction2, routedValue]
    field_simp; ring
  have e1 := fun γ s t => en s (I γ (inl t)) fun j => .inr (st γ t _ inl_ne_inr)
  have hDetEq : ∀ γ, tangentLogMinor (fun k => evalFraction2 x (p k)) v' (I γ) = (lam x (p ∘ I γ)).det := fun γ => by
    have := fun q t => (st γ t (inl (inr q)) (by simp)).routedValue x
    rw [degree_blockSum_ge (lam x (p ∘ I γ)) (.of fun s t => routedValue x (inl (inl s)) (p (I γ (inl t)))) (.of fun s t => routedValue x (inl (inr s)) (p (I γ (inr t)))) this
      (fun _ _ => rfl) fun _ _ => rfl]
    exact degree_blockSum_ge _ _ _ (fun q t => (e1 γ (inr q) t).trans (this q t)) (fun s t => e1 γ (inl s) t) fun q q' =>
      en (inr q) (I γ (inr q')) fun j => .inl (by simp [v, hEvalFour])
  rw [← _root_.funext hDetEq]
  exact (hGrowth48 G _ ι κ ρ _ _ c (fun i => bounded_mono183 (hRhoBounded i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)) b F x v _ v' ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal fun i => aeval x (pderiv (inr i) (ρ i)) from
        Matrix.ext fun i j => by by_cases h : i = j <;> simp [h, hImageEq i j, Ne.symm], Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by
      rw [Fintype.sum_sum_type, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ h => by rw [hImageEq i j h, map_zero, mul_zero]]
      simp [v, div_mul_cancel₀ _ (r2 i)]⟩ (fun k => ⟨(z k).2, (mul_comm _ _).trans (inv_mul_cancel_right₀ (z k).2 _)⟩)
    fun s k => mul_inv_cancel_left₀ (z k).2 _).resolve_left ne (fun w => I (a w)) (fun w => I (a' w)) (fun _ => hDetEq _ ▸ nz _) fun _ => hDetEq _ ▸ nz _

theorem expansionSize (g : ℕ) : ∃ E : ℕ → ℕ, E (T 12 g) ≤ T 30 g ∧ PointBounds2.QuotientMinorHeightBound E := by
  refine ⟨_, ?_, differenceQuotient⟩
  refine boostedConfig 14 12 ?_
  generalize T 12 g = R
  have a : Le 6 R (((R + 1) ^ 3 + 1) ^ 5) := ((((Le.pairSub (j := 0) le_rfl).add Le.discriminant_estimates_le_bound).pow Le.discriminant_estimates_le_bound).add Le.discriminant_estimates_le_bound).pow Le.discriminant_estimates_le_bound
  have b : Le 6 R (10 ^ 15) := Le.pow (j := 4) Le.discriminant_estimates_le_bound Le.discriminant_estimates_le_bound
  have c := b.mul a
  generalize 10 ^ 15 * ((R + 1) ^ 3 + 1) ^ 5 = Z at c ⊢
  exact (Le.pow Le.discriminant_estimates_le_bound (Le.pow Le.discriminant_estimates_le_bound (Le.pow Le.discriminant_estimates_le_bound c))).add Le.discriminant_estimates_le_bound
attribute [local irreducible] T in
set_option maxHeartbeats 800000 in
theorem pow (of_packed_stages : NonExceptionalDerivativeRelation) (cd : BoundedPolyCountBound) (htPos2 : WeightControlClosureProperties) (ms : SpecializedLogHeightComparison) : RealizationHeightBound := by
  intro F ι _ _ _ n ν k g r c S y M κ H zariskiFilter mulEqZeroOfRange differentialBound H0 hMemAdjoin4 ne hH D U hD hU g₀ a f h h' regularOfDiff q0 ta comparisonDescent loc
  classical
  obtain ⟨-, t2, adSumTriple, zilberPink⟩ := htPos2 M.L F _ (Sum.elim M.ξ M.η) M.z
  let e : (S ⊕ Fin n × Fin ν) ⊕ ι → ι ⊕ Fin n × Fin ν := Sum.elim (Sum.map (↑) id) inl
  have cs : card ((S ⊕ Fin n × Fin ν) ⊕ ι) ≤ g := by have := M.weightedColumnBlocks.2.1; simp only [Fintype.card_sum] at this ⊢; omega
  have cS : card (S ⊕ Fin n × Fin ν) ≤ g := le_trans (by rw [Fintype.card_sum (β := ι)]; omega) cs
  have g2 : g + 2 + g ≤ T 1 g := le_trans (by nlinarith) (add_sq_le_tower_one g)
  have hTwoG : g + 2 + (g + 2) ≤ T 7 g := boostedConfig 1 1 ((Le.pairSub (by omega)).add (Le.pairSub (by omega)))
  have mem : ∀ {x}, QuotOfSize2 (T 7 g) (Sum.elim M.ξ M.η) x → x ∈ M.z.A := fun h => M.mem_valuationRing_of_quotOfSize _ (quotOfSize_mono8 h (T_mono (by omega) le_rfl))
  have hQuotSize : ∀ l, QuotOfSize2 1 (Sum.elim M.ξ M.η) (Sum.elim M.ξ M.η l) := fun l => by simpa using quotOfSize_aeval3 (bounded_X7 l) id
  have hEvalRel : ∀ l, SubFamily M.z (Sum.elim M.ξ M.η l) (Sum.elim c y l) := fun l => by
    have := toFamily2 (mem (quotOfSize_mono8 (hQuotSize l) (by omega)))
    rcases l with i | q
    exacts [this.imp fun _ h => ⟨h.1, h.2.trans (M.val.1 i)⟩, this.imp fun _ h => ⟨h.1, h.2.trans (M.val.2 q)⟩]
  obtain ⟨X, hX⟩ : ∃ X, X = Sum.elim M.ξ M.η ∘ e := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim c y ∘ e := ⟨_, rfl⟩
  have hEv := SubFamily.ev (ξ := X) (t := x) (z := M.z) fun l => by rw [hX, hx]; exact hEvalRel (e l)
  have hXInl : ∀ t, X (inl (inl t)) = M.ξ t := fun _ => congrFun hX _
  have hBoundedQuot : ∀ {G P}, Bounded2 G P → QuotOfSize2 G (Sum.elim M.ξ M.η) (aeval X P) := fun b => by rw [hX]; exact quotOfSize_aeval3 b e
  obtain ⟨_, hPairSpec⟩ := exists_fintype_card_le_of_encard_le (S := {p : BinaryPolynomial2 ((S ⊕ Fin n × Fin ν) ⊕ ι) | (Bounded2 (g + 2) p.1 ∧ Bounded2 (g + 2) p.2) ∧ aeval X p.1 ≠ 0 ∧ aeval X p.2 ≠ 0})
    ((Set.encard_le_encard fun p h => h.1).trans (input_bound_double_exp cd))
  generalize hQ : {p : BinaryPolynomial2 ((S ⊕ Fin n × Fin ν) ⊕ ι) | (Bounded2 (g + 2) p.1 ∧ Bounded2 (g + 2) p.2) ∧ aeval X p.1 ≠ 0 ∧ aeval X p.2 ≠ 0} = Q at *
  have mQ := fun p : Q => hQ.ge p.2
  have hMemFun := fun {P} (b : Bounded2 (g + 2) P) n => (hEv P).inv2 n (mem (quotOfSize_inv (quotOfSize_mono8 (hBoundedQuot b) (by omega))))
  let B := {I : S ⊕ Fin n × Fin ν → Q // (∀ t l, inl (inl t) ≠ l → Frame2 l (I (inl t)).1) ∧ (lam X ((↑) ∘ I)).det ≠ 0}
  have hDetQuot : ∀ I : B, QuotOfSize2 (T 7 g) (Sum.elim M.ξ M.η) (lam X ((↑) ∘ I.1)).det := fun I => quotOfSize_mono8 (quotOfSize_det (g := 13 * (g + 1)) fun s t => by
      obtain ⟨⟨p, q⟩, -⟩ := mQ (I.1 t)
      rw [lam, Matrix.of_apply, routedValue, sub_eq_add_neg]
      exact quotOfSize_mono8 (quotOfSize_add (quotOfSize_mul (hBoundedQuot (bounded_pderiv3 p _)) (quotOfSize_inv (hBoundedQuot p))) (quotOfSize_neg (quotOfSize_mul (hBoundedQuot (bounded_pderiv3 q _)) (quotOfSize_inv (hBoundedQuot q))))) (by omega))
    (boostedConfig 5 0 ((Le.pairSub (le_tower3 0 cS)).factorial3.mul ((((Le.pairSub (le_tower3 0 cS)).mul (Le.mul Le.discriminant_estimates_le_bound ((Le.pairSub (j := 0) (self_le_T 0 g)).add Le.discriminant_estimates_le_bound))).add Le.discriminant_estimates_le_bound))))
  have sj : ∀ I : B, SubFamily M.z (lam X ((↑) ∘ I.1)).det (lam x ((↑) ∘ I.1)).det := fun I => SubFamily.det fun s t =>
    ((hEv _).mul (hMemFun (mQ _).1.1 (mQ _).2.1).2).sub2 ((hEv _).mul (hMemFun (mQ _).1.2 (mQ _).2.2).2)
  have hT8LeT10 : T 8 (g + 2 + card ((S ⊕ Fin n × Fin ν) ⊕ ι)) ≤ T 10 g := encoding_of_combined_input (le_trans (by omega) g2)
  obtain ⟨E, hE, hGrowth48⟩ := expansionSize g
  have fs := spec hGrowth48 (G := T 12 g) x ((↑) : Q → _) (boostedConfig 2 10 ((Le.pairSub (le_tower3 10 cs)).add (((Le.pairSub hT8LeT10).mul (Le.pairSub hT8LeT10)).of_le2 hPairSpec)))
    (fun i => (of_packed_stages F S (fun t => c t) (c i) k (fun ⟨P, p0, p1, p2⟩ => ne ⟨rename inl P, (map_ne_zero_iff _ (rename_injective _ inl_injective)).2 p0,
      bounded_mono183 (bounded_rename23 p1 _) (le_tower3 30 zariskiFilter), by rwa [aeval_rename]⟩) ((M.alg i).imp fun P p => ⟨p.1, p.2.1, SubFamily.topPath (z := M.z) (by
        rw [← p.2.2]; refine SubFamily.ev ?_ P; rintro (_ | t); exacts [hEvalRel (inl i), hEvalRel (inl t)])⟩)).imp fun _ h => ⟨bounded_mono183 h.1 (boostedConfig 3 0
          ((Le.pow Le.discriminant_estimates_le_bound (Le.pairSub (le_tower3 0 zariskiFilter))).mul (Le.pairSub (le_tower3 0 zariskiFilter)))), by rw [hx]; exact h.2⟩)
    (fun p => ⟨bounded_mono183 (mQ p).1.1 (le_T_of_le_T (le_trans (by omega) g2)), bounded_mono183 (mQ p).1.2 (le_T_of_le_T (le_trans (by omega) g2))⟩)
    (fun p => ⟨(hMemFun (mQ p).1.1 (mQ p).2.1).1, (hMemFun (mQ p).1.2 (mQ p).2.2).1⟩) (fun ⟨P, p0, p1, p2⟩ => ne ⟨P, p0, bounded_mono183 p1 hE, by
      rw [← p2, hx]; exact congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl))⟩) (B := B) (↑) (fun I => I.2.1) fun I => ((sj I).inv2 I.2.2 (mem (quotOfSize_inv (hDetQuot I)))).1
  choose h₁ f1 f2 using comparisonDescent
  obtain ⟨ι₁, _, a', a1, a2, a3, hASpec⟩ := adSumTriple _ _ _ n ta
  obtain ⟨ι₂, _, b', b1, -, hBSpec, hBFinal⟩ := t2 _ _ _ _ _ _ (zilberPink _ _ _ _ f2) (adSumTriple _ _ _ (2 * r) (zilberPink S 1 (fun t O => maxValuation2 O ![1, M.ξ t]) (fun t => logHouse ![1, c t]) fun t => by
    have v : (fun i => M.z.val (![1, M.ξ t] i)) = ![1, c t] := _root_.funext (Fin.forall_fin_two.2 ⟨SubFamily.val ⟨1, rfl, map_one _⟩, M.val.1 t⟩)
    exact ⟨_, inferInstance, ![1, M.ξ t], Fin.forall_fin_two.2 ⟨⟨quotOfSize_one, one_mem _⟩, hQuotSize (inl t), mem (quotOfSize_mono8 (hQuotSize (inl t)) (by omega))⟩,
      v.trans_ne fun z => one_ne_zero (congrFun z 0), fun _ => rfl, congrArg logHouse v⟩))
  have hCardSLe : card S ≤ card ι := (Fintype.card_coe S).trans_le S.card_le_univ
  have hDegSum : card (Fin n) * g + 2 * r * (card S * 1) ≤ T 7 g := boostedConfig 3 0 (((Le.pairSub (le_tower3 0 ((Fintype.card_fin n).trans_le differentialBound))).mul (Le.pairSub (self_le_T 0 g))).add
    ((Le.mul Le.discriminant_estimates_le_bound (Le.pairSub (j := 0) (le_tower3 0 mulEqZeroOfRange))).mul (Le.pairSub (le_tower3 0 (by rw [Fintype.card_sum] at cS; omega)))))
  have hNG : n * g ≤ T 7 g := le_trans (by rw [Fintype.card_fin]; omega) hDegSum
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have m := ms M.L F _ _ ι₁ ι₂ B _ (T 7 g) r _ _ M.z a' b' (g₀ ^ n) (fun I => (lam X ((↑) ∘ I.1)).det) (fun I s => evalFraction2 X (I.1 s))
    (finrank ℚ F * (H + parameterBound4 (E (T 12 g)) F))
    ⟨M.weightedColumnBlocks.1, le_tower3 7 (M.weightedColumnBlocks.2.1.trans zariskiFilter), fun l => (M.weightedColumnBlocks.2.2 l).imp fun _ h => ⟨h.1, bounded_mono183 h.2.1 (le_tower3 7 zariskiFilter), h.2.2⟩⟩ (le_tower3 7 mulEqZeroOfRange)
    (fun _ h => M.mem_valuationRing_of_quotOfSize _ (quotOfSize_mono8 h (encoding_of_combined_input le_rfl))) (fun z => a2 (_root_.funext fun i => (congrArg M.z.val (congrFun z i)).trans (toFamily2 M.z.A.zero_mem).topPath)) (pow_ne_zero _ regularOfDiff) (by
      rintro _ (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [quotOfSize_mono8 (quotOfSize_pow q0 n) hNG, quotOfSize_mono8 (a1 i).1 hNG, quotOfSize_mono8 (b1 i).1 hDegSum])
    (fun I => ⟨I.2.2, hDetQuot I, fun s => ⟨mul_ne_zero (mQ _).2.1 (inv_ne_zero (mQ _).2.2), quotOfSize_mono8 (quotOfSize_mul (hBoundedQuot (mQ _).1.1) (quotOfSize_inv (hBoundedQuot (mQ _).1.2))) hTwoG⟩⟩)
    (fun O o => ?_) fun α β => ?_
  · have relativeMass : 0 ≤ logDiscr F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have l1 : ((r * (E (T 12 g) * (E (T 12 g)).factorial * 3) + T 50 (T 7 g) : ℕ) : ℝ) ≤ (T 70 g : ℕ) := Nat.cast_le.2 (boostedConfig 6 58
      (((Le.pairSub (le_tower3 58 mulEqZeroOfRange)).mul ((((Le.pairSub (le_T_of_le_T hE)).mul (Le.pairSub (j := 0) (le_T_of_le_T hE)).factorial3).mul Le.discriminant_estimates_le_bound))).add (Le.pairSub (encoding_of_combined_input le_rfl))))
    have hMulLeR := mul_le_mul_of_nonneg_left (dyadicThreshold (F := F) (E (T 12 g))) (Nat.cast_nonneg r)
    have hSumLeCard := Finset.sum_le_card_nsmul .univ _ _ fun i _ => f1 i
    have hSumHeightLe := (Finset.sum_le_card_nsmul .univ (fun t : S => logHouse ![1, c t]) _ fun t _ => hH (inl t)).trans
      (nsmul_le_nsmul_left H0 (hCardSLe.trans (Nat.le_self_pow two_ne_zero _)))
    have hRMulLe := mul_le_mul_of_nonneg_left hSumHeightLe (Nat.cast_nonneg r)
    have hMulL1 := mul_le_mul_of_nonneg_right l1 (add_nonneg (zero_le_one.trans d1) relativeMass)
    have hLeMulT := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (T 50 (T 7 g))) (le_add_of_le_of_nonneg d1 relativeMass)
    rw [(div_eq_iff (by linarith)).1 hASpec, (div_eq_iff (by linarith)).1 hBFinal, mul_left_comm, mul_comm, mul_comm _ (finrank ℚ F : ℝ), ← mul_add,
      ← mul_add] at m
    replace m := le_of_mul_le_mul_left m (by linarith)
    simp only [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul r, Nat.cast_mul 2, Nat.cast_ofNat] at hSumLeCard hRMulLe hMulL1 m
    linarith
  · choose u u1 hTransBound twoCoordinateWittTriple using loc O o
    choose p q p1 p2 dyadic_theta_dependence_of_components hLinRel using fun i b => (hU i (u i) (u1 i)).2 b
    choose w c1 c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor using fun t : S => base_proof O X (inl (inl t)) ((hXInl t).trans_ne (M.weightedColumnBlocks.1.ne_zero (inl t))) fun z =>
      M.weightedColumnBlocks.1.transcendental (inl t) (show IsAlgebraic ℚ (M.ξ t) by rw [← hXInl, eq_neg_of_add_eq_zero_right z]; exact isAlgebraic_one.neg)
    let ε : Fin n → ι ⊕ Fin ν → (S ⊕ Fin n × Fin ν) ⊕ ι := fun i => Sum.elim inr fun b => inl (inr (i, b))
    have hAevalRename : ∀ i P, aeval X (rename (ε i) P : MvPolynomial _ ℤ) = aeval (Sum.elim M.ξ fun b => M.η (i, b)) P := fun i P => by
      rw [aeval_rename, hX]; exact congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl))
    have hNeZero := fun i b => (hLinRel i b).symm.trans_ne (mul_ne_zero (dyadic_theta_dependence_of_components i b) (O.valuation.ne_zero_iff.1 ((hTransBound i b).trans_ne one_ne_zero)))
    have hInvEq := fun i b => (mul_inv_eq_iff_eq_mul₀ (dyadic_theta_dependence_of_components i b)).2 ((hLinRel i b).symm.trans (mul_comm _ _))
    let I : S ⊕ Fin n × Fin ν → Q := Sum.elim (fun t => ⟨w t, hQ.le ⟨⟨bounded_mono183 (c1 t).1 le_add_self, bounded_mono183 (c1 t).2 le_add_self⟩, c2 t⟩⟩) fun s =>
      ⟨(rename (ε s.1) (p s.1 s.2), rename (ε s.1) (q s.1 s.2)), hQ.le ⟨⟨bounded_mono183 (bounded_rename23 (p1 _ _) _) le_self_add, bounded_mono183 (bounded_rename23 (p2 _ _) _) le_self_add⟩,
        (hAevalRename _ _).trans_ne (hNeZero _ _), (hAevalRename _ _).trans_ne (dyadic_theta_dependence_of_components _ _)⟩⟩
    have dt : (lam X ((↑) ∘ I)).det = (∏ t, routedValue X (inl (inl t)) (w t)) * ∏ i, (logJacobianDet2 (D i) (u i)).1 := by
      have e0 : ∀ i, (logJacobianDet2 (D i) (u i)).1 = (Matrix.of fun b b' => (D i b (u i b') / u i b').1).det := fun i =>
        (adjoin κ (Set.range fun b => M.η (i, b))).val.toRingHom.map_det (Matrix.of fun b b' => D i b (u i b') / u i b')
      rw [← Matrix.det_diagonal (n := S), Finset.prod_congr rfl fun i _ => e0 i,
        ← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin n) (Fin ν))]
      refine degree_blockSum_ge _ _ _ (fun q t => (finiteness_branch_of_auxiliary_results t (inl (inr q)) (by simp)).routedValue X) (fun s t => ?_) fun ⟨i, b⟩ ⟨i', b'⟩ => ?_
      · obtain rfl | z := eq_or_ne s t
        · rw [Matrix.diagonal_apply_eq]; rfl
        rw [Matrix.diagonal_apply_ne _ z]
        exact (finiteness_branch_of_auxiliary_results t (inl (inl s)) fun k => z (inl_injective (inl_injective k)).symm).routedValue X
      rw [Matrix.submatrix_apply, Equiv.prodComm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.swap_prod_mk]
      change routedValue X (inl (inr (i, b))) (rename (ε i') (p i' b'), rename (ε i') (q i' b')) = _
      obtain rfl | z := eq_or_ne i i'
      · let W : ι ⊕ Fin ν → adjoin κ (Set.range fun b => M.η (i, b)) := Sum.elim (fun l => algebraMap κ _ ⟨_, hMemAdjoin4 l⟩) fun b => ⟨_, subset_adjoin _ _ ⟨b, rfl⟩⟩
        have hAevalW : ∀ P : MvPolynomial _ ℤ, (aeval W P).1 = aeval (Sum.elim M.ξ fun b => M.η (i, b)) P := fun P =>
          (LinearVojtaBound.map_aeval_int26 (adjoin κ _).val.toRingHom W P).trans (congrArg (aeval · P) (_root_.funext (by rintro (_ | _) <;> rfl)))
        have := congrArg Subtype.val (logDerivVector (D i b) (x := W) (l := inr b) (by
          rintro (l | l); exacts [(D i b).map_algebraMap _, (hD i b l).trans (by simp)]) (p := (p i b', q i b'))
          (fun z => hNeZero i b' ((hAevalW _).symm.trans (congrArg Subtype.val z))) fun z => dyadic_theta_dependence_of_components i b' ((hAevalW _).symm.trans (congrArg Subtype.val z)))
        rw [show evalFraction2 W _ = u i b' from Subtype.ext ((congrArg₂ (· * ·⁻¹) (hAevalW _) (hAevalW _)).trans (hInvEq i b'))] at this
        rw [Matrix.blockDiagonal_apply_eq, Matrix.of_apply, this]
        have j : Function.Injective (ε i) := by
          rintro (_ | _) (_ | _) h
          exacts [congrArg inl (inr_injective h), absurd h inr_ne_inl, absurd h inl_ne_inr,
            congrArg inr (congrArg Prod.snd (inr_injective (inl_injective h)))]
        change routedValue X (ε i (inr b)) _ = _
        simp only [routedValue, pderiv_rename j, hAevalRename, ← hAevalW]; rfl
      have o : ∀ s, ε i' s ≠ inl (inr (i, b)) := by
        rintro (_ | _) k
        exacts [inr_ne_inl k, z (congrArg Prod.fst (inr_injective (inl_injective k))).symm]
      rw [Matrix.blockDiagonal_apply_ne _ _ _ z, routedValue, agreeOff (ε i') (p i' b') o, agreeOff (ε i') (q i' b') o, map_zero, zero_mul, zero_mul, sub_zero]
    refine ⟨⟨I, finiteness_branch_of_auxiliary_results, dt.trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun t _ z => by simpa [z] using widthFactor t)
      (Finset.prod_ne_zero_iff.2 fun i _ z => (hU i _ (u1 i)).1 (Subtype.ext z)))⟩, ?_, ?_⟩
    · rintro (t | s)
      · exact slotLabels t
      change O.valuation (aeval X (rename (ε s.1) (p s.1 s.2)) * (aeval X (rename (ε s.1) (q s.1 s.2)))⁻¹) = 1
      rw [hAevalRename, hAevalRename, hInvEq, hTransBound]
    have h1 := Finset.prod_le_prod' fun i (_ : i ∈ Finset.univ) => twoCoordinateWittTriple i
    have h2 := one_le_pow_of_one_le' (Finset.one_le_prod' fun l (_ : l ∈ Finset.univ) => widthFactor l) r
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_pow] at h1
    rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_pow, ← pow_mul] at h2
    change _ ≤ O.valuation (lam X ((↑) ∘ I)).det ^ r * _
    rw [dt, a3, hBSpec, map_pow, map_mul, map_prod, map_prod, ← mul_pow (O.valuation g₀), mul_pow (∏ t, _), mul_comm (_ ^ r) (_ ^ r), mul_mul_mul_comm]
    exact h1.trans (le_mul_of_one_le_right' (by simpa only [hXInl] using h2))
  rw [_root_.funext fun I => (sj I).val, show (fun (I : B) s => M.z.val (evalFraction2 X (I.1 s))) = fun I s => evalFraction2 x (I.1 s) from
    _root_.funext fun I => _root_.funext fun s => ((hEv _).mul (hMemFun (mQ _).1.2 (mQ _).2.2).2).val, mul_add]
  refine (fs α β).trans (add_le_add ?_ le_rfl)
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ F * H) fun l _ => by
    refine le_trans (le_of_eq ?_) ((logHeight_comp_le ![1, 0] _).trans ((div_le_iff₀' (by linarith)).1 (hH (e l))))
    rw [logHeight₁_eq_logHeight, hx]
    exact congrArg _ (_root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((le_tower3 12 cs).trans (Nat.le_succ _)))

end
end SupplementaryConsequences.B.FrameRouting
