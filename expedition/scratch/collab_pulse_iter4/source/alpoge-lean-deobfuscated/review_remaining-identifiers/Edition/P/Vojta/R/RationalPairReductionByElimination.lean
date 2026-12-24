/- Reading edition
Uses regular system variable elimination to turn polynomial relations into exceptional or
low-height relations or reduce the number of free coordinates or parameters.
-/

module
public import P.Vojta.R.RationalExtensionAndRelationReductions
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.SubstMap
open StatementData NumberField MvPolynomial Module ArithmeticCore.V.Vojta
open ArithmeticCore.UniformSelection.PolyNorms (Small2 small_poly_closure coeffNatAbsSum5 coeff_l1_norm_sum_le coeff_l1_norm_mul_le coeff_l1_norm_monomial exponent_le_sum)
open Fintype (card)

private theorem small_mono14 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Small2 2 a P) (hab : a ≤ b) :
    Small2 2 b P :=
  (small_poly_closure σ 2 a b P 0 le_rfl).1 h hab

private theorem small_iterated_pderiv {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : Small2 2 b P) (l : List σ) :
    Small2 2 (2 ^ l.length * b) (l.foldr (fun i Q => pderiv i Q) P) := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    have := (small_poly_closure σ 2 0 (2 ^ l.length * b) _ 0 le_rfl).2.2.2.2.1 i ih
    simpa [List.foldr, pow_succ, mul_assoc, mul_comm, mul_left_comm] using this

private theorem small_rename_of_injective {σ τ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (h : Small2 2 b P) {f : σ → τ}
    (hf : Function.Injective f) : Small2 2 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : coeffNatAbsSum5 (rename f P) = coeffNatAbsSum5 P := by
    unfold coeffNatAbsSum5
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2

private theorem small_coeff_sumAlgEquiv {α β : Type} {b : ℕ} {P : MvPolynomial (α ⊕ β) ℤ} (hP : Small2 2 b P)
    (m : α →₀ ℕ) : Small2 2 b ((sumAlgEquiv ℤ α β P).coeff m) := by
  classical
  have hc : ∀ n, ((sumAlgEquiv ℤ α β P).coeff m).coeff n = P.coeff (m.sumElim n) := fun n =>
    coeff_coeff_sumAlgEquiv_apply_apply_apply ℤ α β P m n
  have hinj : Function.Injective fun n : β →₀ ℕ => m.sumElim n := fun n n' h => by
    ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
  have hIndexWeightEq : ∀ n : β →₀ ℕ, (n.sum fun _ e => e) ≤ (m.sumElim n).sum fun _ e => e := fun n => by
    rw [Finsupp.sumElim_eq_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_left _ _
  refine ⟨Finset.sup_le fun n hn => ?_, ?_⟩
  · have hn' : m.sumElim n ∈ P.support := by rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn
    exact (hIndexWeightEq n).trans ((le_totalDegree hn').trans hP.1)
  · refine le_trans ?_ hP.2
    unfold coeffNatAbsSum5
    rw [Finset.sum_congr rfl fun n _ => by rw [hc n]]
    rw [← Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun x _ y _ hxy => hinj hxy]
    refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun n hn => ?_)
    rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn

private theorem two_pow_mul_le_of_lift {G G' : ℕ → ℕ} (hG : Lift G G') {g k b i : ℕ} (hk : k ≤ b) (hb : b ≤ G^[i] g)
    (hi : i ≤ 96) : 2 ^ k * b ≤ G' g := by
  have h1 : 2 ^ k ≤ G^[i + 1] g := (Nat.pow_le_pow_right (by norm_num) hk).trans (hG.1.two_pow_le_growth hb)
  have h2 : b ≤ G^[i + 1] g := hG.1.up hb (Nat.le_succ i)
  exact hG.le (hG.1.val_prod_le_add h1 h2) (by omega)

private theorem partialEval_pderiv_inr {α β F : Type} [CommRing F] (c : α → F) (i : β) (P : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) (pderiv (Sum.inr i) P) =
      pderiv i (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with a | b
    · simp [hp]
    · by_cases hb : b = i
      · subst hb; simp [hp]
      · simp [hp, hb]

private theorem specialize_iterated_pderiv {α β F : Type} [CommRing F] (c : α → F) (l : List β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) P) =
      l.foldr (fun i Q => pderiv i Q) (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.foldr]; rw [partialEval_pderiv_inr, ih]

private theorem partialEval_rename_sumMap {α α' β β' F : Type} [CommRing F] (c : α' → F) (f : α → α') (g : β → β')
    (Q : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α' ⊕ β' → MvPolynomial β' F) (rename (Sum.map f g) Q) =
      rename g (aeval (Sum.elim (fun a => C (c (f a))) X : α ⊕ β → MvPolynomial β F) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => rcases v with a | b <;> simp [hp]

private theorem aeval_partialEval_eq_aeval_sumElim {α β F : Type} [Field F] (c : α → F) (t : β → F) (Q : MvPolynomial (α ⊕ β) ℤ) :
    aeval t (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) Q) = aeval (Sum.elim c t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, aeval_X]; rcases v with a | b <;> simp

private theorem map_sum_alg_equiv_eq_specialize {α β F : Type} [CommRing F] (c : α → F) (P : MvPolynomial (α ⊕ β) ℤ) :
    map (aeval c : MvPolynomial α ℤ →ₐ[ℤ] F).toRingHom (sumAlgEquiv ℤ β α (rename Sum.swap P)) =
      aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, aeval_X]; rcases v with a | b <;> simp

private theorem totalDegree_aeval_le_of_linear {α β F : Type} [CommRing F] (f : α → MvPolynomial β F)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial α ℤ) : (aeval f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simp only [mul_one]
  exact le_totalDegree hm

private theorem regular_system_add_free_variables {γ E F : Type} [Fintype γ] [Fintype E] [Field F] {U : Finset γ}
    {H : γ → MvPolynomial γ ℤ} {c : γ → F} (h : IsRegularSystemAt U H c) (d : E → F) :
    IsRegularSystemAt (U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (H j)) 0) (Sum.elim c d) := by
  classical
  refine ⟨fun i hi => ?_, fun v hV hrel => ?_⟩
  · rcases i with j | e
    · simp only [Finset.inl_mem_disjSum] at hi
      simpa [aeval_rename] using h.1 j hi
    · simp at hi
  · have hw : (fun j => v (Sum.inl j)) = 0 := h.2 _ (fun l hl => hV _ (by simpa using hl)) fun j hj => by
      have := hrel (Sum.inl j) (by simpa using hj)
      rw [Fintype.sum_sum_type] at this
      simpa [pderiv_rename Sum.inl_injective, aeval_rename, hV] using this
    funext l
    rcases l with j | e
    · exact congrFun hw j
    · exact hV _ (by simp)


private def equivRangeComplSum {A V : Type} (f : A → V) (hf : Function.Injective f) : V ≃ {v // v ∉ Set.range f} ⊕ A :=
  haveI := Classical.decPred (· ∈ Set.range f)
  (Equiv.sumCompl (· ∈ Set.range f)).symm.trans ((Equiv.sumComm _ _).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.ofInjective f hf).symm))

private theorem split_range_apply_image {A V : Type} (f : A → V) (hf : Function.Injective f) (k : A) :
    equivRangeComplSum f hf (f k) = Sum.inr k := by
  simp [equivRangeComplSum, Equiv.sumCompl]

private theorem eval_map_aeval_sumAlgEquiv {A B R F : Type} [CommRing R] [CommRing F] [Algebra R F] (x : A → F)
    (y : B → F) (P : MvPolynomial (B ⊕ A) R) :
    eval y (map (aeval x : MvPolynomial A R →ₐ[R] F).toRingHom (sumAlgEquiv R B A P)) = aeval (Sum.elim y x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, aeval_X]; rcases v with b | a <;> simp

private theorem coeff_rename_equiv {V W R : Type} [CommSemiring R] (e : V ≃ W) (P : MvPolynomial V R)
    (m : W →₀ ℕ) : (rename e P).coeff m = P.coeff (m.mapDomain e.symm) := by
  conv_lhs => rw [show m = (m.mapDomain e.symm).mapDomain e by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]]
  exact coeff_rename_mapDomain e e.injective P _

private theorem totalDegree_coeff_sumAlgEquiv_le {A B R : Type} [CommSemiring R] (P : MvPolynomial (B ⊕ A) R)
    (β : B →₀ ℕ) : ((sumAlgEquiv R B A P).coeff β).totalDegree ≤ P.totalDegree := by
  classical
  have hc : ∀ n, ((sumAlgEquiv R B A P).coeff β).coeff n = P.coeff (β.sumElim n) := fun n =>
    coeff_coeff_sumAlgEquiv_apply_apply_apply R B A P β n
  have hIndexWeightEq : ∀ n : A →₀ ℕ, (n.sum fun _ e => e) ≤ (β.sumElim n).sum fun _ e => e := fun n => by
    rw [Finsupp.sumElim_eq_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_left _ _
  refine Finset.sup_le fun n hn => (hIndexWeightEq n).trans (le_totalDegree ?_)
  rw [MvPolynomial.mem_support_iff, ← hc]
  exact MvPolynomial.mem_support_iff.mp hn

private theorem split_coeff_degree_and_coeff {A V R : Type} [CommSemiring R] (f : A → V) (hf : Function.Injective f)
    (P : MvPolynomial V R) (β : {v // v ∉ Set.range f} →₀ ℕ) :
    ((sumAlgEquiv R _ A (rename (equivRangeComplSum f hf) P)).coeff β).totalDegree ≤ P.totalDegree ∧
      ∀ n, ∃ m, ((sumAlgEquiv R _ A (rename (equivRangeComplSum f hf) P)).coeff β).coeff n = P.coeff m :=
  ⟨(totalDegree_coeff_sumAlgEquiv_le _ β).trans (totalDegree_rename_le _ _), fun n =>
    ⟨(β.sumElim n).mapDomain (equivRangeComplSum f hf).symm,
      (coeff_coeff_sumAlgEquiv_apply_apply_apply R _ A _ β n).trans (coeff_rename_equiv _ P _)⟩⟩

private theorem exists_extension_or_vanishing_coeff {A V R F : Type} [CommRing R] [Field F] [Infinite F] [Algebra R F] (f : A → V)
    (hf : Function.Injective f) (P : MvPolynomial V R) (hP : P ≠ 0) (x : A → F) :
    (∃ y : V → F, (∀ k, y (f k) = x k) ∧ aeval y P ≠ 0) ∨
      ∃ β, (sumAlgEquiv R _ A (rename (equivRangeComplSum f hf) P)).coeff β ≠ 0 ∧
        aeval x ((sumAlgEquiv R _ A (rename (equivRangeComplSum f hf) P)).coeff β) = 0 := by
  classical
  set P' := sumAlgEquiv R _ A (rename (equivRangeComplSum f hf) P) with hP'
  by_cases h : ∀ β, aeval x (P'.coeff β) = 0
  · right
    have h0 : P' ≠ 0 := by
      intro h0
      apply hP
      have h1 := (sumAlgEquiv R _ A).injective (h0.trans (map_zero _).symm)
      exact rename_injective _ (equivRangeComplSum f hf).injective (h1.trans (map_zero _).symm)
    obtain ⟨β, hβ⟩ := ne_zero_iff.mp h0
    exact ⟨β, hβ, h β⟩
  · left
    push Not at h
    obtain ⟨β, hβ⟩ := h
    have hM : map (aeval x : MvPolynomial A R →ₐ[R] F).toRingHom P' ≠ 0 := fun h0 => hβ (by
      have := congrArg (fun p => p.coeff β) h0
      simpa [coeff_map] using this)
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    refine hM (MvPolynomial.funext fun y => ?_)
    rw [map_zero, hP', eval_map_aeval_sumAlgEquiv, aeval_rename]
    exact imported_bound_spec _ fun k => by simp [split_range_apply_image]

private theorem ht_nonneg (x : ℚ) : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_aeval_le_of_quotientHeightBound {G G' : ℕ → ℕ} (hG : Lift G G') (hQ : QuotientHeightBound G) {γ : Type} [Fintype γ]
    {U : Finset γ} (c : γ → ℚ) {g : ℕ} (h : MvPolynomial U ℤ) (hh : Bounded2 g h) :
    ht (aeval (fun u : U => c u) h) ≤ G' g * (1 + ∑ k, ht (c k)) := by
  have h1 : Bounded2 g (1 : MvPolynomial γ ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have hq := hQ g ℚ γ c _ ⟨rename Subtype.val h, 1, small_rename_of_injective hh Subtype.val_injective, h1, by simp,
    by simp [aeval_rename]; rfl⟩
  refine hq.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hG.le (i := 1) (by simp) (by norm_num))) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => ht_nonneg _)

private theorem exit_or_reduce_of_nonzero_specialization (hCut3 : RegularSystemDerivativeElimination) {G G' : ℕ → ℕ} (hG : Lift G G') (hQ : QuotientHeightBound G) {W : GaussianRayAgreement}
    {g : ℕ} {τ : Type} [Fintype τ] {ω : τ → ℚ} {S : SumProductState (Fin W.s ⊕ τ)} {c : S.γ → ℚ} (hS : S.Size2 g)
    (hA : RationalPairAbove W ω S c) (H : MvPolynomial (S.U ⊕ S.T) ℤ) (hHBounded3 : Bounded2 g H)
    (hAevalZero23 : aeval (S.restrictedCoordinates c (Sum.elim (W.z.val ∘ W.T) ω)) H = 0)
    (hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T ℚ) H ≠ 0) :
    W.ExceptionalOrSmallAuxPolynomial g (G' g * (1 + ∑ k, ht (c k))) ∨ ∃ (S' : SumProductState (Fin W.s ⊕ τ)) (c' : S'.γ → ℚ), S'.Size2 (G' g) ∧
      RationalPairAbove W ω S' c' ∧ (∀ k', ∃ k, c' k' = c k) ∧ S'.T.card < S.T.card := by
  classical
  obtain ⟨hUSub8, hX, e, he⟩ := hA
  set μ := aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T ℚ) H with hMuDef
  have hIndexWeightEq : μ.totalDegree ≤ g := (totalDegree_aeval_le_of_linear _ (fun i => by
    rcases i with a | b
    · simp
    · simp [totalDegree_X]) H).trans hHBounded3.1
  rcases exists_extension_or_vanishing_coeff (fun i => (⟨.inl i, hX i⟩ : S.T)) (fun i i' h => Sum.inl_injective (congrArg Subtype.val h))
    μ hμ (W.z.val ∘ W.T) with ⟨y, hy, hyMu⟩ | ⟨β, hBetaNe11, hβ⟩
  · right
    have hyAgree : ∀ u : S.T, (u : Fin W.s ⊕ τ) ∈ Finset.univ.image Sum.inl → y u = Sum.elim (W.z.val ∘ W.T) ω u := by
      intro u hu
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hu
      obtain rfl : u = ⟨.inl i, hX i⟩ := Subtype.ext hi.symm
      exact hy i
    obtain ⟨l, j, hj, hl, hE⟩ := hCut3 (Fin W.s ⊕ τ) ℚ ℚ S.T (Finset.univ.image Sum.inl)
      (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) (Sum.elim (W.z.val ∘ W.T) ω) μ hUSub8.2
      ⟨y, hyAgree, hyMu⟩ (by rw [hMuDef, aeval_partialEval_eq_aeval_sumElim]; exact hAevalZero23)
    have hl' : l.length ≤ g := hl.trans hIndexWeightEq
    have hgLe9 : g ≤ G^[1] g := hG.1.le_growth_iterate 1 g
    refine ⟨SumProductState.mk S.γ S.U S.H (S.T.erase j) (Function.update S.R j (rename (Sum.map Subtype.val Subtype.val)
        (l.foldr (fun i Q => pderiv (Sum.inr i) Q) H))), c, ⟨?_, ?_, ?_⟩, ⟨⟨hUSub8.1, ?_⟩, fun i => ?_, e, he⟩,
      fun j' => ⟨j', rfl⟩, Finset.card_erase_lt_of_mem j.2⟩
    · exact hS.1.trans (hG.le hgLe9 (by norm_num))
    · exact fun i => small_mono14 (hS.2.1 i) (hG.le hgLe9 (by norm_num))
    · intro i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        have hd := small_iterated_pderiv hHBounded3 (l.map Sum.inr)
        rw [List.foldr_map, List.length_map] at hd
        refine small_mono14 (small_rename_of_injective hd ?_) (two_pow_mul_le_of_lift hG hl' hgLe9 (by norm_num))
        exact Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
      · simp only [Function.update_of_ne hi]
        exact small_mono14 (hS.2.2 i) (hG.le hgLe9 (by norm_num))
    · have hFunEq13 : (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (Function.update S.R j
          (rename (Sum.map Subtype.val Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) H)) i) :
            MvPolynomial (Fin W.s ⊕ τ) ℚ)) = Function.update (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) j
              (rename Subtype.val (l.foldr (fun i P => pderiv i P) μ)) := by
        funext i
        by_cases hi : i = j
        · subst hi
          simp only [Function.update_self]
          rw [partialEval_rename_sumMap, specialize_iterated_pderiv]
        · simp only [Function.update_of_ne hi]
      exact hFunEq13 ▸ hE
    · refine Finset.mem_erase.mpr ⟨fun h => hj ?_, hX i⟩
      rw [← h]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · left
    right
    obtain ⟨hd, hc⟩ := split_coeff_degree_and_coeff _ (fun i i' h => Sum.inl_injective (congrArg Subtype.val h)) μ β
    refine ⟨_, hBetaNe11, hd.trans hIndexWeightEq, fun α => ?_, by rw [← coe_aeval_eq_eval]; exact hβ⟩
    obtain ⟨m, hm⟩ := hc α
    rw [hm, hMuDef, ← map_sum_alg_equiv_eq_specialize, coeff_map]
    exact ht_aeval_le_of_quotientHeightBound hG hQ c _ (small_coeff_sumAlgEquiv (small_rename_of_injective hHBounded3 Sum.swap_leftInverse.injective) m)

private theorem exit_or_reduce_of_zero_specialization (hCut3 : RegularSystemDerivativeElimination) {G G' : ℕ → ℕ} (hG : Lift G G') {W : GaussianRayAgreement} {g : ℕ} {τ : Type}
    [Fintype τ] {ω : τ → ℚ} {S : SumProductState (Fin W.s ⊕ τ)} {c : S.γ → ℚ} (hS : S.Size2 g) (hA : RationalPairAbove W ω S c)
    (H : MvPolynomial (S.U ⊕ S.T) ℤ) (hHNe11 : H ≠ 0) (hHBounded3 : Bounded2 g H)
    (hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T ℚ) H = 0) :
    W.ExceptionalOrSmallAuxPolynomial g (G' g * (1 + ∑ k, ht (c k))) ∨ ∃ (S' : SumProductState (Fin W.s ⊕ τ)) (c' : S'.γ → ℚ), S'.Size2 (G' g) ∧
      RationalPairAbove W ω S' c' ∧ (∀ k', ∃ k, c' k' = c k) ∧ S'.T = S.T ∧ S'.U.card < S.U.card := by
  classical
  obtain ⟨hUSub8, hX, e, he⟩ := hA
  have hSwapNe : sumAlgEquiv ℤ S.T S.U (rename Sum.swap H) ≠ 0 := by
    have h1 := (rename_injective (R := ℤ) _ Sum.swap_leftInverse.injective).ne hHNe11
    rw [map_zero] at h1
    exact fun h => h1 ((sumAlgEquiv ℤ S.T S.U).injective (h.trans (map_zero _).symm))
  obtain ⟨α, hα⟩ := ne_zero_iff.mp hSwapNe
  set h := (sumAlgEquiv ℤ S.T S.U (rename Sum.swap H)).coeff α with hExpansion
  have hBounded : Small2 2 g h :=
    small_coeff_sumAlgEquiv (small_rename_of_injective hHBounded3 Sum.swap_leftInverse.injective) α
  have hEvalZero : aeval (fun u : S.U => c u) h = 0 := by
    have := congrArg (fun p => p.coeff α) (map_sum_alg_equiv_eq_specialize (fun u : S.U => c u) H)
    rw [coeff_map, hμ] at this
    simpa using this
  have hinj : Function.Injective fun k => (⟨e k, (he k).1⟩ : S.U) := fun k k' h =>
    e.injective (congrArg Subtype.val h)
  rcases exists_extension_or_vanishing_coeff _ hinj h hα fun k => W.z.val (W.c (W.j k)) with ⟨y, hy, hyh⟩ | ⟨β, hBetaNe11, hβ⟩
  · right
    have hyAgree : ∀ u : S.U, (u : S.γ) ∈ Finset.univ.image e → y u = c u := by
      intro u hu
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hu
      obtain rfl : u = ⟨e k, (he k).1⟩ := Subtype.ext hk.symm
      exact (hy k).trans (he k).2.symm
    obtain ⟨l, j, hj, hl, hE⟩ := hCut3 S.γ ℤ ℚ S.U (Finset.univ.image e) S.H c h hUSub8.1 ⟨y, hyAgree, hyh⟩ hEvalZero
    have hgLe9 : g ≤ G^[1] g := hG.1.le_growth_iterate 1 g
    refine ⟨SumProductState.mk S.γ (S.U.erase j) (Function.update S.H j (rename Subtype.val (l.foldr (fun i P => pderiv i P) h)))
      S.T S.R, c, ⟨?_, ?_, ?_⟩, ⟨⟨hE, hUSub8.2⟩, hX, e, fun k => ⟨Finset.mem_erase.mpr ⟨fun hk => hj ?_, (he k).1⟩,
        (he k).2⟩⟩, fun j' => ⟨j', rfl⟩, rfl, Finset.card_erase_lt_of_mem j.2⟩
    · exact hS.1.trans (hG.le hgLe9 (by norm_num))
    · intro i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        exact small_mono14 (small_rename_of_injective (small_iterated_pderiv hBounded l) Subtype.val_injective)
          (two_pow_mul_le_of_lift hG (hl.trans hBounded.1) hgLe9 (by norm_num))
      · simp only [Function.update_of_ne hi]
        exact small_mono14 (hS.2.1 i) (hG.le hgLe9 (by norm_num))
    · exact fun i => small_mono14 (hS.2.2 i) (hG.le hgLe9 (by norm_num))
    · rw [← hk]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  · left
    left
    refine ⟨rename Sum.inl _, fun h0 => hBetaNe11 (rename_injective _ Sum.inl_injective (h0.trans (map_zero _).symm)),
      small_rename_of_injective (small_coeff_sumAlgEquiv (small_rename_of_injective hBounded (equivRangeComplSum _ hinj).injective) β) Sum.inl_injective, ?_⟩
    rw [aeval_rename]
    exact hβ

private theorem exit_or_reduce_of_rational_relation (hCut3 : RegularSystemDerivativeElimination) {G G' : ℕ → ℕ} (hG : Lift G G') {W : GaussianRayAgreement} {g : ℕ} {τ : Type}
    [Fintype τ] {ω : τ → ℚ} {S : SumProductState (Fin W.s ⊕ τ)} {c : S.γ → ℚ} (hσ : W.s + card τ ≤ g) (hS : S.Size2 g)
    (hA : RationalPairAbove W ω S c) (r : ℝ) (P : MvPolynomial S.T ℚ) (hP0 : P ≠ 0) (hDegLe92 : P.totalDegree ≤ g)
    (hCoeffHt3 : ∀ α, ht (P.coeff α) ≤ r) (hEvalZero81 : eval (fun i : S.T => Sum.elim (W.z.val ∘ W.T) ω i) P = 0) :
    W.ExceptionalOrSmallAuxPolynomial g r ∨ ∃ (S' : SumProductState (Fin W.s ⊕ τ)) (c' : S'.γ → ℚ), S'.Size2 (G' g) ∧ RationalPairAbove W ω S' c' ∧
      (∀ k', (∃ k, c' k' = c k) ∨ ht (c' k') ≤ r) ∧ S'.T.card < S.T.card := by
  classical
  obtain ⟨hUSub8, hX, e, he⟩ := hA
  rcases exists_extension_or_vanishing_coeff (fun i => (⟨.inl i, hX i⟩ : S.T)) (fun i i' h => Sum.inl_injective (congrArg Subtype.val h))
    P hP0 (W.z.val ∘ W.T) with ⟨y, hy, hyRoot3⟩ | ⟨β, hBetaNe11, hβ⟩
  swap
  · left
    right
    obtain ⟨hd, hc⟩ := split_coeff_degree_and_coeff _ (fun i i' h => Sum.inl_injective (congrArg Subtype.val h)) P β
    refine ⟨_, hBetaNe11, hd.trans hDegLe92, fun α => ?_, by rw [← coe_aeval_eq_eval]; exact hβ⟩
    obtain ⟨m, hm⟩ := hc α
    rw [hm]
    exact hCoeffHt3 m
  right
  have hyAgree : ∀ u : S.T, (u : Fin W.s ⊕ τ) ∈ Finset.univ.image Sum.inl → y u = Sum.elim (W.z.val ∘ W.T) ω u := by
    intro u hu
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hu
    obtain rfl : u = ⟨.inl i, hX i⟩ := Subtype.ext hi.symm
    exact hy i
  have hCardLe : S.T.card ≤ g := (Finset.card_le_univ _).trans (by simpa [Fintype.card_sum] using hσ)
  let E := S.T → Fin (g + 1)
  let dec : E → S.T →₀ ℕ := fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)
  let code : (S.T →₀ ℕ) → E := fun m i => ⟨min (m i) g, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hdc : ∀ m ∈ P.support, dec (code m) = m := fun m hm => by
    ext i
    simp only [dec, code, Finsupp.coe_equivFunOnFinite_symm]
    exact min_eq_left ((exponent_le_sum m i).trans ((le_totalDegree hm).trans hDegLe92))
  let d : E → ℚ := fun e => P.coeff (dec e)
  let genericPoly : MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ :=
    ∑ m ∈ P.support, X (Sum.inl (Sum.inr (code m))) * rename Sum.inr (monomial m 1)
  have hSpecialize : aeval (Sum.elim (fun a => C (Sum.elim c d a)) X : (S.γ ⊕ E) ⊕ S.T → MvPolynomial S.T ℚ) genericPoly = P := by
    conv_rhs => rw [P.as_sum]
    simp only [genericPoly, map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, aeval_rename]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [d, hdc m hm]
    simp [monomial_eq]
  have hCardE : Fintype.card E ≤ G^[2] g := by
    have h1 : Fintype.card E = (g + 1) ^ S.T.card := by simp [E]
    rw [h1]
    refine (Nat.pow_le_pow_right (Nat.succ_pos g) hCardLe).trans ?_
    exact hG.1.twice_pow_le (hG.1.add_le_iterate 1 g) (hG.1.le_growth_iterate 1 g)
  have hb₀ : Fintype.card E + (g + 1) ≤ G^[3] g :=
    hG.1.val_add_le hCardE (hG.1.up (hG.1.add_le_iterate 1 g) (by norm_num))
  have hGenericBounded : Small2 2 (Fintype.card E + (g + 1)) genericPoly := by
    constructor
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
      refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_rename_le (Sum.inr : S.T → (S.γ ⊕ E) ⊕ S.T) (monomial m (1 : ℤ))).trans
        ((ArithmeticCore.UniformSelection.PolyNorms.total_degree_monomial_le2 m 1).trans ((le_totalDegree hm).trans hDegLe92))
      rw [totalDegree_X]
      omega
    · refine (coeff_l1_norm_sum_le _ _).trans ?_
      have hTermBound : ∀ m : S.T →₀ ℕ, coeffNatAbsSum5 (X (Sum.inl (Sum.inr (code m))) * rename Sum.inr (monomial m 1) :
          MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ) ≤ 1 := fun m => by
        refine (coeff_l1_norm_mul_le _ _).trans ?_
        rw [rename_monomial, coeff_l1_norm_monomial]
        have : coeffNatAbsSum5 (X (Sum.inl (Sum.inr (code m))) : MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ) = 1 :=
          coeff_l1_norm_monomial _ 1
        rw [this]; rfl
      refine (Finset.sum_le_sum fun m _ => hTermBound m).trans ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hcard : P.support.card ≤ Fintype.card E := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card_of_injOn code (fun m _ => Finset.mem_univ _)
          fun m hm m' hm' h => by rw [← hdc m hm, ← hdc m' hm']; exact congrArg dec h
      exact hcard.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  obtain ⟨l, j, hj, hl, hE⟩ := hCut3 (Fin W.s ⊕ τ) ℚ ℚ S.T (Finset.univ.image Sum.inl)
    (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) (Sum.elim (W.z.val ∘ W.T) ω) P hUSub8.2
    ⟨y, hyAgree, hyRoot3⟩ (by rw [← coe_aeval_eq_eval] at hEvalZero81; exact hEvalZero81)
  have hgLe9 : g ≤ G^[1] g := hG.1.le_growth_iterate 1 g
  refine ⟨SumProductState.mk (S.γ ⊕ E) (S.U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (S.H j)) 0) (S.T.erase j)
    (Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
      (rename (Sum.map id Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) genericPoly))), Sum.elim c d,
    ⟨?_, ?_, ?_⟩, ⟨⟨regular_system_add_free_variables hUSub8.1 d, ?_⟩, fun i => ?_, e.trans Function.Embedding.inl,
      fun k => ⟨Finset.inl_mem_disjSum.mpr (he k).1, (he k).2⟩⟩, ?_, Finset.card_erase_lt_of_mem j.2⟩
  · rw [Fintype.card_sum]
    exact hG.le (hG.1.val_add_le (hS.1.trans (hG.1.le_growth_iterate 2 g)) hCardE) (by norm_num)
  · intro i
    rcases i with i | e
    · exact small_mono14 (small_rename_of_injective (hS.2.1 i) Sum.inl_injective) (hG.le hgLe9 (by norm_num))
    · simp [Bounded2]
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      have hd := small_iterated_pderiv hGenericBounded (l.map Sum.inr)
      rw [List.foldr_map, List.length_map] at hd
      refine small_mono14 (small_rename_of_injective hd (Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩))
        (two_pow_mul_le_of_lift hG (hl.trans (hDegLe92.trans (by omega))) hb₀ (by norm_num))
    · simp only [Function.update_of_ne hi]
      exact small_mono14 (small_rename_of_injective (hS.2.2 i) (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩))
        (hG.le hgLe9 (by norm_num))
  · have hFunEq13 : (fun i => (aeval (Sum.elim (fun j => C (Sum.elim c d j)) X) (Function.update
        (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
          (rename (Sum.map id Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) genericPoly)) i) :
            MvPolynomial (Fin W.s ⊕ τ) ℚ)) =
        Function.update (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) j
          (rename Subtype.val (l.foldr (fun i P => pderiv i P) P)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        rw [partialEval_rename_sumMap]
        simp only [id_eq]
        rw [specialize_iterated_pderiv, hSpecialize]
      · simp only [Function.update_of_ne hi]
        rw [partialEval_rename_sumMap]
        simp
    exact hFunEq13 ▸ hE
  · refine Finset.mem_erase.mpr ⟨fun h => hj ?_, hX i⟩
    rw [← h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · intro j'
    rcases j' with a | e
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr (hCoeffHt3 _)

theorem pair_reduction_of_variable_elimination : SumProductReductionFromElimination := by
  intro hCut3 G G' hG hQ W g τ _ ω S c hσ hS hA
  classical
  refine ⟨fun ⟨H, hHNe11, hHBounded3, hAevalZero23⟩ => ?_, fun r ⟨P, hP0, hDegLe92, hCoeffHt3, hEvalZero81⟩ =>
    exit_or_reduce_of_rational_relation hCut3 hG hσ hS hA r P hP0 hDegLe92 hCoeffHt3 hEvalZero81⟩
  by_cases hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T ℚ) H = 0
  · rcases exit_or_reduce_of_zero_specialization hCut3 hG hS hA H hHNe11 hHBounded3 hμ with h | ⟨S', c', h1, h2, h3, h4, h5⟩
    · exact Or.inl h
    · exact Or.inr ⟨S', c', h1, h2, h3, Or.inr ⟨h4, h5⟩⟩
  · rcases exit_or_reduce_of_nonzero_specialization hCut3 hG hQ hS hA H hHBounded3 hAevalZero23 hμ with h | ⟨S', c', h1, h2, h3, h4⟩
    · exact Or.inl h
    · exact Or.inr ⟨S', c', h1, h2, h3, Or.inl h4⟩

end ArithmeticCore.V.Main7.SubstMap
