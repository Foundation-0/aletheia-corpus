/- Reading edition
Uses polynomial differentiation and specialization to reduce either free coordinate set of
a sum-product state while controlling size and auxiliary coefficient heights.
-/

module
public import P.Vojta.Q.QuantitativeDescentImplications
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.QuantitativeMatrixDescent
open StatementData NumberField MvPolynomial Module
open ArithmeticCore.UniformSelection.PolyNorms (Small2 small_poly_closure coeffNatAbsSum5 coeff_l1_norm_sum_le coeff_l1_norm_mul_le coeff_l1_norm_monomial exponent_le_sum)

private theorem small_mono16 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Small2 2 a P) (hab : a ≤ b) :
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

private theorem small_coeff_sum_alg_equiv {α β : Type} {b : ℕ} {P : MvPolynomial (α ⊕ β) ℤ} (hP : Small2 2 b P)
    (m : α →₀ ℕ) : Small2 2 b ((sumAlgEquiv ℤ α β P).coeff m) := by
  classical
  have hc : ∀ n, ((sumAlgEquiv ℤ α β P).coeff m).coeff n = P.coeff (m.sumElim n) := fun n =>
    coeff_coeff_sumAlgEquiv_apply_apply_apply ℤ α β P m n
  have hinj : Function.Injective fun n : β →₀ ℕ => m.sumElim n := fun n n' h => by
    ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
  have hSumLe : ∀ n : β →₀ ℕ, (n.sum fun _ e => e) ≤ (m.sumElim n).sum fun _ e => e := fun n => by
    rw [Finsupp.sumElim_eq_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_left _ _
  refine ⟨Finset.sup_le fun n hn => ?_, ?_⟩
  · have hn' : m.sumElim n ∈ P.support := by rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn
    exact (hSumLe n).trans ((le_totalDegree hn').trans hP.1)
  · refine le_trans ?_ hP.2
    unfold coeffNatAbsSum5
    rw [Finset.sum_congr rfl fun n _ => by rw [hc n]]
    rw [← Finset.sum_image (f := fun x => (P.coeff x).natAbs) fun x _ y _ hxy => hinj hxy]
    refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun n hn => ?_)
    rw [MvPolynomial.mem_support_iff, ← hc]; exact MvPolynomial.mem_support_iff.mp hn

private theorem two_pow_mul_le_lift_of_le_iterate {G G' : ℕ → ℕ} (hG : Lift G G') {g k b i : ℕ} (hk : k ≤ b) (hb : b ≤ G^[i] g)
    (hi : i ≤ 96) : 2 ^ k * b ≤ G' g := by
  have h1 : 2 ^ k ≤ G^[i + 1] g := (Nat.pow_le_pow_right (by norm_num) hk).trans (hG.1.two_pow_le_growth hb)
  have h2 : b ≤ G^[i + 1] g := hG.1.up hb (Nat.le_succ i)
  exact hG.le (hG.1.val_prod_le_add h1 h2) (by omega)

private theorem aeval_pderiv_inr {α β F : Type} [CommRing F] (c : α → F) (i : β) (P : MvPolynomial (α ⊕ β) ℤ) :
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

private theorem aeval_iterated_pderiv_inr {α β F : Type} [CommRing F] (c : α → F) (l : List β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) P) =
      l.foldr (fun i Q => pderiv i Q) (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.foldr]; rw [aeval_pderiv_inr, ih]

private theorem aeval_sum_elim_c_x_rename_sum_map {α α' β β' F : Type} [CommRing F] (c : α' → F) (f : α → α') (g : β → β')
    (Q : MvPolynomial (α ⊕ β) ℤ) :
    aeval (Sum.elim (fun a => C (c a)) X : α' ⊕ β' → MvPolynomial β' F) (rename (Sum.map f g) Q) =
      rename g (aeval (Sum.elim (fun a => C (c (f a))) X : α ⊕ β → MvPolynomial β F) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => rcases v with a | b <;> simp [hp]

private theorem aeval_aeval_sum_elim_c_x {α β F : Type} [Field F] (c : α → F) (t : β → F) (Q : MvPolynomial (α ⊕ β) ℤ) :
    aeval t (aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) Q) = aeval (Sum.elim c t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, aeval_X]; rcases v with a | b <;> simp

private theorem map_aeval_sum_alg_equiv_rename_swap {α β F : Type} [CommRing F] (c : α → F) (P : MvPolynomial (α ⊕ β) ℤ) :
    map (aeval c : MvPolynomial α ℤ →ₐ[ℤ] F).toRingHom (sumAlgEquiv ℤ β α (rename Sum.swap P)) =
      aeval (Sum.elim (fun a => C (c a)) X : α ⊕ β → MvPolynomial β F) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, aeval_X]; rcases v with a | b <;> simp

private theorem total_degree_aeval_le_of_degree_le_one5 {α β F : Type} [CommRing F] (f : α → MvPolynomial β F)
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

private theorem reduce_T_of_specialization_ne_zero (hCut3 : CutOutInWeight2) {G G' : ℕ → ℕ} (hG : Lift G G') {g : ℕ} {σ F : Type} [Fintype σ]
    [DecidableEq σ] [Field F] [CharZero F] {S : SumProductState σ} {c : S.γ → F} {t : σ → F} (hS : S.Size2 g)
    (hConductor4 : S.FieldInequalityAt c t) (H : MvPolynomial (S.U ⊕ S.T) ℤ) (hBounded41 : Bounded2 g H) (hEvalH7 : aeval (S.restrictedCoordinates c t) H = 0)
    (hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H ≠ 0) :
    ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G' g) ∧ S'.FieldInequalityAt c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      S'.T.card < S.T.card := by
  set μ := aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H with hMuDef
  obtain ⟨l, j, hl, hE⟩ := hCut3 σ F F S.T (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) t μ hConductor4.2
    (by rw [Algebra.algebraMap_self, map_id]; exact hμ) (by rw [hMuDef, aeval_aeval_sum_elim_c_x]; exact hEvalH7)
  have hl' : l.length ≤ g := hl.trans ((total_degree_aeval_le_of_degree_le_one5 _ (fun i => by
    rcases i with a | b
    · simp
    · simp [totalDegree_X]) H).trans hBounded41.1)
  have hgLe9 : g ≤ G^[1] g := hG.1.le_growth_iterate 1 g
  refine ⟨SumProductState.mk S.γ S.U S.H (S.T.erase j) (Function.update S.R j (rename (Sum.map Subtype.val Subtype.val)
      (l.foldr (fun i Q => pderiv (Sum.inr i) Q) H))), c, ⟨?_, ?_, ?_⟩, ⟨hConductor4.1, ?_⟩, fun j' => ⟨j', rfl⟩,
    Finset.card_erase_lt_of_mem j.2⟩
  · exact hS.1.trans (hG.le hgLe9 (by norm_num))
  · exact fun i => small_mono16 (hS.2.1 i) (hG.le hgLe9 (by norm_num))
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      have hd := small_iterated_pderiv hBounded41 (l.map Sum.inr)
      rw [List.foldr_map, List.length_map] at hd
      refine small_mono16 (small_rename_of_injective hd ?_) (two_pow_mul_le_lift_of_le_iterate hG hl' hgLe9 (by norm_num))
      exact Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
    · simp only [Function.update_of_ne hi]
      exact small_mono16 (hS.2.2 i) (hG.le hgLe9 (by norm_num))
  · have hFunEq13 : (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (Function.update S.R j
        (rename (Sum.map Subtype.val Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) H)) i) :
          MvPolynomial σ F)) = Function.update (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) j
            (rename Subtype.val (l.foldr (fun i P => pderiv i P) μ)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        rw [aeval_sum_elim_c_x_rename_sum_map, aeval_iterated_pderiv_inr]
      · simp only [Function.update_of_ne hi]
    exact hFunEq13 ▸ hE

private theorem reduce_U_of_specialization_eq_zero (hCut3 : CutOutInWeight2) {G G' : ℕ → ℕ} (hG : Lift G G') {g : ℕ} {σ F : Type} [Fintype σ]
    [Field F] [CharZero F] {S : SumProductState σ} {c : S.γ → F} {t : σ → F} (hS : S.Size2 g) (hConductor4 : S.FieldInequalityAt c t)
    (H : MvPolynomial (S.U ⊕ S.T) ℤ) (hHNe17 : H ≠ 0) (hBounded41 : Bounded2 g H)
    (hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H = 0) :
    ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G' g) ∧ S'.FieldInequalityAt c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      S'.T = S.T ∧ S'.U.card < S.U.card := by
  classical
  have hSwapNe : sumAlgEquiv ℤ S.T S.U (rename Sum.swap H) ≠ 0 := by
    have h1 := (rename_injective (R := ℤ) _ Sum.swap_leftInverse.injective).ne hHNe17
    rw [map_zero] at h1
    exact fun h => h1 ((sumAlgEquiv ℤ S.T S.U).injective (h.trans (map_zero _).symm))
  obtain ⟨α, hα⟩ := ne_zero_iff.mp hSwapNe
  set h := (sumAlgEquiv ℤ S.T S.U (rename Sum.swap H)).coeff α with hExpansion
  have hBounded : Small2 2 g h :=
    small_coeff_sum_alg_equiv (small_rename_of_injective hBounded41 Sum.swap_leftInverse.injective) α
  have hEvalZero : aeval (fun u : S.U => c u) h = 0 := by
    have := congrArg (fun p => p.coeff α) (map_aeval_sum_alg_equiv_rename_swap (fun u : S.U => c u) H)
    rw [coeff_map, hμ] at this
    simpa using this
  obtain ⟨l, j, hl, hE⟩ := hCut3 S.γ ℤ F S.U S.H c h hConductor4.1
    (fun h0 => hα ((map_injective _ (RingHom.injective_int (algebraMap ℤ F))) (h0.trans (map_zero _).symm)))
    hEvalZero
  have hgLe9 : g ≤ G^[1] g := hG.1.le_growth_iterate 1 g
  refine ⟨SumProductState.mk S.γ (S.U.erase j) (Function.update S.H j (rename Subtype.val (l.foldr (fun i P => pderiv i P) h)))
    S.T S.R, c, ⟨?_, ?_, ?_⟩, ⟨hE, hConductor4.2⟩, fun j' => ⟨j', rfl⟩, rfl, Finset.card_erase_lt_of_mem j.2⟩
  · exact hS.1.trans (hG.le hgLe9 (by norm_num))
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      exact small_mono16 (small_rename_of_injective (small_iterated_pderiv hBounded l) Subtype.val_injective)
        (two_pow_mul_le_lift_of_le_iterate hG (hl.trans hBounded.1) hgLe9 (by norm_num))
    · simp only [Function.update_of_ne hi]
      exact small_mono16 (hS.2.1 i) (hG.le hgLe9 (by norm_num))
  · exact fun i => small_mono16 (hS.2.2 i) (hG.le hgLe9 (by norm_num))

private theorem is_regular_system_at_disj_sum_univ {γ E F : Type} [Fintype γ] [Fintype E] [Field F] {U : Finset γ}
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

private theorem reduce_T_of_bounded_height_relation (hCut3 : CutOutInWeight2) {G G' : ℕ → ℕ} (hG : Lift G G') {g : ℕ} {σ F : Type} [Fintype σ]
    [DecidableEq σ] [Field F] [NumberField F] {S : SumProductState σ} {c : S.γ → F} {t : σ → F} (hσ : Fintype.card σ ≤ g)
    (hS : S.Size2 g) (hConductor4 : S.FieldInequalityAt c t) (r : ℝ) (P : MvPolynomial S.T F) (hP0 : P ≠ 0) (hTotalDegLe6 : P.totalDegree ≤ g)
    (hCoeffHeight16 : ∀ α, ht (P.coeff α) ≤ r) (hEvalP2 : eval (fun i : S.T => t i) P = 0) :
    ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G' g) ∧ S'.FieldInequalityAt c' t ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧
      S'.T.card < S.T.card := by
  classical
  let E := S.T → Fin (g + 1)
  let dec : E → S.T →₀ ℕ := fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)
  let code : (S.T →₀ ℕ) → E := fun m i => ⟨min (m i) g, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hdc : ∀ m ∈ P.support, dec (code m) = m := fun m hm => by
    ext i
    simp only [dec, code, Finsupp.coe_equivFunOnFinite_symm]
    exact min_eq_left ((exponent_le_sum m i).trans ((le_totalDegree hm).trans hTotalDegLe6))
  let d : E → F := fun e => P.coeff (dec e)
  let genericPoly : MvPolynomial ((S.γ ⊕ E) ⊕ S.T) ℤ :=
    ∑ m ∈ P.support, X (Sum.inl (Sum.inr (code m))) * rename Sum.inr (monomial m 1)
  have hAevalEq : aeval (Sum.elim (fun a => C (Sum.elim c d a)) X : (S.γ ⊕ E) ⊕ S.T → MvPolynomial S.T F) genericPoly = P := by
    conv_rhs => rw [P.as_sum]
    simp only [genericPoly, map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, aeval_rename]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [d, hdc m hm]
    simp [monomial_eq]
  have hCardE : Fintype.card E ≤ G^[2] g := by
    have h1 : Fintype.card E = (g + 1) ^ S.T.card := by simp [E]
    rw [h1]
    refine (Nat.pow_le_pow_right (Nat.succ_pos g) ((Finset.card_le_univ _).trans hσ)).trans ?_
    exact hG.1.twice_pow_le (hG.1.add_le_iterate 1 g) (hG.1.le_growth_iterate 1 g)
  have hb₀ : Fintype.card E + (g + 1) ≤ G^[3] g :=
    hG.1.val_add_le hCardE (hG.1.up (hG.1.add_le_iterate 1 g) (by norm_num))
  have hGenericBounded : Small2 2 (Fintype.card E + (g + 1)) genericPoly := by
    constructor
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
      refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_rename_le (Sum.inr : S.T → (S.γ ⊕ E) ⊕ S.T) (monomial m (1 : ℤ))).trans
        ((ArithmeticCore.UniformSelection.PolyNorms.total_degree_monomial_le2 m 1).trans ((le_totalDegree hm).trans hTotalDegLe6))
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
  obtain ⟨l, j, hl, hE⟩ := hCut3 σ F F S.T (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) t P hConductor4.2
    (by rw [Algebra.algebraMap_self, map_id]; exact hP0) (by rw [← coe_aeval_eq_eval] at hEvalP2; exact hEvalP2)
  have hgLe9 : g ≤ G^[1] g := hG.1.le_growth_iterate 1 g
  refine ⟨SumProductState.mk (S.γ ⊕ E) (S.U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (S.H j)) 0) (S.T.erase j)
    (Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
      (rename (Sum.map id Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) genericPoly))), Sum.elim c d,
    ⟨?_, ?_, ?_⟩, ⟨is_regular_system_at_disj_sum_univ hConductor4.1 d, ?_⟩, ?_, Finset.card_erase_lt_of_mem j.2⟩
  · rw [Fintype.card_sum]
    exact hG.le (hG.1.val_add_le (hS.1.trans (hG.1.le_growth_iterate 2 g)) hCardE) (by norm_num)
  · intro i
    rcases i with i | e
    · exact small_mono16 (small_rename_of_injective (hS.2.1 i) Sum.inl_injective) (hG.le hgLe9 (by norm_num))
    · simp [Bounded2]
  · intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self]
      have hd := small_iterated_pderiv hGenericBounded (l.map Sum.inr)
      rw [List.foldr_map, List.length_map] at hd
      refine small_mono16 (small_rename_of_injective hd (Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩))
        (two_pow_mul_le_lift_of_le_iterate hG (hl.trans (hTotalDegLe6.trans (by omega))) hb₀ (by norm_num))
    · simp only [Function.update_of_ne hi]
      exact small_mono16 (small_rename_of_injective (hS.2.2 i) (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩))
        (hG.le hgLe9 (by norm_num))
  · have hFunEq13 : (fun i => (aeval (Sum.elim (fun j => C (Sum.elim c d j)) X) (Function.update
        (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
          (rename (Sum.map id Subtype.val) (l.foldr (fun i Q => pderiv (Sum.inr i) Q) genericPoly)) i) : MvPolynomial σ F)) =
        Function.update (fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i)) j
          (rename Subtype.val (l.foldr (fun i P => pderiv i P) P)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        rw [aeval_sum_elim_c_x_rename_sum_map]
        simp only [id_eq]
        rw [aeval_iterated_pderiv_inr, hAevalEq]
      · simp only [Function.update_of_ne hi]
        rw [aeval_sum_elim_c_x_rename_sum_map]
        simp
    exact hFunEq13 ▸ hE
  · intro j'
    rcases j' with a | e
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr (hCoeffHeight16 _)

theorem sum_product_descent_holds : StateReductionOfWeightCut := by
  intro hCut3 G G' hG g σ F _ _ _ S c t hσ hS hConductor4
  classical
  refine ⟨fun ⟨H, hHNe17, hBounded41, hEvalH7⟩ => ?_, fun r ⟨P, hP0, hTotalDegLe6, hCoeffHeight16, hEvalP2⟩ => reduce_T_of_bounded_height_relation hCut3 hG hσ hS hConductor4 r P hP0 hTotalDegLe6 hCoeffHeight16 hEvalP2⟩
  by_cases hμ : aeval (Sum.elim (fun a : S.U => C (c a)) X : S.U ⊕ S.T → MvPolynomial S.T F) H = 0
  · obtain ⟨S', c', h1, h2, h3, h4, h5⟩ := reduce_U_of_specialization_eq_zero hCut3 hG hS hConductor4 H hHNe17 hBounded41 hμ
    exact ⟨S', c', h1, h2, h3, Or.inr ⟨h4, h5⟩⟩
  · obtain ⟨S', c', h1, h2, h3, h4⟩ := reduce_T_of_specialization_ne_zero hCut3 hG hS hConductor4 H hBounded41 hEvalH7 hμ
    exact ⟨S', c', h1, h2, h3, Or.inl h4⟩

end ArithmeticCore.V.Vojta.QuantitativeMatrixDescent
