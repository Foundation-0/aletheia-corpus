/- Reading edition
Combines regularity, nonsingular row selection, quotient bounds and growth estimates to
establish the transfer statement for regular boxes.
-/

module
public import P.Arithmetic.T.TransferMasterGrowthBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open ArithmeticCore.V.Derivations2 (differenceChartEquations)
open Fintype (card)

namespace ColumnExchangeModelConstructionReduction

private theorem bounded_mono132 {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem eval_params_vars_eq_aeval3 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evaluationHom2 c x P = aeval (Sum.elim c x) P := by
  simp [evaluationHom2, aeval_def, algebraMap_int_eq]

private theorem aeval_subst_eq_eval_params_vars {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = evaluationHom2 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* ℚ) = evaluationHom2 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evaluationHom2]
    · rintro (k | l) <;> simp [evaluationHom2]
  exact RingHom.congr_fun h P

private theorem pderiv_subst {γ ι : Type} (c : γ → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (Sum.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : pderiv l (subst c (X i)) = subst c (pderiv (Sum.inr l) (X i : MvPolynomial (γ ⊕ ι) ℤ)) := by
      rcases i with k | m
      · simp [subst, pderiv_X]
      · by_cases h : m = l
        · subst h
          simp [subst, pderiv_X]
        · simp [subst, pderiv_X, h]
    simp only [subst] at hp hX ⊢
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX]

private theorem jacobian_det_ne_zero_of_regular_subst {σ γ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} (c : γ → ℚ) (e : Fin s ↪ σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (y : σ → ℚ) (h : IsRegularSystemAt (Finset.univ.map e) (fun i => subst c (R i)) y) :
    (Matrix.of fun i j => if i ∈ Finset.univ.map e then (if i = j then (1 : ℚ) else 0)
      else evaluationHom2 c y (pderiv (.inr j) (R i))).det ≠ 0 := by
  intro h0
  obtain ⟨v, hWitness, hMulVec⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hWitness
  apply h.2 v
  · intro l hl
    have hl' : ∃ a, e a = l := by simpa using hl
    have := congrFun hMulVec l
    simpa [Matrix.mulVec, dotProduct, hl'] using this
  · intro i hi
    have := congrFun hMulVec i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [pderiv_subst, aeval_subst_eq_eval_params_vars, mul_comm]

private theorem normalized_span_det_ne_zero {σ ι : Type} [Fintype σ] [DecidableEq σ] {s s' r' : ℕ} (ε : Fin s → σ)
    (x : σ ⊕ ι → ℚ) (hx : ∀ l, x l ≠ 0) (V : Matrix σ (σ ⊕ ι) ℚ) (A : Matrix (Fin s') (σ ⊕ ι) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ ι) ℚ) (span : σ → Fin s' ⊕ Fin r')
    (h : (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j)).det ≠ 0) :
    (Matrix.of fun i j => Sum.elim ((normalizedColumnExchange ε x V A ν).A (.inl i)) ((normalizedColumnExchange ε x V A ν).ν (.inl i))
      (span j)).det ≠ 0 := by
  have hM : (Matrix.of fun i j => Sum.elim ((normalizedColumnExchange ε x V A ν).A (.inl i)) ((normalizedColumnExchange ε x V A ν).ν (.inl i))
      (span j)) = Matrix.of fun i j => (x (.inl i))⁻¹ *
        Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j) := by
    ext i j
    simp only [Matrix.of_apply]
    rcases span j with a | b <;> simp [normalizedColumnExchange, div_eq_inv_mul]
  have hd := Matrix.det_mul_column (fun i => (x (.inl i))⁻¹)
    (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j))
  simp only [Matrix.of_apply] at hd
  rw [hM, hd]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)) h

private theorem box_coord_map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : GaussianRayData ι s s' r' S)
    (k : Incidence ι s s' r') : boxCoord (z.map f) k = f (boxCoord z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem map_eq_self_of_fix_box_coord {ι S : Type} {s s' r' : ℕ} (f : S → S) (z : GaussianRayData ι s s' r' S)
    (hf : ∀ k, f (boxCoord z k) = boxCoord z k) : z.map f = z := by
  cases z
  simp only [GaussianRayData.map, GaussianRayData.mk.injEq]
  exact ⟨funext fun l => hf (.inl l), funext fun l => funext fun a => hf (.inr (.inl (l, a))),
    funext fun l => funext fun a => hf (.inr (.inr (.inl (l, a)))),
    funext fun l => funext fun a => hf (.inr (.inr (.inr (l, a))))⟩

section GaussianRayAgreement
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : GaussianRayAgreement σ s s' r)

omit [Fintype σ] [DecidableEq σ] in
private theorem radial_eq_zero_or_one (i : ℕ) : κ.kindOneTerm i = 0 ∨ κ.kindOneTerm i = 1 := by
  unfold GaussianRayAgreement.kindOneTerm
  split_ifs <;> simp

omit [Fintype σ] in
private theorem rescaling_den_ne_zero_of_regular {W : ℕ} (z : GaussianRayData (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.Regular2 z W) (i : SystemVarIndex (σ ⊕ Fin r) r' r) : (κ.differenceQuotientData z i).2.1 ≠ 0 := by
  obtain ⟨-, hb, hp⟩ := hκ
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
    simp [GaussianRayAgreement.differenceQuotientData, hx, hb.ne_zero, (hp _).ne_zero]
  split_ifs <;> simp [(hp _).ne_zero]

private theorem auxiliary_num_den_ne_zero_of_regular {D W l' : ℕ} (z : GaussianRayData (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.Regular2 z W) : (κ.scaledQuotientTuple z D W l').1 ≠ 0 ∧ (κ.scaledQuotientTuple z D W l').2.1 ≠ 0 := by
  obtain ⟨-, -, hp⟩ := hκ
  simp [GaussianRayAgreement.scaledQuotientTuple, Finset.prod_ne_zero_iff, hx, (hp _).ne_zero]

omit [Fintype σ] in
private theorem rescaling_exponent_nat_abs_sum_le {W : ℕ} {S : Type} [CommRing S] (z : GaussianRayData (σ ⊕ Fin r) s s' r' S)
    (hL : κ.IsAdmissible12 W) (i : SystemVarIndex (σ ⊕ Fin r) r' r) :
    (κ.differenceQuotientData z i).2.2.1.natAbs + (κ.differenceQuotientData z i).2.2.2.natAbs ≤ W + 2 := by
  have he := hL.1
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;> simp only [GaussianRayAgreement.differenceQuotientData, GaussianRayAgreement.kindOneTerm] <;>
    (try have := he l) <;> (try split_ifs) <;> (try simp) <;> omega

private theorem auxiliary_exponent_nat_abs_sum_le {D W l' : ℕ} {S : Type} [CommRing S] (z : GaussianRayData (σ ⊕ Fin r) s s' r' S)
    (hL : κ.IsAdmissible12 W) (hD : D ≤ W) :
    (κ.scaledQuotientTuple z D W l').2.2.1.natAbs + (κ.scaledQuotientTuple z D W l').2.2.2.natAbs ≤ 4 * (W + 1) * (D + l' + (card σ + r) + 2) := by
  have hS : ∑ l, (κ.e l).natAbs ≤ (card σ + r) * W := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun l => (κ.e l).natAbs) W fun l _ => hL.1 l
    simpa [Fintype.card_sum] using this
  have hBoundLe : κ.kindShift D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
    unfold GaussianRayAgreement.kindShift
    generalize κ.kind = k
    fin_cases k <;> simp; omega
  have hMulLe : (card σ + r) * D ≤ (card σ + r) * W := Nat.mul_le_mul_left _ hD
  have h1 : (κ.scaledQuotientTuple z D W l').2.2.1.natAbs ≤ l' + κ.kindShift D W := by
    simp only [GaussianRayAgreement.scaledQuotientTuple]
    rcases radial_eq_zero_or_one κ (s + r) with h | h <;> rcases radial_eq_zero_or_one κ s with h' | h' <;> simp [h, h'] <;> omega
  have h2 : (κ.scaledQuotientTuple z D W l').2.2.2.natAbs = (card σ + r) * (D + 1) := by
    simp only [GaussianRayAgreement.scaledQuotientTuple, Int.natAbs_neg, Int.natAbs_natCast, Fintype.card_sum, Fintype.card_fin]
  rw [h2]
  nlinarith
end GaussianRayAgreement

private theorem card_adapted_rescaling_index_le2 {σ : Type} [Fintype σ] {r r' : ℕ} (hr' : r' ≤ card σ) :
    card (SystemVarIndex (σ ⊕ Fin r) r' r) ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [SystemVarIndex, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith

private theorem mul_add_le_of_middle_le_mul {K K' g : ℕ} {h S Λ Y : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hY : 0 ≤ Y) (hS : S ≤ g * Λ)
    (hK : K * (g + 1) ≤ K') : (K : ℝ) * (h + S + Y) ≤ K' * (h + Λ + Y) := by
  have hK' : (K : ℝ) * (g + 1) ≤ K' := by exact_mod_cast hK
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : h + S + Y ≤ (g + 1) * (h + Λ + Y) := by nlinarith
  calc (K : ℝ) * (h + S + Y) ≤ K * ((g + 1) * (h + Λ + Y)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
    _ = K * (g + 1) * (h + Λ + Y) := by ring
    _ ≤ K' * (h + Λ + Y) := mul_le_mul_of_nonneg_right hK' (by linarith)

private theorem forward_step_bounds_of_le_base_growth (hF : GrowthIterationProperties) {a : ℕ} {G G' : ℕ → ℕ} (hS : FourPointHypotheses.ForwardStep a G G') {g g₀ : ℕ}
    (h₀ : g₀ ≤ baseGrowth a g) : g₀ ≤ G' g ∧ G g₀ ≤ G' g ∧ G g₀ * (g + 1) ≤ G' g := by
  obtain ⟨hSMem, hSRest⟩ := hS
  obtain ⟨-, -, hFa⟩ := hF a
  obtain ⟨hmono, -, hsum, -⟩ := hFa G hSMem
  have h1 : g₀ ≤ G^[1] g := h₀.trans (hSMem.2 g)
  have h2 : G g₀ ≤ G^[2] g := (hsum 1 g g₀ g₀ h1 h1).2
  have hg : g ≤ G^[2] g := hmono 0 2 g g (by norm_num) le_rfl
  have h3 := (hsum 2 g (G g₀) g h2 hg).1
  have hto : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi => (hmono i 9 g g hi le_rfl).trans (hSRest g)
  refine ⟨h1.trans (hto 1 (by norm_num)), h2.trans (hto 2 (by norm_num)), ?_⟩
  refine le_trans ?_ (h3.trans (hto 3 (by norm_num)))
  nlinarith

private theorem is_standard_mono {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : ImportedModel γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : IsStandard g 𝓜 I) (hg : g ≤ g') : IsStandard g' 𝓜 I := by
  obtain ⟨h1, h2, hc, hdl, hW, hAuxCondition, hP⟩ := h
  exact ⟨h1, h2, hc.trans hg, bounded_mono132 hdl hg, ⟨hW.1.trans hg, fun k => bounded_mono132 (hW.2 k) hg⟩,
    fun f => ⟨(hAuxCondition f).1.trans hg, fun k => bounded_mono132 ((hAuxCondition f).2 k) hg⟩, fun β => bounded_mono132 (hP β) hg⟩

private theorem has_small_aux_polynomial_mono7 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : HasBoundedRelation e r t) (he : e ≤ e') (hr : r ≤ r') : HasBoundedRelation e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem nat_abs_add_single_apply_le (p q : Bool × Bool) (a c : ℤ) (j : Bool × Bool) :
    ((Pi.single p a + Pi.single q c : Bool × Bool → ℤ) j).natAbs ≤ a.natAbs + c.natAbs := by
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> (try simp); omega

private theorem weight_add_two_le_auxiliary_bound (W D l' N : ℕ) : W + 2 ≤ 4 * (W + 1) * (D + l' + N + 2) := by
  nlinarith

end ColumnExchangeModelConstructionReduction

open ColumnExchangeModelConstructionReduction in
theorem regular_box_transfer : ColumnExchangeModelConstructionReduction := by
  intro hC hMem hSB hL2 hStep hGEstimate hB hF a G G' hEnergy hM σ γ' _ _ _ s r r' δ g D W l' 𝓛 ε c' x V A ν Λ h0 hsr hr'
    hl' hD hW hsize hγ' hc' hIndexWeightEq hLocalModel5 hN hν
  classical
  have hσ : card σ = s := by simpa using (Fintype.card_congr ε).symm
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hb1, hb2, hBBound, hProductEstimate, hMulLe2, hLeMul⟩ := hGEstimate a g (card σ + r) 𝓛.s W D l' (by omega) (by omega) hW hD hl'
  set g₀ := masterBound a g
  obtain ⟨hg₀, hG1, hG2⟩ := forward_step_bounds_of_le_base_growth hF hEnergy hLeMul
  have hΛ : 0 ≤ Λ := by
    obtain ⟨m₀, m₁, hm₀, hm₁, hLe, -⟩ := hN.2.2
    refine le_trans (Real.log_nonneg ?_) hLe
    have h₀ : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
    have h₁ : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
    have h₂ : (1 : ℝ) ≤ (m₀ : ℝ) * m₁ := one_le_mul_of_one_le_of_one_le h₀ h₁
    exact_mod_cast h₂
  have hHtNonneg : ∀ y : ℚ, 0 ≤ StatementData.ht y := fun y =>
    div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
  have hNonneg : 0 ≤ 𝓛.height2 := by
    unfold RationalPolynomialData.height2
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hHtNonneg (𝓛.c k)
    linarith
  have hsum : 1 + ∑ k, StatementData.ht (Sum.elim 𝓛.c c' k) = 𝓛.height2 + ∑ k, StatementData.ht (c' k) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, RationalPolynomialData.height2]
    ring
  have hHtSumLe : ∑ k, StatementData.ht (c' k) ≤ g * Λ :=
    calc ∑ k, StatementData.ht (c' k) ≤ (Finset.univ : Finset γ').card • Λ :=
          Finset.sum_le_card_nsmul _ _ _ fun k _ => hc' k
      _ = card γ' * Λ := by rw [Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ') hΛ
  obtain ⟨span, hSpan⟩ := hSB σ 𝓛.s r' (fun a i => A a (.inl i)) (fun b i => ν b (.inl i)) fun w => by
    obtain ⟨y, y', h⟩ := hN.2.1 w
    exact ⟨y, y', funext h⟩
  obtain ⟨hFiniteSupport, hNonzero2, hSpec⟩ :=
    hMem hB σ γ' s r r' g D W l' 𝓛 ε c' x V A ν span hsize hLocalModel5 (by omega) hν
  set P := requiredCoordinateValues 𝓛 ε W D l' x V A ν span
  let fintypeP : Fintype P := hFiniteSupport.fintype
  have hCardLe : card P ≤ agreementSizeBound (card σ + r) 𝓛.s W := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact hNonzero2
  have hq : ∀ f : P, ∃ n d : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ,
      Bounded2 (certificateHeightBound (card σ + r) g W D l') n ∧ Bounded2 (certificateHeightBound (card σ + r) g W D l') d ∧
        evaluationHom2 (Sum.elim 𝓛.c c') x d ≠ 0 ∧
          evaluationHom2 (Sum.elim 𝓛.c c') x d * f = evaluationHom2 (Sum.elim 𝓛.c c') x n := by
    intro f
    obtain ⟨n, d, hn, hd, hNumEval, hnd⟩ := hSpec f.1 f.2
    exact ⟨n, d, hn, hd, by rwa [eval_params_vars_eq_aeval3], by rw [eval_params_vars_eq_aeval3, eval_params_vars_eq_aeval3]; exact hnd⟩
  choose num den hnum hden hNumDenEq2 hnd using hq
  have hNumNe : ∀ f : P, evaluationHom2 (Sum.elim 𝓛.c c') x (num f) ≠ 0 := fun f => by
    rw [← hnd f]
    exact mul_ne_zero (hNumDenEq2 f) f.2.1
  have hApplied := hC σ γ' r g 𝓛 c' x V A hsize hLocalModel5
  have hMApplied := hM g₀ 𝓛.s ℚ (𝓛.γ ⊕ γ') (σ ⊕ Fin r) P (Sum.elim 𝓛.c c') (𝓛.e.trans Function.Embedding.inl)
    (combinedRelations 𝓛 γ') num den x h0 (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by have := hsize.1; simp only [Fintype.card_sum]; omega) (fun i => bounded_mono132 (hApplied.1 i) (by omega))
    hApplied.2 hLocalModel5.ne_zero (fun f => ⟨bounded_mono132 (hnum f) hb2, bounded_mono132 (hden f) hb2, hNumNe f, hNumDenEq2 f⟩)
  rcases hMApplied with hrel | ⟨auxCount5, Φ, hNumDen, auxDim, 𝓜, kernelIdeal, coordMap11, ϑ, v, co, sym, hCoordIdentities, phiCount, hModelValid3, hValueEq4, hSumBound26, imported_bound_spec⟩
  · left
    refine has_small_aux_polynomial_mono7 hrel hG1 ?_
    rw [hsum]
    simpa only [add_zero] using mul_add_le_of_middle_le_mul (K := G g₀) (K' := G' g) (Y := 0) hNonneg hΛ le_rfl hHtSumLe hG2
  right
  have hKernelVanishes : VanishesOnIdeal (differenceChartEquations kernelIdeal) kernelIdeal := fun p hp => RingHom.mem_ker.1 hp
  obtain ⟨-, hquot, -⟩ := imported_bound_spec ℚ kernelIdeal _ ϑ v hKernelVanishes hModelValid3
  have hWitness : ∀ f : P, v (sym f) = f := by
    intro f
    have h := (hquot f).2
    rw [hCoordIdentities.1, hValueEq4] at h
    apply mul_left_cancel₀ (hNumDenEq2 f)
    rw [mul_comm, h, hnd f]
  let z := normalizedColumnExchange ε x V A ν
  have hx : ∀ l, z.x l ≠ 0 := hLocalModel5.ne_zero
  let lookupSymbol : ℚ → Option Φ := fun y => if h : y ∈ P then some (sym ⟨y, h⟩) else none
  have hDecodeBoxCoord : ∀ k, (lookupSymbol (boxCoord z k)).elim 0 v = boxCoord z k := by
    intro k
    by_cases hk : boxCoord z k ∈ P
    · simp only [lookupSymbol, dite_eq_left hk, Option.elim_some]
      exact hWitness ⟨_, hk⟩
    · simp only [lookupSymbol, dite_eq_right hk, Option.elim_none]
      by_contra hNonzero
      exact hk ⟨Ne.symm hNonzero, Or.inl ⟨k, rfl⟩⟩
  have hmem : ∀ κ : GaussianRayAgreement σ s 𝓛.s r, κ.Regular2 z W → ∀ y : ℚ, y ≠ 0 →
      (y = κ.base_proof z ∨ (∃ i, y = κ.leadingMinor z i) ∨ y = (κ.scaledQuotientTuple z D W l').1 / (κ.scaledQuotientTuple z D W l').2.1 ∨
        ∃ i, y = (κ.differenceQuotientData z i).1 / (κ.differenceQuotientData z i).2.1) → y ∈ P :=
    fun κ hκ y hy h => ⟨hy, Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, hκ, h⟩)))⟩
  have hFiniteKappa : {κ : GaussianRayAgreement σ s 𝓛.s r | κ.Regular2 z W}.Finite :=
    (hL2 σ s 𝓛.s r W).1.subset fun κ hκ => hκ.1
  let ψ := ↥{κ : GaussianRayAgreement σ s 𝓛.s r | κ.Regular2 z W}
  let fintypePsi : Fintype ψ := hFiniteKappa.fintype
  have hgmem : ∀ κ : ψ, (κ.1.scaledQuotientTuple z D W l').1 / (κ.1.scaledQuotientTuple z D W l').2.1 ∈ P := fun κ =>
    hmem κ.1 κ.2 _ (div_ne_zero (auxiliary_num_den_ne_zero_of_regular (D := D) (l' := l') κ.1 z hx κ.2).1
      (auxiliary_num_den_ne_zero_of_regular (D := D) (l' := l') κ.1 z hx κ.2).2) (Or.inr (Or.inr (Or.inl rfl)))
  have hRatioMemOfNeZero : ∀ (κ : ψ) i, (κ.1.differenceQuotientData z i).1 ≠ 0 → (κ.1.differenceQuotientData z i).1 / (κ.1.differenceQuotientData z i).2.1 ∈ P :=
    fun κ i h => hmem κ.1 κ.2 _ (div_ne_zero h (rescaling_den_ne_zero_of_regular κ.1 z hx κ.2 i)) (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  let 𝒞 : MonomialChartData Φ (Bool × Bool) ψ (SystemVarIndex (σ ⊕ Fin r) r' r) :=
    ⟨fun κ => (sym ⟨_, hgmem κ⟩, Pi.single (false, κ.1.real) (κ.1.scaledQuotientTuple z D W l').2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.scaledQuotientTuple z D W l').2.2.2),
      fun κ i => if h : (κ.1.differenceQuotientData z i).1 = 0 then none else
        some (sym ⟨_, hRatioMemOfNeZero κ i h⟩, Pi.single (false, κ.1.real) (κ.1.differenceQuotientData z i).2.2.1 +
          Pi.single (true, κ.1.real) (κ.1.differenceQuotientData z i).2.2.2)⟩
  let 𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ := ⟨ε, z.map lookupSymbol, span, fun κ => κ.1, 𝒞⟩
  have hz : ∀ (κ : ψ) i, (κ.1.differenceQuotientData z i).1 = 0 → 𝒩.classes.z κ i = none := fun κ i h => dite_eq_left h
  have hz' : ∀ (κ : ψ) i (h : (κ.1.differenceQuotientData z i).1 ≠ 0), 𝒩.classes.z κ i =
      some (sym ⟨_, hRatioMemOfNeZero κ i h⟩, Pi.single (false, κ.1.real) (κ.1.differenceQuotientData z i).2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.differenceQuotientData z i).2.2.2) := fun κ i h => dite_eq_right h
  have hDecodedName : 𝒩.name.map (fun o => o.elim 0 v) = normalizedColumnExchange ε x V A ν :=
    map_eq_self_of_fix_box_coord (fun y => (lookupSymbol y).elim 0 v) z hDecodeBoxCoord
  have hSymbolSpec : CoordinateTransferData 𝓛 𝒩 δ g W D l' x V A ν v (Sum.elim co sym) :=
    { size := hsize
      degree := hIndexWeightEq
      point := hLocalModel5
      normal := hN.1
      names := hDecodedName
      named := by
        intro k φ hk
        have hk' : lookupSymbol (boxCoord z k) = some φ := (box_coord_map lookupSymbol z k).symm.trans hk
        by_cases h : boxCoord z k ∈ P
        · rw [show lookupSymbol (boxCoord z k) = some (sym ⟨_, h⟩) from dite_eq_left h] at hk'
          obtain rfl := Option.some.inj hk'
          exact ⟨.inr _, rfl⟩
        · rw [show lookupSymbol (boxCoord z k) = none from dite_eq_right h] at hk'
          cases hk'
      jacobian := ⟨.inr ⟨_, hLocalModel5.isGood2, Or.inr (Or.inl rfl)⟩, hWitness _⟩
      etale := ⟨.inr ⟨_, jacobian_det_ne_zero_of_regular_subst 𝓛.c 𝓛.e 𝓛.R _ hLocalModel5.etale, Or.inr (Or.inr (Or.inl rfl))⟩, hWitness _⟩
      span := ⟨.inr ⟨_, normalized_span_det_ne_zero ε x hLocalModel5.ne_zero V A ν span hSpan,
        Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, hWitness _⟩
      chartCondition := fun κ => κ.2.1
      chartValuesRepresented := fun κ => ⟨⟨.inr ⟨_, hmem κ.1 κ.2 _ κ.2.2.1.ne_zero (Or.inl rfl)⟩, hWitness _⟩,
        fun i => ⟨.inr ⟨_, hmem κ.1 κ.2 _ (κ.2.2.2 i).ne_zero (Or.inr (Or.inl ⟨i, rfl⟩))⟩, hWitness _⟩⟩
      classes := by
        intro κ
        refine ⟨⟨.inr _, rfl⟩, fun i μ hμ => ?_⟩
        by_cases h : (κ.1.differenceQuotientData z i).1 = 0
        · rw [hz κ i h] at hμ
          cases hμ
        · rw [hz' κ i h] at hμ
          obtain rfl := Option.some.inj hμ
          exact ⟨.inr _, rfl⟩
      chartRelations := by
        intro κ
        have hg := auxiliary_num_den_ne_zero_of_regular (D := D) (l' := l') κ.1 z hx κ.2
        refine ⟨⟨?_, rfl⟩, fun i => ?_⟩
        · change (κ.1.scaledQuotientTuple z D W l').2.1 * v (sym ⟨_, hgmem κ⟩) = (κ.1.scaledQuotientTuple z D W l').1
          rw [hWitness]
          exact mul_div_cancel₀ _ hg.2
        · by_cases h : (κ.1.differenceQuotientData z i).1 = 0
          · rw [hz κ i h]
            exact h
          · rw [hz' κ i h]
            refine ⟨?_, rfl⟩
            change (κ.1.differenceQuotientData z i).2.1 * v (sym ⟨_, hRatioMemOfNeZero κ i h⟩) = (κ.1.differenceQuotientData z i).1
            rw [hWitness]
            exact mul_div_cancel₀ _ (rescaling_den_ne_zero_of_regular κ.1 z hx κ.2 i) }
  refine ⟨auxCount5, Φ, ψ, hNumDen, auxDim, fintypePsi, 𝓜, differenceChartEquations kernelIdeal, kernelIdeal, coordMap11 ∘ Sum.inl, 𝒩, ϑ, v, is_standard_mono phiCount hG1, ?_, hKernelVanishes,
    ?_, ?_, hModelValid3, ?_, hDecodedName, fun κ hκ => ⟨⟨κ, hκ⟩, rfl⟩⟩
  ·
    refine ⟨?_, fun κ j => ⟨?_, fun i μ hμ => ?_⟩⟩
    · have hψ : card ψ ≤ agreementCountBound (card σ + r) 𝓛.s W := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        exact (Set.ncard_le_ncard (fun κ hκ => hκ.1) (hL2 σ s 𝓛.s r W).1).trans (hL2 σ s 𝓛.s r W).2
      have hE := card_adapted_rescaling_index_le2 (σ := σ) (r := r) (r' := r') (by omega)
      simp only [Fintype.card_prod, Fintype.card_bool]
      linarith only [hψ, hE, hProductEstimate, hg₀]
    · exact (nat_abs_add_single_apply_le _ _ _ _ j).trans ((auxiliary_exponent_nat_abs_sum_le κ.1 z κ.2.1 hD).trans (hMulLe2.trans hg₀))
    · by_cases h : (κ.1.differenceQuotientData z i).1 = 0
      · rw [hz κ i h] at hμ
        cases hμ
      · rw [hz' κ i h] at hμ
        obtain rfl := Option.some.inj hμ
        exact (nat_abs_add_single_apply_le _ _ _ _ j).trans ((rescaling_exponent_nat_abs_sum_le κ.1 z κ.2.1 i).trans
          ((weight_add_two_le_auxiliary_bound W D l' (card σ + r)).trans (hMulLe2.trans hg₀)))
  ·
    intro k
    refine (hCoordIdentities.2.2 k).trans ?_
    rw [hsum]
    simpa only [add_zero] using mul_add_le_of_middle_le_mul (K := G g₀) (K' := G' g) (Y := 0) hNonneg hΛ le_rfl hHtSumLe hG2
  ·
    intro S _ c'' T Θ v' hOmegaMem hPoint
    obtain ⟨hT, hq', hBound⟩ := imported_bound_spec S c'' T Θ v' hOmegaMem hPoint
    have hbound : 2 * (transferPolynomialSizeBound (card σ + r) g W D l' + 1) * (card P * certificateHeightBound (card σ + r) g W D l' + 1) ≤ g₀ :=
      le_trans (by gcongr) hBBound
    exact hStep σ γ' auxCount5 Φ ψ P s r r' δ g (certificateHeightBound (card σ + r) g W D l') W D l' 𝓛 𝒩 𝓜 (differenceChartEquations kernelIdeal) c' coordMap11 x V A ν
      v num den co sym phiCount.1 hValueEq4 hSymbolSpec (fun f => ⟨hnum f, hden f, hNumDenEq2 f, by rw [hWitness]; exact hnd f⟩)
      S c'' T Θ v' hOmegaMem hPoint (fun i => congrFun hT i) hq' (fun h hh h0 => hBound h (bounded_mono132 hh hbound) h0)
  ·
    intro f
    refine (hSumBound26 f).trans ?_
    rw [hsum]
    exact mul_add_le_of_middle_le_mul hNonneg hΛ (Finset.sum_nonneg fun l _ => hHtNonneg (x l)) hHtSumLe hG2
end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
