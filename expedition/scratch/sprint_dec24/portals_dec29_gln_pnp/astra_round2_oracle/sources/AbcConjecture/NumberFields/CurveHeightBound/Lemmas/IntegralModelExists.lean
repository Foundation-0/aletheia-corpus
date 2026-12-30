import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ModelSizes

noncomputable section
namespace AbcNumberFields.D.IntegralModel
open NumberField Polynomial AbcNumberFields.D.Substitution AbcNumberFields.D.Sizes

section Shift
variable {F : Type} [Field F] [NumberField F]
open Module

theorem card_infinitePlace_le : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

theorem card_filter_place_le_one (w : InfinitePlace F) (u : F) (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : ‖((j₁ : ℝ) - j₂ : ℝ)‖ < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      rw [map_add, map_add, map_natCast, map_natCast]
      push_cast
      ring
    rw [← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rw [Real.norm_eq_abs] at h
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have a1 : (j₁ : ℝ) < j₂ + 1 := by linarith
  have a2 : (j₂ : ℝ) < j₁ + 1 := by linarith
  have b1 : j₁ < j₂ + 1 := by exact_mod_cast a1
  have b2 : j₂ < j₁ + 1 := by exact_mod_cast a2
  omega

theorem exists_shift (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1) with hS
  set B₁ := (Finset.univ : Finset (InfinitePlace F)).biUnion fun w => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F := by
    refine (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => card_filter_place_le_one w u S).trans ?_
    rw [mul_one, Finset.card_univ]
    exact card_infinitePlace_le
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_) (fun j₁ _ j₂ _ h => ?_)
    · simp only [B₂, Finset.mem_coe, Finset.mem_filter] at hj
      simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hq, IsRoot.def]
      exact hj.2
    · simpa using h
  obtain ⟨j, hjS, hjB⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) (by
    rw [hS, Finset.card_range]
    calc (B₁ ∪ B₂).card ≤ B₁.card + B₂.card := Finset.card_union_le _ _
      _ < finrank ℚ F + q.natDegree + 1 := by omega)
  rw [Finset.mem_union, not_or] at hjB
  refine ⟨j, by rw [hS, Finset.mem_range] at hjS; omega, fun h0 => hjB.2 (Finset.mem_filter.2 ⟨hjS, h0⟩),
    fun w => ?_⟩
  by_contra hlt
  exact hjB.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨hjS, lt_of_not_ge hlt⟩⟩)

end Shift

section Root
variable {F : Type} [Field F] [NumberField F]
open Module

theorem FormR.form_toFieldPoly {a N : ℕ} {Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : IsMonicWeightedForm a N Gi) :
    Form a N (toFieldPoly Gi) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i hi => by
    rw [coeff_map]
    exact (hG.hom i hi).map _⟩

theorem ht_le_of_eval_res_eq_zero {cr : ℕ → ℕ → ℕ → ℕ} (hs : ResSz cr) {a N d : ℕ} (hd : finrank ℚ F = d)
    {Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : IsMonicWeightedForm a N Gi) {L : ℝ} (hL : 0 ≤ L)
    (hGL : ∀ i e, Real.log (max 1 (house (((Gi.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative Gi).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (h01 : MvPolynomial.eval ![0, 1] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) = 0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) : AbcVojtaHyperbolicity.ht t ≤ cr a N d * (1 + L) + Real.log 2 := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have hmap : MvPolynomial.map (algebraMap (𝓞 F) F) (resultantOverRing Gi (derivative Gi)) =
      res (toFieldPoly Gi) (derivative (toFieldPoly Gi)) := by
    rw [derivative_map]
    exact norm_mk_map (MvPolynomial.map (algebraMap (𝓞 F) F)) hG.monic (derivative Gi)
  have hFh := res_derivative_isHomogeneous (FormR.form_toFieldPoly hG)
  have hh : (resultantOverRing Gi (derivative Gi)).IsHomogeneous (N * (a * (N - 1))) :=
    isHomogeneous_of_map_injective hinj (by rw [hmap]; exact hFh)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X]) (resultantOverRing Gi (derivative Gi)) with hPdef
  have hPt : Polynomial.aeval t P = 0 := by rw [hPdef, aeval_aeval_one_X, hmap]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply h01
    rw [eval_zero_one_eq_coeff_single hFh, ← hmap, MvPolynomial.coeff_map, ← coeff_aeval_one_X_top hh, ← hPdef,
      h0, map_zero]
  have hP0 : P ≠ 0 := fun h => htop (by rw [h, coeff_zero])
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t hPt)
  rw [Algebra.smul_def] at hy
  have h1 := ht_le_of_integral_mul hc0 hy hw
  have hlc : AbcNumberFields.UniformInequality.lh P.leadingCoeff ≤ cr a N d * (1 + L) := by
    rcases coeff_aeval_one_X_eq hh P.natDegree with h | ⟨e, he⟩
    · exact absurd h hc0
    · have hsz := hs a N d F hd Gi (derivative Gi) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
        (fun i => (coeff_derivative_isHomogeneous hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) hGL hDL e
      have he' : P.coeff P.natDegree = (resultantOverRing Gi (derivative Gi)).coeff e := he
      unfold AbcNumberFields.UniformInequality.lh
      rw [leadingCoeff, he']
      exact hsz
  linarith

end Root

end AbcNumberFields.D.IntegralModel

namespace AbcNumberFields.D
open NumberField Polynomial AbcNumberFields.D.Substitution AbcNumberFields.D.Sizes AbcNumberFields.D.IntegralModel

section Stage
variable {F : Type} [Field F] [NumberField F]
open Module

def modelShift (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def modelSize (a N d : ℕ) : ℕ := (a * N + 2) * (modelShift a N d + d + 2)

def modelConst (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + modelSize a N d) + 1 + modelShift a N d + modelSize a N d

theorem modelSize_bound {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ modelShift a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ modelSize a N d * X := by
  have key : n + (1 + n + c) * d + n * modelShift a N d ≤ modelSize a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (modelShift a N d) hn
    unfold modelSize
    nlinarith
  have key' : ((n + (1 + n + c) * d + n * modelShift a N d : ℕ) : ℝ) ≤ modelSize a N d := by
    exact_mod_cast key
  push_cast at key'
  have hj' : (j : ℝ) ≤ modelShift a N d := by exact_mod_cast hj
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right hn0 hX
  have e2 : (n : ℝ) * j ≤ n * modelShift a N d * X :=
    (mul_le_mul_of_nonneg_left hj' hn0).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * modelShift a N d) * X := by nlinarith
    _ ≤ modelSize a N d * X := mul_le_mul_of_nonneg_right key' (by linarith)

theorem abcHt_zero : AbcVojtaHyperbolicity.ht (0 : F) = 0 := by
  simp [AbcVojtaHyperbolicity.ht]

theorem log_max_house_eq_zero {x : F} (h : house x ≤ 1) : Real.log (max 1 (house x)) = 0 := by
  rw [max_eq_left h, Real.log_one]

theorem house_natCast_eq (n : ℕ) : house (n : F) = n := by
  have := house_intCast (K := F) n
  push_cast at this
  rw [this, abs_of_nonneg (Nat.cast_nonneg _)]


theorem modelStage {cr : ℕ → ℕ → ℕ → ℕ} (hs : ResSz cr) : ModelStage (modelConst cr) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  classical
  set Xd := dataHt G α β lam with hXdef
  have hd1 : 1 ≤ d := hd ▸ Module.finrank_pos
  have ha := hD.a1
  have hN := hD.N2
  have hPnn : ∀ p : BinaryFormRing F, 0 ≤ hP p := fun p => Finset.sum_nonneg fun _ _ => abcHt_nonneg _
  have hGnn : 0 ≤ hG G := Finset.sum_nonneg fun _ _ => hPnn _
  have hDnn : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hα0 := abcHt_nonneg α
  have hβ0 := abcHt_nonneg β
  have hlam0 := hPnn lam
  have hX1 : 1 ≤ Xd := by simp only [hXdef, dataHt]; linarith
  have hX0 : 0 ≤ Xd := by linarith
  have hsum : hG G + hP lam + AbcVojtaHyperbolicity.ht α + AbcVojtaHyperbolicity.ht β ≤ Xd := by simp only [hXdef, dataHt]; linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  set J := modelShift a N d with hJdef
  set K0 := modelSize a N d with hK0def
  have hcm : ((modelConst cr a N d : ℕ) : ℝ) = cr a N d * (1 + N + K0) + 1 + J + K0 := by
    simp only [modelConst, hJdef, hK0def]
    push_cast
    ring
  have hcr0 : (0 : ℝ) ≤ cr a N d := Nat.cast_nonneg _
  have hK00 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hcmX : (0 : ℝ) ≤ (modelConst cr a N d : ℝ) * Xd := by positivity
  have hcrN : (0 : ℝ) ≤ cr a N d * (1 + N + K0) := mul_nonneg hcr0 (by positivity)
  have hK0cm : (K0 : ℝ) * Xd ≤ (modelConst cr a N d : ℝ) * Xd := by
    refine mul_le_mul_of_nonneg_right ?_ hX0
    rw [hcm]
    linarith only [hcrN, hJ0]
  have hJcm : (J : ℝ) * Xd ≤ (modelConst cr a N d : ℝ) * Xd := by
    refine mul_le_mul_of_nonneg_right ?_ hX0
    rw [hcm]
    linarith only [hcrN, hK00]
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcz : ∀ e, (0 : BinaryFormRing F).coeff e = 0 := fun e => by simp
  have hcz' : ∀ e, (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff e = 0 := fun e => by simp
  by_cases ht0 : t = 0
  · left
    rw [ht0, abcHt_zero]
    exact hcmX
  have hΔh := res_derivative_isHomogeneous hD.form
  have hΔ0 := res_derivative_ne_zero hD
  obtain ⟨j, hjle, hqj, hwj⟩ := exists_shift t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (res G (derivative G))) (aeval_X_one_ne_zero hΔh hΔ0)
  have hjJ : j ≤ J := hjle.trans (by
    rw [hd, hJdef, modelShift]
    exact Nat.add_le_add_left (natDegree_aeval_X_one_le hΔh) _)
  have hΔj : MvPolynomial.eval ![-(j : F), 1] (res G (derivative G)) ≠ 0 := by
    rwa [eval_aeval_X_one] at hqj
  have hjR : (j : ℝ) ≤ J := by exact_mod_cast hjJ
  have hjlog : (j : ℝ) * Real.log 2 ≤ J * Xd :=
    calc (j : ℝ) * Real.log 2 ≤ J * 1 := mul_le_mul hjR hlog2 hlog2' hJ0
      _ ≤ J * Xd := mul_le_mul_of_nonneg_left hX1 hJ0
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := hwj (InfinitePlace.mk φ)
    rw [h0, ← (InfinitePlace.mk φ).norm_embedding_eq, map_zero, norm_zero] at h
    norm_num at h
  have hjt : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ ht0]; ring
    rw [e]
    exact mul_ne_zero ht0 hu0
  have ht'u : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    rw [show t⁻¹ + (j : F) = (1 + (j : F) * t) / t by rw [eq_div_iff ht0, add_mul, inv_mul_cancel₀ ht0],
      inv_div]
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    have h := hwj w
    rw [ht'u, ← w.norm_embedding_eq, map_inv₀, norm_inv, w.norm_embedding_eq]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
  have hinvu := (AbcNumberFields.F.heightLaws F (t⁻¹ + (j : F))).2.2.1
  have hinvt := (AbcNumberFields.F.heightLaws F t).2.2.1
  have hht1 : AbcVojtaHyperbolicity.ht (t / (1 + (j : F) * t)) ≤ AbcVojtaHyperbolicity.ht t + j * Real.log 2 := by
    rw [ht'u, hinvu]
    have := ht_add_natCast_le t⁻¹ j
    rwa [hinvt] at this
  have hht2 : AbcVojtaHyperbolicity.ht t ≤ AbcVojtaHyperbolicity.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [ht'u, hinvu]
    have := ht_sub_natCast_le (t⁻¹ + (j : F)) j
    rw [add_sub_cancel_right, hinvt] at this
    exact this
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := exists_den_finset (G.support.sigma fun i => (G.coeff i).support)
    (fun p => (G.coeff p.1).coeff p.2)
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := exists_den_finset lam.support (fun e => lam.coeff e)
  obtain ⟨m₃, hm₃, hy₃, hl₃⟩ := exists_den_finset (Finset.univ : Finset (Fin 2)) ![α, β]
  have hm1 : 1 ≤ m₁ * m₂ * m₃ := Nat.mul_pos (Nat.mul_pos hm₁ hm₂) hm₃
  have hmF : ((m₁ * m₂ * m₃ : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set R := (algebraMap (𝓞 F) F).range with hRdef
  have hRnat : ∀ n : ℕ, (n : F) ∈ R := fun n => natCast_mem R n
  have hRof : ∀ (n : ℕ) (x : F), (∃ y : 𝓞 F, (y : F) = n * x) → (n : F) * x ∈ R :=
    fun n x ⟨y, hy⟩ => RingHom.mem_range.2 ⟨y, hy⟩
  have hGint : ∀ i e, ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e ∈ R := by
    intro i e
    by_cases hmem : (⟨i, e⟩ : (_ : ℕ) × (Fin 2 →₀ ℕ)) ∈ G.support.sigma fun i => (G.coeff i).support
    · have h := hRof m₁ _ (hy₁ _ hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * (G.coeff i).coeff e =
        ((m₂ * m₃ : ℕ) : F) * ((m₁ : F) * (G.coeff i).coeff e) by push_cast; ring]
      exact R.mul_mem (hRnat _) h
    · have h0 : (G.coeff i).coeff e = 0 := by
        simp only [Finset.mem_sigma, Polynomial.mem_support_iff, MvPolynomial.mem_support_iff, not_and_or,
          not_not] at hmem
        rcases hmem with h | h
        · rw [h, hcz]
        · exact h
      rw [h0, mul_zero]
      exact R.zero_mem
  have hlamint : ∀ e, ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e ∈ R := by
    intro e
    by_cases hmem : e ∈ lam.support
    · have h := hRof m₂ _ (hy₂ e hmem)
      rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * lam.coeff e = ((m₁ * m₃ : ℕ) : F) * ((m₂ : F) * lam.coeff e) by
        push_cast; ring]
      exact R.mul_mem (hRnat _) h
    · rw [MvPolynomial.mem_support_iff, not_not] at hmem
      rw [hmem, mul_zero]
      exact R.zero_mem
  have hαint : ((m₁ * m₂ * m₃ : ℕ) : F) * α ∈ R := by
    have h := hRof m₃ _ (hy₃ 0 (Finset.mem_univ _))
    simp only [Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * α = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * α) by push_cast; ring]
    exact R.mul_mem (hRnat _) h
  have hβint : ((m₁ * m₂ * m₃ : ℕ) : F) * β ∈ R := by
    have h := hRof m₃ _ (hy₃ 1 (Finset.mem_univ _))
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [show ((m₁ * m₂ * m₃ : ℕ) : F) * β = ((m₁ * m₂ : ℕ) : F) * ((m₃ : F) * β) by push_cast; ring]
    exact R.mul_mem (hRnat _) h
  have hlogm : Real.log (m₁ * m₂ * m₃ : ℕ) ≤ d * Xd := by
    have e1 : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * AbcVojtaHyperbolicity.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * hG G := by
      rw [Finset.sum_sigma, hG, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hP, Finset.mul_sum]
    have e2 : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * AbcVojtaHyperbolicity.ht (lam.coeff e) = finrank ℚ F * hP lam := by
      rw [hP, Finset.mul_sum]
    have e3 : ∑ i : Fin 2, (finrank ℚ F : ℝ) * AbcVojtaHyperbolicity.ht (![α, β] i) =
        finrank ℚ F * (AbcVojtaHyperbolicity.ht α + AbcVojtaHyperbolicity.ht β) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [e1, hdR] at hl₁
    rw [e2, hdR] at hl₂
    rw [e3, hdR] at hl₃
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hsum hd0
    rw [mul_add, mul_add, mul_add] at this
    rw [mul_add] at hl₃
    linarith only [this, hl₁, hl₂, hl₃]
  have hsmall : ∀ x : F, AbcVojtaHyperbolicity.ht x ≤ Xd → Real.log (max 1 (house x)) ≤ d * Xd := by
    intro x hx
    obtain ⟨-, -, -, -, h⟩ := exists_den_of_height x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx hd0)
  have hGc : ∀ i e, Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * Xd := by
    intro i e
    refine hsmall _ ?_
    by_cases hi : i ∈ G.support
    · by_cases he : e ∈ (G.coeff i).support
      · calc AbcVojtaHyperbolicity.ht ((G.coeff i).coeff e) ≤ hP (G.coeff i) :=
            Finset.single_le_sum (f := fun e => AbcVojtaHyperbolicity.ht ((G.coeff i).coeff e)) (fun _ _ => abcHt_nonneg _) he
          _ ≤ hG G := Finset.single_le_sum (f := fun i => hP (G.coeff i)) (fun _ _ => hPnn _) hi
          _ ≤ Xd := by linarith
      · rw [MvPolynomial.mem_support_iff, not_not] at he
        rw [he, abcHt_zero]
        linarith
    · rw [Polynomial.mem_support_iff, not_not] at hi
      rw [hi, hcz, abcHt_zero]
      linarith
  have hlamc : ∀ e, Real.log (max 1 (house (lam.coeff e))) ≤ d * Xd := by
    intro e
    refine hsmall _ ?_
    by_cases he : e ∈ lam.support
    · calc AbcVojtaHyperbolicity.ht (lam.coeff e) ≤ hP lam :=
          Finset.single_le_sum (f := fun e => AbcVojtaHyperbolicity.ht (lam.coeff e)) (fun _ _ => abcHt_nonneg _) he
        _ ≤ Xd := by linarith
    · rw [MvPolynomial.mem_support_iff, not_not] at he
      rw [he, abcHt_zero]
      linarith
  have hαc : Real.log (max 1 (house α)) ≤ d * Xd := hsmall α (by linarith)
  have hβc : Real.log (max 1 (house β)) ≤ d * Xd := hsmall β (by linarith)
  generalize m₁ * m₂ * m₃ = m at hGint hlamint hαint hβint hlogm hm1 hmF
  have hmexp : (m : ℝ) ≤ Real.exp (d * Xd) := (Real.log_le_iff_le_exp (by positivity)).1 hlogm
  have hGS : ∀ i, (G.map (modelSubst (m : F) (j : F) : BinaryFormRing F →+* BinaryFormRing F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    intro i
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | hi | hi
    · have h := C_mul_modelSubst_mem_range (G.coeff i) m j 0 (fun e he => by
        have hw := hD.form.hom i hi.le (MvPolynomial.mem_support_iff.1 he)
        rw [weight_one_eq_add_fin_two] at hw
        have hk : 1 ≤ e 0 + e 1 := by
          rw [hw]
          exact Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (hRnat m) (e 0 + e 1 - 1)) (hGint i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring)
      rwa [pow_zero, map_one, one_mul] at h
    · have h1 : G.coeff N = 1 := by
        have := hD.form.monic.coeff_natDegree
        rwa [hD.form.deg] at this
      rw [hi, h1, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero]
      exact Subring.zero_mem _
  obtain ⟨Gi, hGi⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (hGS i))
  have hGiF : toFieldPoly Gi = G.map (modelSubst (m : F) (j : F) : BinaryFormRing F →+* BinaryFormRing F) := hGi
  obtain ⟨lam₁, hlam₁⟩ := RingHom.mem_range.1 (C_mul_modelSubst_mem_range lam m j 2 (fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1 (R.mul_mem (R.pow_mem (hRnat m) (e 0 + e 1 + 1)) (hlamint e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = (algebraMap (𝓞 F) F) y from rfl, hy,
      show e 0 + e 1 + 2 = (e 0 + e 1 + 1) + 1 by omega, pow_succ]
    ring))
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem hαint (R.mul_mem (hRnat j) hβint))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 hβint
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have hβ₁' : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have hData : Data a N (toFieldPoly Gi) (α₁ : F) (β₁ : F) (lam₁.map (algebraMap (𝓞 F) F)) := by
    rw [hGiF, hlam₁, hα₁', hβ₁']
    exact data_map_modelSubst hD hmF (j : F)
  have hFR : IsMonicWeightedForm a N Gi := ringForm_of_map_injective RingOfIntegers.coe_injective (Form.toRingForm hData.form)
  have hΔ' : res (toFieldPoly Gi) (derivative (toFieldPoly Gi)) =
      modelSubst (m : F) (j : F) (res G (derivative G)) := by
    rw [hGiF]
    exact res_derivative_map_modelSubst hD.form.monic _ _
  have h01 : MvPolynomial.eval ![0, 1] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 := by
    rw [hΔ', eval_modelSubst, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      eval_mul_of_isHomogeneous hΔh]
    exact mul_ne_zero (pow_ne_zero _ hmF) hΔj
  have hv : ![(m : F) * (1 - (j : F) * (t / (1 + (j : F) * t))), (m : F) * (t / (1 + (j : F) * t))] =
      ![(m : F) / (1 + (j : F) * t) * 1, (m : F) / (1 + (j : F) * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have h1t' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) * MvPolynomial.eval ![1, t] (res G (derivative G)) := by
    rw [hΔ', eval_modelSubst, hv, eval_mul_of_isHomogeneous hΔh]
  have hpt : (toFieldPoly Gi).eval₂ (MvPolynomial.eval ![1, t / (1 + (j : F) * t)])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [hGiF, eval₂_map_modelSubst hD.form (m : F) (j : F) s t hjt, hst, mul_zero]
  have hcGi : ∀ i e, (((Gi.coeff i).coeff e : 𝓞 F) : F) =
      ((G.map (modelSubst (m : F) (j : F) : BinaryFormRing F →+* BinaryFormRing F)).coeff i).coeff e := by
    intro i e
    rw [← hGiF, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have hGb : ∀ i e, Real.log (max 1 (house (((Gi.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * Xd := by
    intro i e
    rw [hcGi, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := log_house_coeff_C_mul_modelSubst_le (hD.form.hom i hi.le) m j 0 hm1 (by positivity) (hGc i)
        hlogm e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (modelSize_bound hn (by omega) hjJ hX1)
    · have hle : house (((modelSubst (m : F) (j : F)) (G.coeff i)).coeff e) ≤ 1 := by
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero, hcz,
            house_zero_eq_zero]
          exact zero_le_one
        · have h1 : G.coeff N = 1 := by
            have := hD.form.monic.coeff_natDegree
            rwa [hD.form.deg] at this
          rw [← hi, h1, map_one, MvPolynomial.coeff_one]
          split_ifs
          · rw [house_one_eq_one]
          · rw [house_zero_eq_zero]
            exact zero_le_one
      rw [log_max_house_eq_zero hle]
      positivity
  have hlamb : ∀ e, Real.log (max 1 (house ((lam₁.coeff e : 𝓞 F) : F))) ≤ K0 * Xd := by
    intro e
    have hce : ((lam₁.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * modelSubst (m : F) (j : F) lam).coeff e := by
      rw [← hlam₁, MvPolynomial.coeff_map]
    rw [hce]
    have h := log_house_coeff_C_mul_modelSubst_le hD.dataLamIsHomogeneous m j 2 hm1 (by positivity) hlamc hlogm e
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact h.trans (modelSize_bound (by omega) (by omega) hjJ hX1)
  have hmα : ∀ x : F, Real.log (max 1 (house x)) ≤ d * Xd → house ((m : F) * x) ≤ Real.exp (2 * (d * Xd)) := by
    intro x hx
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * Xd) * Real.exp (d * Xd) := by
          rw [house_natCast_eq]
          exact mul_le_mul hmexp (house_le_exp hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * Xd)) := by rw [← Real.exp_add]; ring_nf
  have hsz1 := modelSize_bound (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) hjJ hX1
  push_cast at hsz1
  have hαb : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * Xd := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * Xd)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ Real.exp (2 * (d * Xd)) + j * Real.exp (2 * (d * Xd)) := by
            rw [house_natCast_eq]
            exact add_le_add (hmα α hαc) (mul_le_mul_of_nonneg_left (hmα β hβc) (Nat.cast_nonneg _))
        _ = (1 + j) * Real.exp (2 * (d * Xd)) := by ring
        _ ≤ Real.exp j * Real.exp (2 * (d * Xd)) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (j : ℝ)]) (Real.exp_pos _).le
        _ = Real.exp (j + 2 * (d * Xd)) := (Real.exp_add _ _).symm
    refine (log_max_house_le (by positivity) h).trans ?_
    linarith only [hsz1]
  have hβb : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * Xd := by
    rw [hβ₁']
    refine (log_max_house_le (by positivity) (hmα β hβc)).trans ?_
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith only [hsz1, this]
  have hK0L : (K0 : ℝ) * Xd ≤ (N + K0) * Xd := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hN0) hX0
  have hDb : ∀ i e, Real.log (max 1 (house ((((derivative Gi).coeff i).coeff e : 𝓞 F) : F))) ≤
      (N + K0) * Xd := by
    intro i e
    rw [coeff_derivative_eq_C_mul, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have h1 : house (((((i : 𝓞 F) + 1) * (Gi.coeff (i + 1)).coeff e : 𝓞 F) : F)) ≤
          Real.exp (N + K0 * Xd) := by
        have e1 : ((((i : 𝓞 F) + 1) * (Gi.coeff (i + 1)).coeff e : 𝓞 F) : F) =
            ((i + 1 : ℕ) : F) * (((Gi.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
          push_cast
          ring
        rw [e1]
        refine (house_mul_le _ _).trans ?_
        rw [house_natCast_eq, Real.exp_add]
        refine mul_le_mul ?_ (house_le_exp (hGb (i + 1) e)) (house_nonneg _) (Real.exp_pos _).le
        calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
      refine (log_max_house_le (by positivity) h1).trans ?_
      have : (N : ℝ) ≤ N * Xd := le_mul_of_one_le_right hN0 hX1
      rw [add_mul]
      linarith only [this]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hFR.deg]; omega), hcz', mul_zero]
      have h0 : house (((0 : 𝓞 F) : F)) = 0 := by
        rw [show ((0 : 𝓞 F) : F) = 0 by norm_cast, house_zero_eq_zero]
      rw [h0, max_eq_left zero_le_one, Real.log_one]
      positivity
  by_cases hz : MvPolynomial.eval ![1, t] (res G (derivative G)) = 0
  · left
    have hz' : MvPolynomial.eval ![1, t / (1 + (j : F) * t)]
        (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) = 0 := by
      rw [h1t', hz, mul_zero]
    have hroot := ht_le_of_eval_res_eq_zero hs hd hFR (L := (N + K0) * Xd) (by positivity)
      (fun i e => (hGb i e).trans hK0L) hDb h01 hz' hw'
    rw [hcm]
    have h3 := mul_le_mul_of_nonneg_left hX1 hcr0
    rw [mul_one] at h3
    have e1 : (cr a N d : ℝ) * (1 + (N + K0) * Xd) = cr a N d + cr a N d * N * Xd + cr a N d * K0 * Xd := by ring
    have e2 : ((cr a N d : ℝ) * (1 + N + K0) + 1 + J + K0) * Xd =
        cr a N d * Xd + cr a N d * N * Xd + cr a N d * K0 * Xd + Xd + J * Xd + K0 * Xd := by ring
    have hK0X : (0 : ℝ) ≤ K0 * Xd := mul_nonneg hK00 hX0
    rw [e2]
    linarith only [hht2, hroot, hjlog, h3, hlog2, hX1, e1, hK0X]
  · right
    refine ⟨Gi, α₁, β₁, lam₁, ((m : F) / (1 + (j : F) * t)) ^ a * s, t / (1 + (j : F) * t), hFR, hData,
      fun i e => (hGb i e).trans hK0cm, hαb.trans hK0cm, hβb.trans hK0cm, fun e => (hlamb e).trans hK0cm, h01,
      ?_, hpt, by linarith only [hht2, hjlog, hJcm], by linarith only [hht1, hjlog, hJcm], hw'⟩
    rw [h1t']
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hmF hjt)) hz

end Stage

end AbcNumberFields.D
