/- Reading edition
Reduce the two Witt coordinate bounds to estimates on directional
segments and active keys. Compare the weighted index with
sums of slot degrees to control the filtration at each stage.
-/

import P.Arithmetic.W.WittDirectionalAndRescalingReductions
import P.Vojta.P.ProductBoundForGrowthIterates
import P.Arithmetic.W.WittStageCoefficientBoundReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

variable {p : ℕ} [Fact p.Prime]

private def mapCoordIdx {ι ι' : Type} (n : ℕ) (f : ι → ι') (v : CoordIndex fun _ : ι => n) :
    CoordIndex fun _ : ι' => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

private theorem base_variable_embedding_injective {ι ι' : Type} (n : ℕ) {f : ι → ι'} (hf : Function.Injective f) :
    Function.Injective (mapCoordIdx n f) := by
  rintro ⟨⟨a, j⟩, hj⟩ ⟨⟨b, l⟩, hl⟩ h
  have h' := congrArg Subtype.val h
  simp only [mapCoordIdx, Prod.mk.injEq] at h'
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  exact ⟨hf h'.1, h'.2⟩

omit [Fact p.Prime] in
private theorem indexWeight_mapDomain {ι ι' : Type} (n : ℕ) (f : ι → ι') (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 (Finsupp.mapDomain (mapCoordIdx n f) a) = indexWeight p 1 a := by
  simp only [indexWeight, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

omit [Fact p.Prime] in
private theorem eval_weight_interval_le_reindex (K : Type) [Field K] (n : ℕ) {κ κ' S : Type} [CommRing S]
    [Algebra K S] (f : κ → κ') (hf : Function.Injective f) (r : CoordinateFamily p κ S) (r' : CoordinateFamily p κ' S)
    (h : ∀ i, r' (f i) = r i) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    (weightAtLeast p (fun _ : κ => n) K 1 a ⊓ weightAtMost p (fun _ : κ => n) K 1 b).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (weightAtLeast p (fun _ : κ' => n) K 1 a' ⊓ weightAtMost p (fun _ : κ' => n) K 1 b').map
        (ev K (fun _ : κ' => n) r').toLinearMap := by
  classical
  rintro _ ⟨P, hP, rfl⟩
  have hsupp := support_rename_of_injective (f := mapCoordIdx n f) (p := P) (base_variable_embedding_injective n hf)
  obtain ⟨h1, h2⟩ := hP
  refine ⟨rename (mapCoordIdx n f) P, ⟨?_, ?_⟩, ?_⟩
  · simp only [SetLike.mem_coe, weightAtLeast, mem_restrictSupport_iff] at h1 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have hMemOne := h1 he
    simp only [Set.mem_ofPred_eq, indexWeight_mapDomain] at hMemOne ⊢
    exact ha.trans hMemOne
  · simp only [SetLike.mem_coe, weightAtMost, mem_restrictSupport_iff] at h2 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have hMemTwo := h2 he
    simp only [Set.mem_ofPred_eq, indexWeight_mapDomain] at hMemTwo ⊢
    exact hMemTwo.trans hb
  · simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
    exact congrArg (fun g => aeval g P) (funext fun v => by simp [mapCoordIdx, h])

section HasPointExpansion
variable {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

private theorem evaluatedFiltration_mul_le (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S) (a b : ℝ) :
    evalSpace p K n w a * evalSpace p K n w b ≤ evalSpace p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hAssume2 p K n η S w).2.2.1 a b _ _ hy hz

private theorem mul_mem_mul_evaluatedFiltration (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S)
    (M : Submodule K S) {a b : ℝ} {y z : S} (hy : y ∈ M * evalSpace p K n w a)
    (hz : z ∈ evalSpace p K n w b) : z * y ∈ M * evalSpace p K n w (a + b) := by
  have h1 : z * y ∈ evalSpace p K n w b * (M * evalSpace p K n w a) := Submodule.mul_mem_mul hz hy
  rw [mul_left_comm] at h1
  have h2 : evalSpace p K n w b * evalSpace p K n w a ≤ evalSpace p K n w (a + b) := by
    rw [add_comm a b]
    exact evaluatedFiltration_mul_le hAssume2 w b a
  exact mul_le_mul' le_rfl h2 h1

private theorem mul_evaluated_filtration_mono (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S)
    {M M' : Submodule K S} {a b : ℝ} (hM : M ≤ M') (hab : a ≤ b) :
    M * evalSpace p K n w a ≤ M' * evalSpace p K n w b :=
  mul_le_mul' hM ((hAssume2 p K n η S w).1 hab)

private theorem weightedSpanBound_mono5 (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S) {c c' : ℝ}
    (hc : c ≤ c') {a : WittVector p S} (ha : WittWeightBound p K n w c a) : WittWeightBound p K n w c' a := by
  intro j hj
  refine (hAssume2 p K n η S w).1 ?_ (ha j hj)
  gcongr

private theorem weightedSpanBound_map_algebraMap (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S) (b : WittVector p K) :
    WittWeightBound p K n w 0 (WittVector.map (algebraMap K S) b) := by
  intro j _
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (hAssume2 p K n η S w).2.1

private theorem weightedSpanBound_pow3 (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S) {c : ℕ}
    {a : WittVector p S} (ha : WittWeightBound p K n w c a) (e : ℕ) :
    WittWeightBound p K n w (e * c : ℕ) (a ^ e) := by
  obtain ⟨-, -, -, -, hint, -, hmul, -⟩ := hAssume2 p K n η S w
  induction e with
  | zero => simpa using hint 1
  | succ e ih =>
    rw [pow_succ, show (e + 1) * c = e * c + c by ring]
    exact hmul _ _ _ _ ih ha

private theorem witt_span_bound_eval_polynomial (hAssume2 : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S) {ι : Type}
    {c d : ℕ} (x : ι → WittVector p S) (hx : ∀ l, WittWeightBound p K n w c (x l))
    (f : MvPolynomial ι (WittVector p K)) (hf : f.totalDegree ≤ d) :
    WittWeightBound p K n w (d * c : ℕ) (evalWittPolynomial p K x f) := by
  classical
  obtain ⟨-, -, -, -, hint, hAddRelation, hmul, -⟩ := hAssume2 p K n η S w
  have hBaseCase : WittWeightBound p K n w (d * c : ℕ) 0 :=
    weightedSpanBound_mono5 hAssume2 w (by positivity) (by simpa using hint 0)
  rw [evalWittPolynomial, coe_eval₂Hom, eval₂_eq]
  refine Finset.sum_induction _ (WittWeightBound p K n w (d * c : ℕ)) (fun a b ha hb => (hAddRelation _ a b ha hb).1)
    hBaseCase fun s hs => ?_
  have key : ∀ t : Finset ι, WittWeightBound p K n w ((∑ i ∈ t, s i) * c : ℕ) (∏ i ∈ t, x i ^ s i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hint 1
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, add_mul]
      exact hmul _ _ _ _ (weightedSpanBound_pow3 hAssume2 w (hx a) (s a)) ih
  have h1 := hmul 0 _ _ _ (by simpa using weightedSpanBound_map_algebraMap hAssume2 w (f.coeff s)) (key s.support)
  refine weightedSpanBound_mono5 hAssume2 w ?_ h1
  have hs' : (∑ i ∈ s.support, s i) ≤ d := (le_totalDegree hs).trans hf
  have : (∑ i ∈ s.support, s i) * c ≤ d * c := Nat.mul_le_mul_right c hs'
  exact_mod_cast (by omega : 0 + (∑ i ∈ s.support, s i) * c ≤ d * c)

end HasPointExpansion

omit [Fact p.Prime] in
private theorem totalDegree_pderiv_le8 {σ R : Type} [CommRing R] (P : MvPolynomial σ R) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub (fun _ _ _ => Nat.zero_le _)
    |>.trans' (Finset.sum_le_sum fun j _ => by simp)

omit [Fact p.Prime] in
private theorem twice_sum_slot_degree_le_index2 {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (I : WittMultiIndex fun _ : κ => m + 1) : 2 * ∑ a, slotDegree p I a ≤ index p m Γ I := by
  simp only [slotDegree, index, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hj : v.1.2 < m + 1 := v.2
  have h2 : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := by gcongr

omit [Fact p.Prime] in
private theorem coeff_eval_eq_sum_support {m : ℕ} {ι κ S : Type} [CommRing S]
    (y : CoordinateFamily p ι (CoordPolynomial S fun _ : κ => m + 1)) (P : CoordPolynomial S fun _ : ι => m + 1)
    (I : WittMultiIndex fun _ : κ => m + 1) :
    (ev S (fun _ : ι => m + 1) y P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S (fun _ : ι => m + 1) y (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  have h : monomial I' (P.coeff I') = P.coeff I' • monomial I' (1 : S) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]

private theorem combined_cost_le_tenth_power (c k : ℕ) :
    (c + k + 2) ^ 6 + (k * c + c) * k + (c + k + 2) ^ 4 ≤ (c + k + 2) ^ 10 := by
  set N := c + k + 2 with hN
  have h2 : 2 ≤ N := by omega
  have e1 : (k * c + c) * k ≤ N ^ 6 := by
    have : (k * c + c) * k = (k + 1) * c * k := by ring
    rw [this]
    calc (k + 1) * c * k ≤ N * N * N := by gcongr <;> omega
      _ = N ^ 3 := by ring
      _ ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e2 : N ^ 4 ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hExpEqPow2 : 3 * N ^ 6 ≤ N ^ 10 := by
    have : 3 ≤ N ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
    calc 3 * N ^ 6 ≤ N ^ 4 * N ^ 6 := Nat.mul_le_mul_right _ this
      _ = N ^ 10 := by ring
  omega

private theorem substitution_index_trichotomy {q θ t k a b u i s : ℕ} (hq : 0 < q) (hTLeK : t ≤ k)
    (hab : a + b ≤ i + s + u)
    (hi : i < (θ + 1) * q) (hs : s + 3 * q ≤ t * q) :
    q ≤ u ∨ (b + q ≤ t * q ∧ a ≤ (θ + k + 1) * q) ∨ a < θ * q := by
  have hk : t * q ≤ k * q := Nat.mul_le_mul_right q hTLeK
  have e1 : (θ + 1) * q = θ * q + q := by ring
  have e2 : (θ + k + 1) * q = θ * q + k * q + q := by ring
  rw [e1] at hi
  rw [e2]
  omega

theorem witt_substitution_bound_reduction : DirectionalSegmentAssembly := by
  intro hAssume2 hB hT hS p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v A w 𝔅 I hΓ hk hTLeK
    hρ hQ hxv hg affine_height_le_projection_add_const hOrdInjective hI hA
  have hPowPos23 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hPowPos : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hPowPos23
  rw [hT p m Γ θ k ((c + k + 2) ^ 4) K S σ ν κ η ρ Q x g v w I hΓ hk hρ hQ hg hI,
    coeff_eval_eq_sum_support]
  refine Submodule.sum_mem _ fun I' _ => ?_
  have hsub := hS p m Γ θ c k K S σ ν κ η ρ x v A w I' I hΓ hk hρ hxv hI
  obtain ⟨-, -, -, -, hint, hAddRelation, hmul, hSpec⟩ := hAssume2 p K (m + 1) η S w
  have hτ : ∀ i, WittWeightBound p K (m + 1) w ((k * c + c : ℕ) : ℝ) (derivJacobian p ρ x v A i) := by
    intro i
    unfold derivJacobian
    refine Finset.sum_induction _ (WittWeightBound p K (m + 1) w ((k * c + c : ℕ) : ℝ))
      (fun a b ha hb => (hAddRelation _ a b ha hb).1)
      (weightedSpanBound_mono5 hAssume2 w (by positivity) (by simpa using hint 0)) fun l _ => ?_
    exact hmul (k * c) c _ _ (witt_span_bound_eval_polynomial hAssume2 w x (fun l => (hxv l).1) _
      ((totalDegree_pderiv_le8 _ _).trans (hρ i.1))) ((hxv l).2 i.2)
  have hSlotSum := twice_sum_slot_degree_le_index2 (p := p) hΓ I
  have hsplit := Finset.sum_compl_add_sum A (fun a => slotDegree p I a)
  have hPowLe : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have e1 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have e2 : (θ + k + 1) * p ^ m = θ * p ^ m + k * p ^ m + p ^ m := by ring
  have hNatBound : ((c + k + 2) ^ 6 : ℕ) + ((k * c + c) * k : ℕ) + ((c + k + 2) ^ 4 : ℕ) ≤
      ((c + k + 2) ^ 10 : ℕ) := combined_cost_le_tenth_power c k
  have hRealBound : (((c + k + 2) ^ 6 : ℕ) : ℝ) + ((k * c + c : ℕ) : ℝ) * k +
      (((c + k + 2) ^ 4 : ℕ) : ℝ) ≤ (((c + k + 2) ^ 10 : ℕ) : ℝ) := by exact_mod_cast hNatBound
  rw [← LinearMap.mulLeft_apply (R := K) (A := S), ← Submodule.mem_comap]
  refine SetLike.le_def.mp (iSup₂_le fun U hU => ?_) hsub
  intro e he
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
  obtain ⟨hULower, hUUpper⟩ := hU
  have hULe : U ≤ k * p ^ m := by omega
  have hUDivLe : (U : ℝ) / (p : ℝ) ^ m ≤ k := by
    rw [div_le_iff₀ hPowPos]
    exact_mod_cast hULe
  have heMem : e ∈ evalSpace p K (m + 1) w (((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) +
      (((c + k + 2) ^ 4 : ℕ) : ℝ)) := by
    refine (mul_le_mul' ?_ le_rfl |>.trans (evaluatedFiltration_mul_le hAssume2 w _ _)) he
    exact (Submodule.map_mono inf_le_right).trans (hSpec _ _ _ _ hτ)
  have hMulLe : ((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) ≤ ((k * c + c : ℕ) : ℝ) * k :=
    mul_le_mul_of_nonneg_left hUDivLe (by positivity)
  rcases substitution_index_trichotomy hPowPos23 hTLeK hULower hI hA with h1 | ⟨h2, h3⟩ | h3
  ·
    have hIndexLe : index p m Γ I' ≤ (θ + k + 1) * p ^ m := by omega
    have hc := hB p m Γ θ c k ((θ + k + 1) * p ^ m) K S σ ν η ρ Q x g w I' hΓ hk hQ
      (fun l => (hxv l).1) hg hIndexLe
    have heMem2 : e ∈ positiveFilteredSpan p K (m + 1) k (fun i : ν × Option A =>
        i.2.elim (evalWittPolynomial p K x (ρ i.1)) fun a => ∑ l, evalWittPolynomial p K x (pderiv l (ρ i.1)) * v l a) *
        evalSpace p K (m + 1) w (((c + k + 2) ^ 4 : ℕ) : ℝ) := by
      have hinj : Function.Injective (fun i : ν × A => (i.1, (some i.2 : Option A))) := by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        rw [h.1, h.2]
      have hOneLeDiv : (1 : ℝ) ≤ (U : ℝ) / (p : ℝ) ^ m := by
        rw [le_div_iff₀ hPowPos, one_mul]
        exact_mod_cast h1
      have hle : directionalDerivativeExactSpan p m ρ x v A U ≤ positiveFilteredSpan p K (m + 1) k (fun i : ν × Option A =>
          i.2.elim (evalWittPolynomial p K x (ρ i.1)) fun a =>
            ∑ l, evalWittPolynomial p K x (pderiv l (ρ i.1)) * v l a) := by
        unfold directionalDerivativeExactSpan positiveFilteredSpan
        exact eval_weight_interval_le_reindex K (m + 1) _ hinj (derivJacobian p ρ x v A) _
          (fun i => by simp [derivJacobian]) hOneLeDiv hUDivLe
      exact mul_evaluated_filtration_mono hAssume2 w hle le_rfl he
    have := mul_mem_mul_evaluatedFiltration hAssume2 w _ heMem2 hc
    refine mul_evaluated_filtration_mono hAssume2 w le_sup_right ?_ this
    have h0 : (0 : ℝ) ≤ ((k * c + c : ℕ) : ℝ) * k := by positivity
    linarith
  ·
    have hc := hOrdInjective I' h3 h2
    have := mul_mem_mul_evaluatedFiltration hAssume2 w _ hc heMem
    rw [mul_comm e] at this
    refine mul_evaluated_filtration_mono hAssume2 w ?_ ?_ this
    · refine le_trans ?_ le_sup_right
      exact eval_weight_interval_le_reindex K (m + 1) (fun i : ν => (i, (none : Option A)))
        (fun i j h => (Prod.mk.inj h).1) _ _ (fun i => by simp) le_rfl le_rfl
    · linarith
  ·
    have hc := affine_height_le_projection_add_const I' h3
    have := mul_mem_mul_evaluatedFiltration hAssume2 w _ hc heMem
    rw [mul_comm e] at this
    exact mul_evaluated_filtration_mono hAssume2 w le_sup_left (by linarith) this

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

namespace ActiveKeyBoundReduction

theorem weighted_sum_eq_indexWeight {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : WittMultiIndex dep) :
    ∑ l, slotDegree p b l = Finsupp.weight (fun v : CoordIndex dep => p ^ v.1.2) b := by
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem sub_mul_slot_degree_sum_le_index {p m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : WittMultiIndex fun _ : κ => m + 1) :
    (Γ - 2 * m) * ∑ l, slotDegree p I l ≤ index p m Γ I := by
  rw [weighted_sum_eq_indexWeight]
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hvLt : v.1.2 < m + 1 := v.2
  calc (Γ - 2 * m) * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * (Γ - 2 * m)) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))

theorem isStageIndex_of_slot_sum_le {s r : ℕ} {φ : Type} (P : Wiring s r φ) {p m W T θ g : ℕ}
    (hnum : P.CutParameters W T θ g)
    (I : WittMultiIndex fun _ : Fin (s + r) => m + 1) (hN : ∑ k, slotDegree p I k ≤ ((s + r - 1) * T + 3) * p ^ m) :
    P.IsStageIndex p m T P.j₁ I := by
  obtain ⟨hj1, hjs, -, -, -, -, a, ha, hG⟩ := hnum
  unfold Wiring.IsStageIndex
  by_cases h1 : ∃ k, T * p ^ m ≤ slotDegree p I k
  · exact Or.inl h1
  by_cases h2 : ∑ k : Fin (s + r) with P.j₁ ≤ k.val,
      slotDegree p I k + P.y P.j₁ * p ^ m < (s + r - P.j₁) * T * p ^ m
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  push Not at h1 h2
  set q := p ^ m with hq
  set L := Finset.univ.filter fun k : Fin (s + r) => k.val < P.j₁ with hL
  set U := Finset.univ.filter fun k : Fin (s + r) => P.j₁ ≤ k.val with hU
  have hLc : L.card = P.j₁ := by rw [hL, Fin.card_filter_val_lt]; omega
  have hUEq : U = Finset.univ.filter fun k : Fin (s + r) => ¬ k.val < P.j₁ := by
    rw [hU]; simp only [not_lt]
  have hUc : U.card = s + r - P.j₁ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (s + r))))
      (fun k : Fin (s + r) => k.val < P.j₁)
    rw [← hL, ← hUEq, hLc, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsplit : ∑ k ∈ L, slotDegree p I k + ∑ k ∈ U, slotDegree p I k = ∑ k, slotDegree p I k := by
    rw [hUEq, hL]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  set X : ℤ := ∑ k ∈ L, ((T * q : ℕ) - (slotDegree p I k : ℤ)) with hDef8
  have hX : X = (P.j₁ : ℤ) * T * q - ∑ k ∈ L, (slotDegree p I k : ℤ) := by
    rw [hDef8, Finset.sum_sub_distrib, Finset.sum_const, hLc]; push_cast; ring
  have hSlotBound : ((T : ℤ) - 3 - P.y P.j₁) * q ≤ X := by
    have e1 : ((∑ k ∈ L, slotDegree p I k : ℕ) : ℤ) + ((∑ k ∈ U, slotDegree p I k : ℕ) : ℤ) =
        ((∑ k, slotDegree p I k : ℕ) : ℤ) := by
      exact_mod_cast hsplit
    have e2 : ((s + r - P.j₁) * T * q : ℕ) ≤ ((∑ k ∈ U, slotDegree p I k + P.y P.j₁ * q : ℕ) : ℤ) := by
      exact_mod_cast h2
    have hExpEqPow2 : ((∑ k, slotDegree p I k : ℕ) : ℤ) ≤ (((s + r - 1) * T + 3) * q : ℕ) := by exact_mod_cast hN
    have c1 : ((s + r - P.j₁ : ℕ) : ℤ) = (s : ℤ) + r - P.j₁ := by
      push_cast [show P.j₁ ≤ s + r by omega]; ring
    have c2 : ((s + r - 1 : ℕ) : ℤ) = (s : ℤ) + r - 1 := by
      push_cast [show 1 ≤ s + r by omega]; ring
    push_cast [c1, c2] at e1 e2 hExpEqPow2
    rw [hX]
    linarith
  have hsum : ∑ k, ((P.σ P.j₁ k : ℤ) * slotDegree p I k) =
      (T * q : ℤ) * ∑ k, (P.σ P.j₁ k : ℤ) - ∑ k,
          (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (slotDegree p I k : ℤ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; push_cast; ring_nf
  have affine_height_le_projection_add_const : (a : ℤ) * X ≤ ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (slotDegree p I k : ℤ)) := by
    have hnn : ∀ k, (0 : ℤ) ≤ (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (slotDegree p I k : ℤ)) := fun k => by
      have := h1 k; push_cast; nlinarith
    calc (a : ℤ) * X = ∑ k ∈ L, (a : ℤ) * ((T * q : ℕ) - (slotDegree p I k : ℤ)) := by
          rw [hDef8, Finset.mul_sum]
      _ ≤ ∑ k ∈ L, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (slotDegree p I k : ℤ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k.val < P.j₁ := (Finset.mem_filter.1 hk).2
        have := h1 k
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha k hk') (by push_cast; linarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hnn k
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have hPowPos23 : (0 : ℤ) ≤ q := by positivity
  have h3 : (a : ℤ) * (((T : ℤ) - 3 - P.y P.j₁) * q) ≤ a * X := mul_le_mul_of_nonneg_left hSlotBound ha0
  have hG' : ((T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a : ℕ) : ℤ) * q ≤
      ((P.G P.j₁ + T * a : ℕ) : ℤ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hG) hPowPos23
  zify
  push_cast at hG' hsum affine_height_le_projection_add_const ⊢
  rw [hsum]
  linarith

theorem slot_sum_le_of_index_lt_threshold {p m D T Γ θ' n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (hD : D + 1 ≤ T)
    (hΓ : Γ = stageWeightParameter m D n) (hθ : θ' ≤ stageThresholdBound m D n) (I : WittMultiIndex fun _ : κ => m + 1)
    (hI : index p m Γ I < (θ' + 1) * p ^ m) : ∑ k, slotDegree p I k ≤ ((n - 1) * T + 3) * p ^ m := by
  set E := (n - 1) * (D + 1) with hE
  have hsplit : 2 * m * (E + 3) = 2 * m * (E + 2) + 2 * m := by ring
  have hG : Γ - 2 * m = 2 * m * (E + 2) + 2 := by
    rw [hΓ, stageWeightParameter, ← hE, hsplit]; omega
  have hlast : θ' + 1 ≤ (E + 3) * (Γ - 2 * m) := by
    have h0 : θ' + 1 ≤ Γ * (E + 1) + 1 := by
      have : stageThresholdBound m D n = Γ * (E + 1) := by rw [stageThresholdBound, hΓ]
      omega
    have hGammaEq : Γ = 2 * m * (E + 3) + 2 := by rw [hΓ, stageWeightParameter]
    rw [hG]
    refine h0.trans ?_
    rw [hGammaEq]
    nlinarith
  have h1 := sub_mul_slot_degree_sum_le_index (p := p) (Γ := Γ) I
  have h2 : (Γ - 2 * m) * ∑ k, slotDegree p I k < (Γ - 2 * m) * ((E + 3) * p ^ m) := by
    calc (Γ - 2 * m) * ∑ k, slotDegree p I k < (θ' + 1) * p ^ m := lt_of_le_of_lt h1 hI
      _ ≤ (E + 3) * (Γ - 2 * m) * p ^ m := Nat.mul_le_mul_right _ hlast
      _ = (Γ - 2 * m) * ((E + 3) * p ^ m) := by ring
  have h3 := (Nat.lt_of_mul_lt_mul_left h2).le
  refine h3.trans (Nat.mul_le_mul_right _ ?_)
  have : E ≤ (n - 1) * T := Nat.mul_le_mul_left _ hD
  omega

theorem cube_mul_succ_le_fifth_power {g k θ' : ℕ} (hk : θ' ≤ k) : (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : θ' + 1 ≤ (g + k + 2) ^ 2 := le_trans (by omega : θ' + 1 ≤ g + k + 2)
      (Nat.le_self_pow (by norm_num) _)
  calc (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 3 * (g + k + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (g + k + 2) ^ 5 := by rw [← pow_add]

end ActiveKeyBoundReduction

open ActiveKeyBoundReduction in
theorem active_key_bound_reduction : ActiveKeyBoundReduction := by
  intro hAssume2 hL2 hInO hDomainAux hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 hC hΓ hθ hk
      hVanish2 I hI
  have hjs : P.j₁ ≤ s := hC.cut_parameter_bounds.2.1
  obtain ⟨M, -, hcSpec, hMSpec⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨P.j₁, by omega⟩ hC
  have hStageInv : P.auxiliary z P.j₁ * M = 1 := hcSpec
  have hGammaGe : 2 * m + 1 ≤ Γ := by
    have : 2 * m ≤ 2 * m * ((s + r - 1) * (D + 1) + 3) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hΓ, stageWeightParameter]; omega
  obtain ⟨towerBound, hPowerBound, hEval⟩ := hL2 p m Γ K (Fin (s + r)) (Fin s ⊕ Fin r) (by omega)
  have hShiftCoeff : (shift p m z.x Q).coeff I = (segmentPoint p m z.x (P.auxiliary z P.j₁ * M) Q).coeff I := by
    rw [hStageInv, hInO]
  rw [hShiftCoeff, (hEval S M I).1 _ z.x (P.auxiliary z P.j₁) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  by_cases h0 : towerBound I' I = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h0)
  obtain ⟨-, -, hind⟩ := hPowerBound I' I b hb
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hmem : (segmentPoint p m z.x (P.auxiliary z P.j₁) Q).coeff I' ∈ 𝔅 :=
    hVanish2 ⟨I', hI', isStageIndex_of_slot_sum_le P hC.cut_parameter_bounds I' (slot_sum_le_of_index_lt_threshold hC.degree_lt hΓ hθ I' hI'), rfl⟩
  have hSlotSumLe : ∑ l, slotDegree p I l ≤ (θ' + 1) * p ^ m := by
    have := sub_mul_slot_degree_sum_le_index (p := p) (Γ := Γ) I
    have h1 : 1 ≤ Γ - 2 * m := by omega
    nlinarith
  have hd : towerBound I' I ∈ weightAtMost p _ K 1 ((θ' + 1 : ℕ) : ℝ) := by
    refine hDomainAux p m K (Fin (s + r) × (Fin s ⊕ Fin r)) (towerBound I' I) (θ' + 1) fun b' hb' => ?_
    obtain ⟨-, hSlotBound2, -⟩ := hPowerBound I' I b' hb'
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [hSlotBound2] using hSlotSumLe
  have hJ1 : ev K _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) (towerBound I' I) ∈
      evalSpace p K (m + 1) (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) ((θ' + 1 : ℕ) : ℝ) :=
    Submodule.mem_map_of_mem hd
  have hJ2 := (hAssume2 p K (m + 1) η S w).2.2.2.2.2.2.2 _
      (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2)
    ((g + 2) ^ 3) ((θ' + 1 : ℕ) : ℝ) (fun q => hMSpec q.1 q.2) hJ1
  have hle : (((g + 2) ^ 3 : ℕ) : ℝ) * ((θ' + 1 : ℕ) : ℝ) ≤ (((g + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]; exact_mod_cast cube_mul_succ_le_fifth_power (by omega)
  exact Submodule.mul_mem_mul hmem ((hAssume2 p K (m + 1) η S w).1 hle hJ2)

end ArithmeticCore.FixedDegree2

end
