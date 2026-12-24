/- Reading edition
Larger size bounds and weaker pointwise conditions preserve the
polynomial data. The proof estimates Witt polynomial evaluations
in filtered spans and controls the growth of iterated heights.
-/

import P.Arithmetic.D.DoubleExponentialCutBounds
import P.Arithmetic.R.RelativeHeightInequalityAndDescent

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial NumberField Module AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta HeightElimination
open ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2 ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.One (lead LeadingMinorPivotBounds BorderedMinorLinearCombination factorialBound)
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open StatementData (ht)
open Fintype (card)

namespace SmallParameterEstimate

theorem bounded_mono165 {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : Bounded2 g Q) (hg : g ≤ g') :
    Bounded2 g' Q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem size_mono29 {σ : Type} {r : ℕ} {𝓛 : RationalPolynomialData σ r} {g g' : ℕ} (h : 𝓛.Size2 g) (hg : g ≤ g') :
    𝓛.Size2 g' :=
  ⟨h.1.trans hg, fun i => bounded_mono165 (h.2.1 i) hg, fun i => bounded_mono165 (h.2.2 i) hg⟩

theorem auxiliary_polynomial_size_mono {γ ι ζ φ μ κ : Type} {𝒜 : IsBasis2 γ ι ζ φ μ κ} {g g' : ℕ} (h : 𝒜.Size2 g)
    (hg : g ≤ g') :
    𝒜.Size2 g' :=
  ⟨bounded_mono165 h.1 hg, fun j f i => bounded_mono165 (h.2.1 j f i) hg, fun j f =>
      bounded_mono165 (h.2.2.1 j f) hg,
    fun i => bounded_mono165 (h.2.2.2 i) hg⟩

variable {s r : ℕ} {φ R : Type} [CommRing R] {P : Wiring s r φ} {z : SystemData2 s r φ R}

theorem parameter_size_mono {W T θ g g' : ℕ} (h : P.CutParameters W T θ g) (hg : g ≤ g') : P.CutParameters W T θ g' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j =>
      ⟨(h.2.2.2.2.1 j).1.trans hg, fun k => ((h.2.2.2.2.1 j).2 k).trans hg⟩,
    h.2.2.2.2.2⟩

theorem energy_bound_with_mono {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.HoldsOnWiringData z q) : P.HoldsOnWiringData z q' :=
  ⟨fun l => hq _ (h.1 l), fun a => ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j => ⟨hq _ (h.2.2 j).1, fun f i => hq _ ((h.2.2 j).2 f i)⟩⟩

omit [CommRing R] in
theorem coordinate_bound_with_mono {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.allEntriesSatisfy z q) :
    P.allEntriesSatisfy z q' :=
  ⟨fun l => ⟨hq _ (h.1 l).1, fun k => hq _ ((h.1 l).2 k)⟩, fun a =>
      ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j f i => hq _ (h.2.2 j f i)⟩

theorem beta_ne_zero {F : Type} [Field F] {P : Wiring s r φ} {z : SystemData2 s r φ F} {D W T e t : ℕ}
    (hz : P.AdmissibleScale z D W T e t) (hu : P.HoldsOnWiringData z (· ≠ 0)) (j : Option (Fin (s + 1))) (f : φ) :
        z.β j f ≠ 0 := by
  rcases j with _ | j
  · rw [(hz.2 f).2.1]; exact pow_ne_zero _ (hu.1 _)
  · intro h0
    have hj := ((hz.2 f).2.2 j).2.2.2
    rw [h0, zero_mul, zero_mul] at hj
    refine (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hu.1 l))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (hu.2.2 j).2 f i))) hj.symm

theorem index_card_add_one_le {s r K : ℕ} (hK : s + r ≤ K) : card (SystemVarIndex s r) + 1 ≤ 5 * (K + 1) ^ 2 := by
  simp only [SystemVarIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  nlinarith

theorem combined_size_le {K s r l D W len tableSize width14 countBound2 Y : ℕ} (hK : s + r ≤ K)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (hlen : len ≤ 10 * (2 ^ l + 1) * ((s + r + 1) * (D + 2)) ^ 3)
    (hIotaLe : tableSize ≤ (width14 + 1) * (s + r + 2) ^ 3)
    (hGammaLe16 : width14 ≤ (W + 2) ^ (4 * K)) (hThetaLe15 : countBound2 + 1 ≤ 5 * (K + 1) ^ 2) :
    2 ^ l + 1 + len + tableSize + r * (s + 1) + (s + 1 + 1) * (width14 + 1) * (countBound2 + 1) ≤ Y := by
  have c1 : len ≤ 10 * (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 := hlen.trans (by gcongr)
  have c2 : tableSize ≤ ((W + 2) ^ (4 * K) + 1) * (K + 2) ^ 3 := hIotaLe.trans (by gcongr)
  have hProdLe : r * (s + 1) ≤ K * (K + 1) := by gcongr <;> omega
  have hTripleProductLe : (s + 1 + 1) * (width14 + 1) * (countBound2 + 1) ≤
      (K + 2) * ((W + 2) ^ (4 * K) + 1) * (5 * (K + 1) ^ 2) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hThetaLe15
  have hX : 2 ^ l + 1 ≤ (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 :=
    Nat.le_mul_of_pos_right _ (pow_pos (by positivity) _)
  rw [hY]
  linarith

theorem total_degree_subst_le {π ι R : Type} [CommRing R] (c : π → R) (P : MvPolynomial (π ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  unfold subst
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι R)) (P.coeff a) =
      C ((P.coeff a : R)) by simp, totalDegree_C, zero_add]
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree ha)
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun v _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  rcases v with v | v
  · simp [totalDegree_C]
  · have hX : (X v : MvPolynomial ι R).totalDegree ≤ 1 := by
      rcases subsingleton_or_nontrivial R with h | h
      · simp [Subsingleton.elim (X v : MvPolynomial ι R) 0]
      · simp [totalDegree_X]
    simpa using Nat.mul_le_mul_left (a (Sum.inr v)) hX

theorem map_subst2 {π ι R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : π → R)
    (P : MvPolynomial (π ⊕ ι) ℤ) : (subst c P).map f = subst (fun g => f (c g)) P := by
  unfold subst
  have : (MvPolynomial.map f).comp (aeval (R := ℤ)
      (Sum.elim (fun k => C (c k)) (X : ι → MvPolynomial ι R))).toRingHom
      = (aeval (R := ℤ) (Sum.elim (fun k => C (f (c k)))
          (X : ι → MvPolynomial ι R'))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · simp
    · rcases v with v | v <;> simp
  exact congrArg (fun φ : MvPolynomial (π ⊕ ι) ℤ →+* MvPolynomial ι R' => φ P) this

theorem map_polynomial_system {σ ν R R' : Type} [Fintype ν] [DecidableEq ν] [CommRing R] [CommRing R']
    (f : R →+* R')
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) : (jacobianDet9 ρ).map f = jacobianDet9 fun i => (ρ i).map f := by
  unfold jacobianDet9
  rw [show (MvPolynomial.map f) _ = (MvPolynomial.map f : MvPolynomial (σ ⊕ ν) R →+* _) _ from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [pderiv_map]

section Span
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

theorem witt_span_bound_mono (hL : PeriodRepresentation.weightedSpanLawsStatement) {c c' : ℕ} {a : WittVector p S}
    (h : WittWeightBound p K n w c a)
    (hc : c ≤ c') : WittWeightBound p K n w c' a := fun j hj => by
  have hle : (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤
      (c' : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
    gcongr
  exact (hL p K n η S w).1 hle (h j hj)

private theorem witt_span_bound_int_cast (hL : PeriodRepresentation.weightedSpanLawsStatement) (c : ℕ) (m : ℤ) :
    WittWeightBound p K n w c (m : WittVector p S) :=
  witt_span_bound_mono hL (c := 0) (by simpa using (hL p K n η S w).2.2.2.2.1 m) (Nat.zero_le c)

private theorem witt_span_bound_map_base (hL : PeriodRepresentation.weightedSpanLawsStatement) (a : WittVector p K) :
    WittWeightBound p K n w ((0 : ℕ) : ℝ) (WittVector.map (algebraMap K S) a) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
  refine Submodule.smul_mem _ _ ?_
  simpa using (hL p K n η S w).2.1

private theorem witt_span_bound_mul (hL : PeriodRepresentation.weightedSpanLawsStatement) {c c' : ℕ} {a b : WittVector p S}
    (ha : WittWeightBound p K n w c a)
    (hb : WittWeightBound p K n w c' b) : WittWeightBound p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

private theorem witt_span_bound_sum (hL : PeriodRepresentation.weightedSpanLawsStatement) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, WittWeightBound p K n w c (f i)) : WittWeightBound p K n w c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (WittWeightBound p K n w c)
      (fun _ _ ha hb => ((hL p K n η S w).2.2.2.2.2.1 c _ _ ha hb).1)
    (by simpa using witt_span_bound_int_cast hL (w := w) c 0) h

private theorem witt_span_bound_pow (hL : PeriodRepresentation.weightedSpanLawsStatement) {c : ℕ} {a : WittVector p S}
    (ha : WittWeightBound p K n w c a) (m : ℕ) :
    WittWeightBound p K n w (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using witt_span_bound_int_cast hL (w := w) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact witt_span_bound_mul hL ih ha

private theorem witt_span_bound_prod (hL : PeriodRepresentation.weightedSpanLawsStatement) {ι : Type} [DecidableEq ι] (s : Finset ι)
    (c : ι → ℕ)
    (f : ι → WittVector p S) (h : ∀ i ∈ s, WittWeightBound p K n w (c i) (f i)) :
    WittWeightBound p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using witt_span_bound_int_cast hL (w := w) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_span_bound_mul hL (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Span

theorem witt_span_bound_mul_eval (hL : PeriodRepresentation.weightedSpanLawsStatement) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    {S : Type}
    [CommRing S] [Algebra K S] (n : ℕ) {γ ι : Type} (c : γ → WittVector p K)
        (x : ι → WittVector p S)
    (E : WittVector p S) (A : MvPolynomial (γ ⊕ ι) ℤ) :
    WittWeightBound p K n (fun o : Option ι => o.elim E x) ((A.totalDegree + 1 : ℕ) : ℝ)
      (E * evalParamsVars (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
  classical
  set w : Option ι → WittVector p S := fun o => o.elim E x
  have hWeight : ∀ v : γ ⊕ ι, WittWeightBound p K n w ((1 : ℕ) : ℝ)
      (Sum.elim (fun g => WittVector.map (algebraMap K S) (c g)) x v) := by
    rintro (g | l)
    · exact witt_span_bound_mono hL (witt_span_bound_map_base hL (c g)) zero_le_one
    · exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 (some l)
  have hA : WittWeightBound p K n w (A.totalDegree : ℝ)
      (evalParamsVars (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
    unfold evalParamsVars
    rw [coe_eval₂Hom, eval₂_eq]
    refine witt_span_bound_sum hL _ _ fun d hd => ?_
    refine witt_span_bound_mono hL (c := 0 + ∑ i ∈ d.support, d i * 1)
      (witt_span_bound_mul hL (witt_span_bound_int_cast hL _ _)
          (witt_span_bound_prod hL _ _ _ fun i _ => witt_span_bound_pow hL (hWeight i) _)) ?_
    simpa [Finsupp.sum] using le_totalDegree hd
  rw [add_comm]
  exact witt_span_bound_mul hL (by exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 none) hA

theorem polynomial_weight_bound_mono {p : ℕ} [Fact p.Prime] {m : ℕ} {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν]
    {ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)} {θ k k' : ℕ} {Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ ν)}
    (h : JacobianMultipleInThickening p m ρ θ k Q) (hk : k ≤ k') : JacobianMultipleInThickening p m ρ θ k' Q := by
  obtain ⟨E, hE, hQ⟩ := h
  have hd : ∀ {ι : Type} (dep : ι → ℕ), weightAtMost p dep K 1 (k : ℝ) ≤ weightAtMost p dep K 1 (k' : ℝ) := fun dep =>
    restrictSupport_mono K (Set.ofPred_subset_ofPred.2 fun _ ha => le_trans ha (Nat.cast_le.2 hk))
  refine ⟨E, hE.trans hk, mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (hd _))) (hd _) hQ⟩

end SmallParameterEstimate

open SmallParameterEstimate SmallParameterEstimate.CutParameters in
theorem small_component : SmallParameterEstimate := by
  intro hSL hFoundation hSpan hAuxiliaryPolynomials hFixedDegree hPlain hPairConstruction hChain F _ _ K k L s r 𝓛 c x V A J hk hKLe hs hr hK
      hParams26 hHeightBound53 hIndexJ hHeightEq7
  by_contra hno
  obtain ⟨auxSize, hyA⟩ : ∃ n, n = 2 * L + 40 * (K + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ n, n = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * auxSize := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ n, n = l + 10 * K + 10 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n, n = K * 2 ^ l * (l + 10 * K + 10) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ n, n = l + K * (10 * K + 15 + auxSize) + 1 := ⟨_, rfl⟩
  obtain ⟨typeSize, hTypeSize⟩ : ∃ n, n = K * (K * (10 * K + 15 + auxSize) + auxSize + 5) + 3 := ⟨_, rfl⟩
  obtain ⟨hK1, hSpecialization, hDT, hApproximation, hKW, hθ, hT3, hB, hDegreeAux⟩ :=
      cut_parameter_bounds hk hKLe hs hr hK hyA hl hD hW hT hTypeSize
  obtain ⟨blockSize, hBlockSize⟩ : ∃ n, n = W + 2 ^ 2 ^ L := ⟨_, rfl⟩
  obtain ⟨controlBound, hControlBound2⟩ : ∃ n, n = importedProjectiveLevelBound (2 ^ l + 2) 2 (D + 1) := ⟨_, rfl⟩
  obtain ⟨G2, hG2Eq⟩ : ∃ n, n = importedProjectiveLevelBound 0 2 blockSize := ⟨_, rfl⟩
  have hControlAssignmentLe : controlBound ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) :=
      hControlBound2 ▸ (hFoundation _).2.1 _ _
  have hSecondGLe : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2) :=
      hG2Eq ▸ hBlockSize ▸ (hFoundation _).2.1 _ _
  obtain ⟨leftX, hLeftXEq⟩ : ∃ n, n = s + r + D + W + T + controlBound + G2 + (W + 2) ^ (4 * K) + 2 ^ 2 ^ L :=
      ⟨_, rfl⟩
  obtain ⟨totalBound, hTotalBoundEq⟩ : ∃ n, n = (leftX + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l :=
      ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ n, n = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1) :=
          ⟨_, rfl⟩
  obtain ⟨qExponent, hQExponent⟩ : ∃ n, n = (totalBound + 2) ^ 100 + Y := ⟨_, rfl⟩
  obtain ⟨hTop, hTopAux⟩ := expTower hk hKLe hs hr hK hyA hl hD hW hControlAssignmentLe hSecondGLe (hT ▸ hLeftXEq) hTotalBoundEq hY hQExponent
  have hXC : leftX + 2 ≤ totalBound := by
    have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (leftX + 2); rw [hTotalBoundEq]; omega
  have hCF : totalBound + 2 ≤ qExponent := by
    have := Nat.le_self_pow (by norm_num : (100 : ℕ) ≠ 0) (totalBound + 2); rw [hQExponent]; omega
  have hQLe : qExponent + 2 ≤ 2 ^ 2 ^ mainScaleExponent K k L s :=
    (Nat.le_self_pow (pow_ne_zero _ (by norm_num)) _).trans hTop
  have hG2LeX : G2 ≤ leftX := by rw [hLeftXEq]; omega
  have hPowLeX : 2 ^ 2 ^ L ≤ leftX := by rw [hLeftXEq]; omega
  have hHtNonneg : ∀ y : F, 0 ≤ ht y := fun y =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hHeightNonneg : 0 ≤ parameterHeight c := add_nonneg zero_le_one (Finset.sum_nonneg fun g _ => hHtNonneg _)
  have hfe : 1 ≤ fieldConstant2 F := (hSL F).1 ▸ ((hSL F).2 1).1
  have hFieldConst : fieldConstant2 F ≤ logDegreeDiscScale (2 ^ mainScaleExponent K k L s) F :=
    (hSL F).1 ▸ ((hSL F).2 1).2.2 _ Nat.one_le_two_pow
  have hJNonneg : 0 ≤ J := le_trans (by have := ((hSL F).2 (2 ^ mainScaleExponent K k L s)).1; positivity) hIndexJ

  have hPowPos : 0 < 2 ^ 2 ^ L := by positivity
  have hPow2Pos : 0 < 2 ^ l := by positivity
  have hScaledLeJ : ((importedProjectiveLevelBound 0 2 blockSize : ℕ) : ℝ) * (parameterHeight c + fieldConstant2 F) ≤ J := by
    refine le_trans ?_ hIndexJ
    rw [← hG2Eq]
    have : (G2 : ℝ) ≤ ((2 ^ 2 ^ mainScaleExponent K k L s : ℕ) : ℝ) := by exact_mod_cast (by omega : G2 ≤ _)
    gcongr
  obtain ⟨e, he, hFixedDegreeSpec⟩ := hFixedDegree (2 ^ l) D
  obtain ⟨φ, hφ, P, hLengthAux, hSumMul, hPairZero⟩ :=
      hPairConstruction F K k s r D W T (r * (l - auxSize - 4)) typeSize blockSize 𝓛 c x V A J hk hs hK hDT
    hApproximation hKW hθ hT3 (hBlockSize ▸ Nat.le_add_right _ _)
            (size_mono29 hParams26 (hBlockSize ▸ Nat.le_add_left _ _)) hHeightBound53 hScaledLeJ hHeightEq7 hno
  rw [← hG2Eq] at hSumMul
  obtain ⟨z₀, a₀, b₀, hzx, hAdmissible, hUnitAux, hUnitBound, hrel, hinf, hfin, horder⟩ := hPairZero e
  replace he : e ≤ controlBound := by rw [hControlBound2]; exact he
  obtain ⟨ι, hι, 𝒜, hFamilyAux, h𝒜, hFamilySpec, hPowUpper⟩ := hPlain s r D W T (r * (l - auxSize - 4)) e G2 leftX φ P 𝓛
    (parameter_size_mono hSumMul hG2LeX) (size_mono29 hParams26 hPowLeX) (by rw [hLeftXEq]; omega)
  obtain ⟨len, hlen, weightedColumnBlocks, hBlocksAux, hBlocksSpec⟩ := hFixedDegreeSpec s r W T (r * (l - auxSize - 4)) (2 ^ l) G2 totalBound φ P
    (parameter_size_mono hSumMul (by omega)) hDT hB (by
      beta_reduce; rw [← hControlBound2]; have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (leftX + 2); omega)

  have hParamAtIndex : ∀ {R : Type} [CommRing R] (c' : 𝓛.γ → R) (i : Fin r),
      (subst c' (𝓛.ρ i)).totalDegree ≤ 2 ^ 2 ^ L :=
    fun c' i => (total_degree_subst_le c' _).trans (hParams26.2.2 i).1
  have hCA : ∀ (p : ℕ) [Fact p.Prime], qExponent < p → ∀ c', 𝒜.HasWittStageChain p (2 ^ l + 1) qExponent len weightedColumnBlocks c' := by
    intro p _ hp c' S _ _ hSAlg E
    dsimp only
    intro hE
    have hOffsetLtP : totalBound < p := by omega
    obtain ⟨z, hzWitness, hzAux, hzBound, hzSpec, hVanish, hRhoBound⟩ :=
      hFamilySpec (WittVector p S) (fun g => WittVector.map (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S)
          (c' g)) hSAlg E hE
    obtain ⟨Q, hQa, hQSpec, hQAux⟩ := hAuxiliaryPolynomials p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (Fin s) (Fin r)
        (fun i => subst c' (𝓛.ρ i)) K (2 ^ L)
      l auxSize (2 ^ l) (by simpa using hr) (by simpa using hK) (fun i => hParamAtIndex c' i)
          (by omega) le_rfl hSpecialization hDegreeAux
    rw [Fintype.card_fin, ← hW] at hQa hQSpec
    rw [← hD] at hQa
    have hTSub : T - 1 = l + K * (10 * K + 15 + auxSize) := by omega
    have hq : ∀ a, (∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (leftX + 2) ^ 20 ∧
        a = E * evalParamsVars (fun g => WittVector.map (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S) (c' g)) hSAlg A) →
        WittWeightBound p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (2 ^ l + 1) (fun o : Option ι => o.elim E hSAlg) (totalBound : ℝ) a := by
      rintro a ⟨A', hA', rfl⟩
      exact witt_span_bound_mono hSpan (witt_span_bound_mul_eval hSpan p _ _ c' hSAlg E A') (by omega)
    have hEvalEq : evalWittPolynomial p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) z.x (jacobianDet9 fun i => subst c' (𝓛.ρ i)) =
        eval z.x (jacobianDet9 fun i => subst
            (fun g => WittVector.map (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S) (c' g))
          (𝓛.ρ i)) := by
      simp only [evalWittPolynomial, coe_eval₂Hom, eval₂_eq_eval_map, map_polynomial_system, map_subst2]
    have hc := hBlocksSpec p hOffsetLtP (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S (Option ι) (fun i => subst c' (𝓛.ρ i)) Q z
      (fun o : Option ι => o.elim E hSAlg) (fun i => (hParamAtIndex c' i).trans (by omega)) hQa
      (polynomial_weight_bound_mono hQSpec (by omega)) (by rw [hTSub]; exact hQAux) hzWitness
      (energy_bound_with_mono (fun a ⟨h1, a', h2, h3⟩ => ⟨hq a h1, a', h2, hq a' h3⟩) hzAux)
      (by obtain ⟨h1, a', h2, h3⟩ := hzBound; rw [hEvalEq]; exact ⟨hq _ h1, a', h2, hq _ h3⟩)
      (coordinate_bound_with_mono hq hzSpec) qExponent (by omega)
    have e1 : differenceChartEquations (fun i => (subst c' (𝓛.ρ i)).map
        (WittVector.map (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S))) z =
        fun i => evalParamsVars (fun g => WittVector.map (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S) (c' g)) hSAlg
            (𝒜.ρ i) := by
      funext i; simp only [map_subst2]; exact hRhoBound i
    have hVanishFst := fun j f => (hVanish j f).1
    have hEvalScaledByE : ∀ j f, P.variableAssignment z j f = fun i =>
        E * evalParamsVars (fun g => WittVector.map (algebraMap (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S) (c' g)) hSAlg
            (𝒜.z j f i) :=
      fun j f => funext (hVanish j f).2
    rw [e1] at hc
    simp only [hVanishFst, hEvalScaledByE] at hc
    simpa only [add_tsub_cancel_right] using hc

  rw [← hG2Eq] at hAdmissible hUnitBound
  obtain ⟨t, htBound, hD0, hValBetaLt, htAux⟩ := hPowUpper F c z₀ (fun a => ht a ≤ (G2 : ℝ) * J) hAdmissible hUnitAux
    (by rw [hzx]; simpa [MvPolynomial.coe_aeval_eq_eval] using hHeightBound53.hJacobianNe2) hUnitBound
  have hSizeSum : 2 ^ l + 1 + len + card ι + card (Fin r × Option (Fin s)) +
      card (Option (Fin (s + 1))) * (card φ + 1) * (card (SystemVarIndex s r) + 1) ≤ Y := by
    have := combined_size_le hK hY hlen hFamilyAux hLengthAux (index_card_add_one_le (s := s) (r := r) hK)
    simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using this
  have hG2LeQ : (G2 : ℝ) ≤ qExponent := by exact_mod_cast (by omega : G2 ≤ qExponent)
  refine hChain 𝓛.γ ι (SystemVarIndex s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) 𝒜
      (2 ^ l + 1) len Y qExponent weightedColumnBlocks
    (Nat.succ_pos _) hSizeSum (by omega) (by have := hParams26.1; omega)
        (auxiliary_polynomial_size_mono h𝒜 (by omega)) hCA F J c t
    (fun _ => a₀) (fun _ => b₀) ?_ (fun i =>
        (htBound i).trans (mul_le_mul_of_nonneg_right hG2LeQ hJNonneg)) hD0 ?_
    (fun i => (htAux i).trans (hrel i)) ?_ ?_ ?_
  · have h1 : ((qExponent : ℝ) + 2) ^ ((Y + 2) ^ 10 ^ 20) ≤ ((2 ^ 2 ^ mainScaleExponent K k L s : ℕ) : ℝ) := by
      exact_mod_cast hTop
    have h2 := ((hSL F).2 _).2.2 _ hTopAux
    refine le_trans ?_ hIndexJ
    have h3 : 0 ≤ parameterHeight c + logDegreeDiscScale ((Y + 2) ^ 10 ^ 20) F :=
        add_nonneg hHeightNonneg (by linarith [((hSL F).2 ((Y + 2) ^ 10 ^ 20)).1])
    exact (mul_le_mul_of_nonneg_right h1 h3).trans (by gcongr)
  · intro j f h
    have := (hValBetaLt j f).1
    rw [h, zero_div] at this
    exact beta_ne_zero hAdmissible hUnitAux j f this.symm
  · intro j w i; rw [(hValBetaLt j _).2 i]; exact hinf j w i
  · intro j w i; rw [(hValBetaLt j _).2 i]; exact hfin j w i
  · intro i _
    have hEvalDivEqBeta : (fun f => evalParamsVars c t (𝒜.β (weightedColumnBlocks i) f) / evalParamsVars c t 𝒜.D) = z₀.β (weightedColumnBlocks i) :=
        funext fun f => (hValBetaLt _ f).1
    rw [hEvalDivEqBeta]
    exact horder (weightedColumnBlocks i) fun j' h => hBlocksAux i j' h

end ArithmeticCore.FixedDegree2

end

namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V.FourPointHypotheses

private lemma lt_double_exp (m : ℕ) : m < 2 ^ 2 ^ m :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private lemma add_two_le_four_mul_pow (g d b X : ℕ) (hg : g ≤ (d + b + 2) ^ X) (hb : d + 2 ≤ b)
    (hX : 1 ≤ X) : g + 2 ≤ (4 * b) ^ X := by
  have h1 : (d + b + 2) ^ X ≤ (2 * b) ^ X := Nat.pow_le_pow_left (by omega) X
  have h2 : 2 ≤ (2 * b) ^ X :=
    calc 2 ≤ (2 * b) ^ 1 := by rw [pow_one]; omega
      _ ≤ (2 * b) ^ X := Nat.pow_le_pow_right (by omega) hX
  have h3 : 2 ≤ 2 ^ X :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) hX
  have h4 : (4 * b) ^ X = 2 ^ X * (2 * b) ^ X := by rw [← mul_pow]; ring_nf
  rw [h4]
  nlinarith

private lemma arith_bound_two_pow (m d k : ℕ) (hm : 1 ≤ m) :
    (2 ^ m + 2) * ((d + 11) ^ k * (d + 3)) ≤ 2 ^ (m + (k + 2) * (d + 11)) := by
  have e1 : 2 ^ m + 2 ≤ 2 ^ (m + 1) := by
    have : 2 ≤ 2 ^ m :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    rw [pow_succ]; omega
  have e2 : (d + 11) ^ k ≤ 2 ^ (k * (d + 11)) :=
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans_eq (pow_mul' 2 k (d + 11)).symm
  have hDLePow : d + 3 ≤ 2 ^ (d + 11) :=
    le_trans (by omega) (Nat.lt_two_pow_self (n := d + 11)).le
  calc (2 ^ m + 2) * ((d + 11) ^ k * (d + 3))
      ≤ 2 ^ (m + 1) * (2 ^ (k * (d + 11)) * 2 ^ (d + 11)) :=
        Nat.mul_le_mul e1 (Nat.mul_le_mul e2 hDLePow)
    _ = 2 ^ (m + 1 + k * (d + 11) + (d + 11)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
    _ ≤ 2 ^ (m + (k + 2) * (d + 11)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma iteration_size_le_power (hF : GrowthIterationProperties) (d L : ℕ) :
    descentProjectiveBound d L ≤ (d + 2 ^ 2 ^ (L + 8 * (d + 3)) + 2) ^ ((d + 11) ^ 1458) := by
  have h := (hF d).2.1 (9 ^ 3) (2 ^ 2 ^ (L + 8 * (d + 3)))
  rw [show 2 * 9 ^ 3 = 1458 by norm_num] at h
  exact h

theorem iteration_size_upper_bound : DescentLevelBoundFromGrowth := by
  intro hF d L
  have hB : d + 2 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) :=
    le_trans (by omega) (lt_double_exp (L + 8 * (d + 3))).le
  have hX : ∀ k, 1 ≤ (d + 11) ^ k := fun k => Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1 := add_two_le_four_mul_pow _ _ _ _ (iteration_size_le_power hF d L) hB (hX 1458)
  have h4 : 4 * 2 ^ 2 ^ (L + 8 * (d + 3)) = 2 ^ (2 ^ (L + 8 * (d + 3)) + 2) := by
    rw [pow_add]; ring
  have hSumEq : L + 8 * (d + 3) + (1458 + 2) * (d + 11) = L + descentLevelIncrement d := by
    simp only [descentLevelIncrement]; omega
  calc (descentProjectiveBound d L + 2) ^ (d + 3)
      ≤ ((4 * 2 ^ 2 ^ (L + 8 * (d + 3))) ^ ((d + 11) ^ 1458)) ^ (d + 3) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ (L + 8 * (d + 3)) + 2) * ((d + 11) ^ 1458 * (d + 3))) := by
        rw [h4, ← pow_mul, ← pow_mul]
    _ ≤ 2 ^ 2 ^ (L + 8 * (d + 3) + (1458 + 2) * (d + 11)) :=
        Nat.pow_le_pow_right (by norm_num) (arith_bound_two_pow _ d 1458 (by omega))
    _ = 2 ^ 2 ^ (L + descentLevelIncrement d) := by rw [hSumEq]

end ArithmeticCore.FixedDegree2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields.Constants2 ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht)

namespace HeightIterationEstimate

private theorem ht_nonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem family_height_nonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ parameterHeight c := by
  unfold parameterHeight
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg (c j)]

private theorem height_add_scaled_le (g d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    h + ((g : ℝ) + 1) ^ d * (g * h) ≤ (((g + 1) ^ (d + 1) : ℕ) : ℝ) * h := by
  have h1 : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  push_cast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]

private theorem double_exp_le_iteration_size (hGrowth73 : ProjectiveBoundDominatesInput) (d L : ℕ) : 2 ^ 2 ^ L ≤ descentProjectiveBound d L :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
    (hGrowth73 d _)

end HeightIterationEstimate

open HeightIterationEstimate in
theorem height_iteration_component : HeightIterationEstimate := by
  intro _ hnext hStepAux hGrowth73 hCompAux hmono k F _ _ _ _ _ d n L s x₀ 𝓛 c hd h0 h1 hs hsize hSizeAux hL
      hErrorBound3 hPhiAux2
  have hrel : HasBoundedRelation (descentProjectiveBound d L) (descentProjectiveBound d L * parameterHeight c)
      (lmulCharpolyCoeffs k d x₀ ∘ 𝓛.e) :=
    hStepAux k F d n L x₀ 𝓛 c hd h0 h1 hsize hSizeAux (by omega) hL hErrorBound3 hPhiAux2
  obtain ⟨hNextSize, c', hsz', hst', hs', hHeightEq7⟩ :=
    hnext k d _ 𝓛 c _ _ (hmono _ _ 𝓛 _ _ (double_exp_le_iteration_size hGrowth73 d L) hsize) hSizeAux hrel
  refine ⟨hNextSize, c', by omega, hmono _ _ hNextSize _ _ (hCompAux d L) hsz', hst', ?_⟩
  exact hHeightEq7.trans (height_add_scaled_le _ d (family_height_nonneg c))

end ArithmeticCore.FixedDegree2

end
