/- Reading edition
Proves simultaneous Diophantine gap approximation of real vectors by integer patterns
using explicit factorial-type constants depending on the number of coordinates.
-/

import P.PureShimura.I.IntegerRelationLogGapApproximation
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.C.CellAssignmentAndKernelStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix
set_option maxHeartbeats 1600000 in
theorem simultaneous_gap_approximation_holds : SimultaneousGapApproximation := by
  intro ι _
  classical
  set n := Fintype.card ι with hn
  set factorialBound : ℕ := n.factorial * (16 * n + 1) ^ n with hAdjugateBounded
  set K₁ : ℕ := n * (n * (4 * factorialBound)) + 1 with hK₁
  refine ⟨n + 1, fun C => ?_⟩
  have hTensorBound : PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 (PureShimuraBounds2.WeightedTensor.Condition C)) (PureShimuraBounds2.WeightedTensor.Condition fun s : Fin (n + 1) => K₁ * ((C + 5) * K₁) ^ (s : ℕ)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) := by
    have e1 : K₁ = (n * (n * (4 * (n.factorial * (16 * n + 1) ^ n))) + 1) := by simp only [hK₁, hAdjugateBounded]
    have hTensorBoundAlt : PureShimuraBounds2.WeightedTensor.FieldInequalityAt ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 (PureShimuraBounds2.WeightedTensor.Condition C)) (PureShimuraBounds2.WeightedTensor.Condition ((n * (n * (4 * (n.factorial * (16 * n + 1) ^ n))) + 1) * ((C + 5) * (n * (n * (4 * (n.factorial * (16 * n + 1) ^ n))) + 1)) ^ n)) (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) := inferInstance
    refine ⟨fun R hR z => ?_⟩
    have h1 : _ ≤ PureShimuraBounds2.WeightedTensor.PortIndex (PureShimuraBounds2.WeightedTensor.affineLineGrading 8) R := hTensorBoundAlt.le R hR
    refine le_trans ?_ h1
    show K₁ * ((C + 5) * K₁) ^ (z : ℕ) ≤ _
    rw [e1]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.succ_pos _)) (Nat.le_of_lt_succ z.2))
  refine ⟨fun s => K₁ * ((C + 5) * K₁) ^ (s : ℕ), fun τ l hτ => ?_⟩
  set θ : ℕ := (C + 5) * K₁ with hθ
  have hK1 : 1 ≤ K₁ := by omega
  have hOneLeTheta : 1 ≤ θ := by rw [hθ]; nlinarith
  set toRatVec : (ι → ℤ) → (ι → ℚ) := fun m i => (m i : ℚ) with hcAux
  set Condition : ℕ → Set (ι → ℤ) := fun j =>
    {m | ∑ i, |m i| ≤ 4 ∧ |∑ i, (m i : ℝ) * l i| ≤ (θ : ℝ) ^ j * τ} with hS3
  set W : ℕ → Submodule ℚ (ι → ℚ) := fun j => Submodule.span ℚ (toRatVec '' Condition j) with hW
  have hmono : Monotone W := by
    intro j j' hjj'
    apply Submodule.span_mono
    apply Set.image_mono
    intro m hm
    refine ⟨hm.1, hm.2.trans ?_⟩
    have : (θ : ℝ) ^ j ≤ (θ : ℝ) ^ j' := pow_le_pow_right₀ (by exact_mod_cast hOneLeTheta) hjj'
    nlinarith
  obtain ⟨s, hs, hWs⟩ := exists_stable_step W hmono n (by simp [hn])
  have hfin : (Condition s).Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ : ι => Set.Icc (-4 : ℤ) 4)
      (fun _ => Set.finite_Icc _ _))
    intro m hm
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    exact abs_le.mp ((Finset.single_le_sum (f := fun j => |m j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)).trans hm.1)
  haveI : Finite (Condition s) := hfin.to_subtype
  obtain ⟨κ, selectRow, hak, hSpanEq, hli⟩ := exists_linearIndependent' ℚ (fun m : Condition s => toRatVec (m : ι → ℤ))
  haveI : Finite κ := Finite.of_injective selectRow hak
  letI : Fintype κ := Fintype.ofFinite κ
  set rr : κ → ι → ℤ := fun k => ((selectRow k : Condition s) : ι → ℤ) with hrSq
  have hRowsMemBlock : ∀ k, rr k ∈ Condition s := fun k => (selectRow k).2
  have hRowsIndependent : LinearIndependent ℚ (fun k => fun i => (rr k i : ℚ)) := hli
  have hCardKappaLe : Fintype.card κ ≤ n := by simpa [hn] using hRowsIndependent.fintype_card_le_finrank
  have hMemRowSpan : ∀ m : ι → ℤ, toRatVec m ∈ W s →
      (fun i => (m i : ℚ)) ∈ Submodule.span ℚ (Set.range (fun k => fun i => (rr k i : ℚ))) := by
    intro m hm
    have e1 : W s = Submodule.span ℚ (Set.range (fun m : Condition s => toRatVec (m : ι → ℤ))) := by
      rw [hW]; simp only; rw [Set.image_eq_range]
    rw [e1, ← hSpanEq] at hm
    exact hm
  set A : Matrix κ ι ℤ := Matrix.of fun k i => rr k i with hA
  set H : Matrix κ κ ℤ := A * Aᵀ with hH
  set d : ℤ := H.det with hd
  have hDNeZero : d ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [← gram_quadratic_eq_dot A y]
      have : y ⬝ᵥ (H *ᵥ y) = 0 := by rw [hy, dotProduct_zero]
      exact this
    have h2 : Aᵀ *ᵥ y = 0 := dotProduct_self_eq_zero.mp h1
    apply hy0
    apply eq_zero_of_linIndep_comb2 rr hRowsIndependent y
    intro i
    have := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct, hA] using this
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hDNeZero
  have hOneLeAbsD : (1 : ℝ) ≤ |(d : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hDNeZero
  set Pm : Matrix ι ι ℤ := Matrix.diagonal (fun _ => d) - Aᵀ * H.adjugate * A with hPm
  have hAPmZero : A * Pm = 0 := mul_projector_eq_zero A
  set f := Int.castRingHom ℝ with hf
  set φ : ι → ℝ := (d : ℝ)⁻¹ • ((Pm.map f) *ᵥ l) with hφ
  have hAPhiZero : (A.map f) *ᵥ φ = 0 := by
    rw [hφ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.map_mul, hAPmZero, Matrix.map_zero _ (map_zero f),
      Matrix.zero_mulVec, smul_zero]
  have hRowsDotPhiZero : ∀ k, ∑ i, (rr k i : ℝ) * φ i = 0 := by
    intro k
    have := congrFun hAPhiZero k
    simpa [Matrix.mulVec, dotProduct, hA, hf] using this
  have hSpanDotPhiZero : ∀ m : ι → ℤ, toRatVec m ∈ W s → ∑ i, (m i : ℝ) * φ i = 0 :=
    fun m hm => sum_eq_zero_of_mem_span rr m (hMemRowSpan m hm) φ hRowsDotPhiZero
  have hres := sub_projector_eq_adjugate A l hdR
  have hTransposeAdjugateBound : ∀ i k, |(Aᵀ * H.adjugate) i k| ≤ (n : ℤ) * (4 * factorialBound) := by
    have hAEntryBound : ∀ k i, |A k i| ≤ 4 := fun k i =>
      (Finset.single_le_sum (f := fun j => |rr k j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans (hRowsMemBlock k).1
    have hHEntryBound : ∀ k k', |H k k'| ≤ (16 * n + 1 : ℤ) := by
      intro k k'
      have := abs_mul_entry_le8 A Aᵀ 4 4 hAEntryBound (fun i k => hAEntryBound k i) k k'
      rw [hH]
      calc _ ≤ (Fintype.card ι : ℤ) * (4 * 4) := this
        _ ≤ (16 * n + 1 : ℤ) := by rw [hn]; nlinarith
    have hadj : ∀ k k', |H.adjugate k k'| ≤ (factorialBound : ℤ) := by
      intro k k'
      calc |H.adjugate k k'| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (16 * n + 1 : ℤ) ^ Fintype.card κ :=
            abs_adjugate_le3 H _ (by linarith) hHEntryBound k k'
        _ ≤ (n.factorial : ℤ) * (16 * n + 1 : ℤ) ^ n := by
            apply mul_le_mul
            · exact_mod_cast Nat.factorial_le hCardKappaLe
            · exact pow_le_pow_right₀ (by linarith) hCardKappaLe
            · positivity
            · positivity
        _ = (factorialBound : ℤ) := by rw [hAdjugateBounded]; push_cast; ring
    intro i k
    have := abs_mul_entry_le8 Aᵀ H.adjugate 4 (factorialBound : ℤ) (fun i k => hAEntryBound k i) hadj i k
    calc _ ≤ (Fintype.card κ : ℤ) * (4 * (factorialBound : ℤ)) := this
      _ ≤ (n : ℤ) * (4 * factorialBound) := by gcongr <;> exact_mod_cast hCardKappaLe
  have hALBound : ∀ k, |((A.map f) *ᵥ l) k| ≤ (θ : ℝ) ^ s * τ := by
    intro k
    have := (hRowsMemBlock k).2
    simpa [Matrix.mulVec, dotProduct, hA, hf] using this
  have hlφ : ∀ i, |l i - φ i| ≤ (K₁ * θ ^ s : ℕ) * τ := by
    intro i
    have e := congrFun hres i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e
    rw [show φ i = ((d : ℝ)⁻¹ • ((Pm.map f) *ᵥ l)) i from rfl]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [e]
    have hsum : |((Aᵀ * H.adjugate).map f *ᵥ ((A.map f) *ᵥ l)) i| ≤
        (n : ℝ) * ((n : ℝ) * (4 * factorialBound)) * ((θ : ℝ) ^ s * τ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      calc |∑ k, f ((Aᵀ * H.adjugate) i k) * ((A.map f) *ᵥ l) k|
          ≤ ∑ k, |f ((Aᵀ * H.adjugate) i k) * ((A.map f) *ᵥ l) k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : κ, ((n : ℝ) * (4 * factorialBound)) * ((θ : ℝ) ^ s * τ) := by
            apply Finset.sum_le_sum
            intro k _
            rw [abs_mul]
            apply mul_le_mul _ (hALBound k) (abs_nonneg _) (by positivity)
            rw [hf, eq_intCast, ← Int.cast_abs]
            exact_mod_cast hTransposeAdjugateBound i k
        _ = (Fintype.card κ : ℝ) * (((n : ℝ) * (4 * factorialBound)) * ((θ : ℝ) ^ s * τ)) := by simp
        _ ≤ (n : ℝ) * (((n : ℝ) * (4 * factorialBound)) * ((θ : ℝ) ^ s * τ)) := by
            gcongr <;> exact_mod_cast hCardKappaLe
        _ = _ := by ring
    rw [abs_mul, abs_inv]
    calc |(d : ℝ)|⁻¹ * |((Aᵀ * H.adjugate).map f *ᵥ ((A.map f) *ᵥ l)) i|
        ≤ 1 * ((n : ℝ) * ((n : ℝ) * (4 * factorialBound)) * ((θ : ℝ) ^ s * τ)) := by
          apply mul_le_mul _ hsum (abs_nonneg _) zero_le_one
          exact inv_le_one_of_one_le₀ hOneLeAbsD
      _ ≤ ((K₁ * θ ^ s : ℕ) : ℝ) * τ := by
          rw [one_mul]
          have hK : ((n : ℝ) * ((n : ℝ) * (4 * factorialBound))) ≤ (K₁ : ℝ) := by
            rw [hK₁]; push_cast; linarith
          push_cast
          have : 0 ≤ (θ : ℝ) ^ s * τ := by positivity
          nlinarith
  set scaledBound : ℕ := K₁ * θ ^ s with hNegDef
  have hScaledBoundPos : 0 < scaledBound := by rw [hNegDef]; positivity
  set δ : ℝ := ((C : ℝ) + 1) * (scaledBound : ℝ) * τ with hδ
  have hDeltaPos : 0 < δ := by positivity
  have hDeltaLtAbsDotPhi : ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 → toRatVec m ∉ W s → δ < |∑ i, (m i : ℝ) * φ i| := by
    intro m hmMem4 hNotMemSpan
    have hnot : m ∉ Condition (s + 1) := by
      intro hm
      exact hNotMemSpan (hWs (Submodule.subset_span ⟨m, hm, rfl⟩))
    have hl : (θ : ℝ) ^ (s + 1) * τ < |∑ i, (m i : ℝ) * l i| := by
      by_contra hc
      push_neg at hc
      exact hnot ⟨hmMem4, hc⟩
    have hRealAbsSumLeFour : ∑ i, |(m i : ℝ)| ≤ 4 := by
      have e : ∑ i, |(m i : ℝ)| = ((∑ i, |m i| : ℤ) : ℝ) := by push_cast; rfl
      rw [e]; exact_mod_cast hmMem4
    have hdiff : |∑ i, (m i : ℝ) * l i - ∑ i, (m i : ℝ) * φ i| ≤ 4 * ((scaledBound : ℝ) * τ) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ i, ((m i : ℝ) * l i - (m i : ℝ) * φ i)|
          ≤ ∑ i, |((m i : ℝ) * l i - (m i : ℝ) * φ i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |(m i : ℝ)| * |l i - φ i| := by
            apply Finset.sum_congr rfl; intro i _; rw [← mul_sub, abs_mul]
        _ ≤ ∑ i, |(m i : ℝ)| * ((scaledBound : ℝ) * τ) := by
            apply Finset.sum_le_sum; intro i _
            exact mul_le_mul_of_nonneg_left (hlφ i) (abs_nonneg _)
        _ = (∑ i, |(m i : ℝ)|) * ((scaledBound : ℝ) * τ) := by rw [Finset.sum_mul]
        _ ≤ 4 * ((scaledBound : ℝ) * τ) := by
            apply mul_le_mul_of_nonneg_right hRealAbsSumLeFour (by positivity)
    have hθs : (θ : ℝ) ^ (s + 1) * τ = ((C : ℝ) + 5) * ((scaledBound : ℝ) * τ) := by
      rw [hNegDef, hθ]; push_cast; ring
    have := abs_sub_abs_le_abs_sub (∑ i, (m i : ℝ) * l i) (∑ i, (m i : ℝ) * φ i)
    rw [hδ]
    nlinarith
  set E₀ : ℝ := ∑ i, ∑ j, |((Pm i j : ℤ) : ℝ)| with hEZero
  have hErrorNonneg : 0 ≤ E₀ := by positivity
  set lam : ℝ := (4 * E₀ + 1) / δ with hLamDef4
  have hLamPos : 0 < lam := by positivity
  have hLamMulDelta : lam * δ = 4 * E₀ + 1 := by rw [hLamDef4]; field_simp
  set q : ι → ℤ := fun j => ⌊lam * φ j⌋ with hq
  set a : ι → ℤ := d • (Pm *ᵥ q) with ha
  have hAa : ∀ k, ∑ i, (rr k i : ℝ) * (a i : ℝ) = 0 := by
    intro k
    have h1 : A *ᵥ (Pm *ᵥ q) = 0 := by rw [Matrix.mulVec_mulVec, hAPmZero, Matrix.zero_mulVec]
    have h2 := congrFun h1 k
    have h3 : (∑ i, rr k i * (Pm *ᵥ q) i) = (A *ᵥ (Pm *ᵥ q)) k := by
      simp [Matrix.mulVec, dotProduct, hA]
    have : (∑ i, rr k i * a i : ℤ) = 0 := by
      simp only [ha, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ i, rr k i * (d * (Pm *ᵥ q) i)) = d * ∑ i, rr k i * (Pm *ᵥ q) i by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring]
      rw [h3, h2, Pi.zero_apply, mul_zero]
    exact_mod_cast this
  have hSpanDotAZero : ∀ m : ι → ℤ, toRatVec m ∈ W s → ∑ i, m i * a i = 0 := by
    intro m hm
    have := sum_eq_zero_of_mem_span rr m (hMemRowSpan m hm) (fun i => (a i : ℝ)) hAa
    exact_mod_cast this
  have hPmPhiEq : (Pm.map f) *ᵥ φ = (d : ℝ) • φ := projector_mulVec_of_kernel A φ hAPhiZero
  set roundingError : ι → ℝ := fun j => (q j : ℝ) - lam * φ j with hrq
  have hRoundingErrorLeOne : ∀ j, |roundingError j| ≤ 1 := by
    intro j
    have h1 := Int.floor_le (lam * φ j)
    have h2 := Int.lt_floor_add_one (lam * φ j)
    rw [hrq]
    simp only [hq]
    rw [abs_le]; constructor <;> linarith
  have hav : (fun i => (a i : ℝ)) = (d : ℝ) • (lam • ((d : ℝ) • φ) + (Pm.map f) *ᵥ roundingError) := by
    have hqv : (fun j => (q j : ℝ)) = lam • φ + roundingError := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrq]; ring
    have e1 : (fun i => (a i : ℝ)) = (d : ℝ) • ((Pm.map f) *ᵥ (fun j => (q j : ℝ))) := by
      ext i
      simp [ha, Matrix.mulVec, dotProduct, hf]
    rw [e1, hqv, Matrix.mulVec_add, Matrix.mulVec_smul, hPmPhiEq]
  have hDotSignTransfer : ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
      (δ < ∑ i, (m i : ℝ) * φ i → 0 < ∑ i, m i * a i) ∧
      (∑ i, (m i : ℝ) * φ i < -δ → ∑ i, m i * a i < 0) := by
    intro m hmMem4
    set P := ∑ i, (m i : ℝ) * φ i with hP
    set err := ∑ i, (m i : ℝ) * ((Pm.map f) *ᵥ roundingError) i with hSumLe
    have hS : ((∑ i, m i * a i : ℤ) : ℝ) = lam * (d : ℝ) ^ 2 * P + (d : ℝ) * err := by
      push_cast
      have : ∀ i, (a i : ℝ) = ((d : ℝ) • (lam • ((d : ℝ) • φ) + (Pm.map f) *ᵥ roundingError)) i :=
        fun i => congrFun hav i
      simp only [this, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hP, hSumLe]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hmi : ∀ i, |(m i : ℝ)| ≤ 4 := by
      intro i
      have := (Finset.single_le_sum (f := fun j => |m j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans hmMem4
      rw [← Int.cast_abs]; exact_mod_cast this
    have hAbsErrLe : |err| ≤ 4 * E₀ := by
      rw [hSumLe, hEZero, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      apply mul_le_mul (hmi i) _ (abs_nonneg _) (by norm_num)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, hf, eq_intCast]
      calc |((Pm i j : ℤ) : ℝ)| * |roundingError j| ≤ |((Pm i j : ℤ) : ℝ)| * 1 :=
            mul_le_mul_of_nonneg_left (hRoundingErrorLeOne j) (abs_nonneg _)
        _ = |((Pm i j : ℤ) : ℝ)| := mul_one _
    have hAbsDLeSq : |(d : ℝ)| ≤ (d : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [hOneLeAbsD]
    have hAbsDErrLe : |(d : ℝ) * err| ≤ |(d : ℝ)| * (4 * E₀) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hAbsErrLe (abs_nonneg _)
    have hLamDSqNonneg : 0 ≤ lam * (d : ℝ) ^ 2 := by positivity
    constructor
    · intro hPNeg
      have h1 : lam * (d : ℝ) ^ 2 * δ ≤ lam * (d : ℝ) ^ 2 * P := mul_le_mul_of_nonneg_left hPNeg.le hLamDSqNonneg
      have h2 : lam * (d : ℝ) ^ 2 * δ = (d : ℝ) ^ 2 * (4 * E₀ + 1) := by rw [← hLamMulDelta]; ring
      have h3 : |(d : ℝ)| * (4 * E₀ + 1) ≤ (d : ℝ) ^ 2 * (4 * E₀ + 1) :=
        mul_le_mul_of_nonneg_right hAbsDLeSq (by positivity)
      have h4 := neg_abs_le ((d : ℝ) * err)
      have : (0 : ℝ) < ((∑ i, m i * a i : ℤ) : ℝ) := by rw [hS]; nlinarith
      exact_mod_cast this
    · intro hPNeg
      have h1 : lam * (d : ℝ) ^ 2 * P ≤ lam * (d : ℝ) ^ 2 * (-δ) := mul_le_mul_of_nonneg_left hPNeg.le hLamDSqNonneg
      have h2 : lam * (d : ℝ) ^ 2 * δ = (d : ℝ) ^ 2 * (4 * E₀ + 1) := by rw [← hLamMulDelta]; ring
      have h3 : |(d : ℝ)| * (4 * E₀ + 1) ≤ (d : ℝ) ^ 2 * (4 * E₀ + 1) :=
        mul_le_mul_of_nonneg_right hAbsDLeSq (by positivity)
      have h4 := le_abs_self ((d : ℝ) * err)
      have : ((∑ i, m i * a i : ℤ) : ℝ) < 0 := by rw [hS]; nlinarith
      exact_mod_cast this
  refine ⟨⟨s, hs⟩, a, φ, ?_, ?_, ?_⟩
  · show 0 < K₁ * θ ^ s
    exact hScaledBoundPos
  · intro i
    show |l i - φ i| ≤ ((K₁ * θ ^ s : ℕ) : ℝ) * τ
    exact hlφ i
  · intro m hmMem4
    by_cases hNotMemSpan : toRatVec m ∈ W s
    · exact ⟨fun _ => hSpanDotPhiZero m hNotMemSpan, fun h => absurd (hSpanDotAZero m hNotMemSpan) (ne_of_gt h)⟩
    · have hb := hDeltaLtAbsDotPhi m hmMem4 hNotMemSpan
      obtain ⟨hpos, hneg⟩ := hDotSignTransfer m hmMem4
      have hCe : (C : ℝ) * ((K₁ * θ ^ s : ℕ) : ℝ) * τ ≤ δ := by
        rw [hδ]
        have : 0 ≤ (scaledBound : ℝ) * τ := by positivity
        nlinarith
      refine ⟨fun h0 => ?_, fun hp => ?_⟩
      · exfalso
        rcases lt_abs.mp hb with h | h
        · have := hpos h; omega
        · have := hneg (by linarith); omega
      · rcases lt_abs.mp hb with h | h
        · show (C : ℝ) * ((K₁ * θ ^ s : ℕ) : ℝ) * τ ≤ ∑ i, (m i : ℝ) * φ i
          linarith
        · exfalso; have := hneg (by linarith); omega
end PureShimura2.SubdataAndModularForms
