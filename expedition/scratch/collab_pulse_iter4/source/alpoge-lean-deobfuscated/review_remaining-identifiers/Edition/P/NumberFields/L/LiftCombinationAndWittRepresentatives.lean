/- Reading edition
Constructs a one-row lift and combines it with the given lift to decrease one order coordinate by one and replace
D by D − Y. The second argument assembles bounded Witt representatives from individual coordinate estimates.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2
import P.Arithmetic.W.WittCoordinateLawAssemblyPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

variable {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n}

private theorem x_pos (hU : L.ParameterConditions) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.sizes2.1
  linarith [hU.size.2.2.2]

private theorem one_le_J2 (hU : L.ParameterConditions) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.sizes2.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := x_pos hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]

private theorem transfer_cost_nonneg (hU : L.ParameterConditions) : 0 ≤ L.transferCost := by
  unfold LiftParameters.transferCost
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [one_le_J2 hU])) (Nat.cast_nonneg _)

private theorem withinBounds_of_bounds (hU : L.ParameterConditions) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (hEventually17 : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.withinBounds z a (L.S.κ * D + k' * L.transferCost) k := by
  refine ⟨hcard, hEventually17, ha, ?_, hk⟩
  have hHundredLeU : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.sizes2.1
  have hIndexJ := one_le_J2 hU
  have hKappaNonneg2 : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have hkLeU : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hKappaNonneg2 h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.transferCost ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold LiftParameters.transferCost
    have hUPos : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hkLeU hUPos.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold LiftParameters.top
  nlinarith [mul_le_mul_of_nonneg_left hHundredLeU hl]

private theorem sum_weights_le_of_order (order : LevelWeightNormAndMassLaws) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (orderIndicator (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)

private theorem unit_weights_frame (P : A.pairConsistencyIndicator) : IsFrameAtPrime P (fun _ _ : Unit => (1 : A.CoordPolynomial)) := by
  unfold IsFrameAtPrime IsFrame2
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1

private theorem singleton_order_weights_eq_single (j : Fin n) :
    orderIndicator (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [orderIndicator]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [orderIndicator, h', h]

private theorem prime_selection_one_row (basic : BasicLiftProperties) (hBasicBound2 : BasicOrderLiftProperties) (hU : L.ParameterConditions)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) :
    L.AbcCriteria (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.CoordPolynomial)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 :=
      (hBasicBound2 L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.CoordPolynomial)) (fun _ => 0) 0 0).1
        unit_weights_frame
    exact ((hBasicBound2 L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := x_pos hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← singleton_order_weights_eq_single] at hl
    unfold LiftParameters.AbcCriteria
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := transfer_cost_nonneg hU
    push_cast
    linarith

private theorem prime_selection_nonzero_row (basic : BasicLiftProperties) (hBasicBound2 : BasicOrderLiftProperties) (hU : L.ParameterConditions)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.CoordPolynomial) (hδ : δ ≠ 0)
    (hLogBound28 : logNorm2 δ ≤ L.J) :
    L.AbcCriteria (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := prime_selection_one_row basic hBasicBound2 hU hB m hm
  have hx := x_pos hU
  have hDetUnit20 : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((hBasicBound2 L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [hDetUnit20]; exact hδ) (by rw [hDetUnit20]; exact hLogBound28)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.CoordPolynomial)) =
      fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2

theorem lift_combination_step : liftCombinationStep := by
  intro house basic hEntireExt order hMoveAgree hAuxStructure hBasicBound2 A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh hYBound hYAux hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := x_pos hU
  have hIndexJ := one_le_J2 hU
  have hYNonneg : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) hYBound
  have hLogBound28 : logNorm2 δ ≤ L.J := (house δ δ).2.1.trans hlh
  have hRProp := hR.left_independent_input_proof
  have hW := prime_selection_nonzero_row basic hBasicBound2 hU hB (by omega) m hmn δ hδ hLogBound28
  have hEventually17 : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.hundred_le_lam l
    · change L.x ≤ 3 * L.x
      linarith
  have hCardLeN : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have hOrderLe : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have hSumLeU : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have hValAt : L.withinBounds (Sum.elim z fun _ : Unit => 3 * L.x) (orderIndicator (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.transferCost) (c + 2) :=
    withinBounds_of_bounds hU _ _ _ _ _ (by omega) hEventually17 (sum_weights_le_of_order order _ hOrderLe (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have hEstimate := ((hBasicBound2 L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 hValAt hW
  have hBoundAt : L.HasLabelSymmetry (Sum.elim z fun _ : Unit => 3 * L.x) (blockDiagWeights w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine hMoveAgree L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, hFLeft, hFRight⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact hFLeft l
    · rw [hFRight β]
      simp
  have hBoundShift : L.HarmonicBalance (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) :=
    ⟨hCardLeN, hEventually17, hOrderLe, hSumLeU, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := hAuxStructure L hU (Sum.elim z fun _ : Unit => 3 * L.x) (blockDiagWeights w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) hBoundShift hm1 hBoundAt
    hYBound hYAux hEstimate
  have hrows : (blockDiagWeights w fun _ _ : Unit => δ) =
      Sum.elim (fun β => blockDiagWeights w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => blockDiagWeights w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold LiftParameters.AbcCriteria at hg
  rw [hrows] at hg
  have hDetUnit20 : (Matrix.of fun b b' : Unit => tripleForm (fun b => blockDiagWeights w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, tripleForm, Fintype.sum_sum_type, blockDiagWeights]
  have hSwapSumLeU :
      ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have hAux2 := withinBounds_of_bounds hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (orderIndicator (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) hEventually17
    (sum_weights_le_of_order order _ (fun β => hOrderLe _) hSwapSumLeU) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := hEntireExt L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => blockDiagWeights w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => blockDiagWeights w (fun _ _ : Unit => δ) (Sum.inr b))
    (orderIndicator (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ hAux2 (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [tripleForm, Fintype.sum_sum_type, blockDiagWeights])
    (by rw [hDetUnit20]; exact hδ)
    (by rw [hDetUnit20]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      orderIndicator (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = orderIndicator (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [orderIndicator]
    · simp [orderIndicator, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.AbcCriteria (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => blockDiagWeights w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold LiftParameters.AbcCriteria
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := transfer_cost_nonneg hU
    push_cast
    linarith
  have hUpdateLe : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have hUpdateSumLe : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((hBasicBound2 L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [tripleForm, Fintype.sum_sum_type, blockDiagWeights]) hEventually17 (by omega) hUpdateLe
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

private theorem is_adapted_refl_zero {𝒜 : Type} (Z : 𝒜 → IntegerObservable) : IsAdapted Z Z 0 := by
  simp [IsAdapted, PrimeCoordinates.prob]

private theorem block_projection_preserves_row_eval {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] [IndexIntegrality σ] (α : σ) :
    IsRowFormPullback (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) (fun _ : Unit => K.row (IndexIntegrality.int α))
      (fun _ : Unit => K.indexedBlockRow σ α) := by
  refine ⟨⟨fun v v' => rfl, fun u => ⟨fun l => if l.1 = α then u l.2 else 0, ?_⟩⟩, fun _ v => ?_⟩
  · funext I
    simp
  · simp only [tripleForm, ValueContext.indexedBlockRow, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
    simp

private theorem exists_single_weight_approx_of_geodesic (hModelGeom : ModelPointGeometry) (hFrameLaws : FrameApproximationLawsHold) (hShearLaws : ShearFrameLaws) {A : LocalExpansionData}
    {n : ℕ} {K : ValueContext A n} (hK : K.Std) {σ : Type} [Fintype σ] [DecidableEq σ] [IndexIntegrality σ]
    (Z : σ × K.C → IntegerObservable) (z : σ → ℝ) (hZero20 : JointLawApproximation Z (K.shiftedHeight z) 0)
    (hsize : ∀ α, K.Size2 (IndexIntegrality.int α) (z α)) (i : σ × Fin n) (t : ℝ≥0) :
    ∃ y, A.AdmissibleData (⌈(t : ℝ) * K.ρ₁⌉₊ + 1)
        ((t : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.invLogPow 90 * K.lam * K.J)) y ∧
      K.S.ForMostGoodPrimes (K.μ / (K.Q : ℝ) ^ 20) fun P =>
        K.S.IsFrameApproximationAtPrime P Z (K.indexedBlockRow σ) (Pi.single i t) y ((t : ℝ) * K.invLogPow 90 + 2) (100 * K.π) := by
  obtain ⟨α, j⟩ := i
  have hV : JointLawApproximation (fun I => Z (α, I)) (fun I => z α + freeCoordinateCost K.x I) 0 :=
    ArithmeticCore.E.CoordIndex.box_approx_restrict Z (K.shiftedHeight z) 0 hZero20 ⟨Prod.mk α, Prod.mk_right_injective α⟩
  obtain ⟨y₁, ⟨hfin, hPoint, hD⟩, B, hB, hrep⟩ := hK.one (IndexIntegrality.int α) (z α) j _ (hsize α) hV
  obtain ⟨y, hyMem, hySpec, hyBound, hdist⟩ := A.exists_scaled_step_approx hfin hPoint.bounded2 t
  refine ⟨y, ⟨hyMem, hySpec, hyBound.trans (mul_le_mul_of_nonneg_left hD t.2)⟩, B, hB,
    fun P hP hMem56 => ?_⟩
  have hframe : IsFrameAtPrime P (K.indexedBlockRow σ) := ((hShearLaws K).1 σ).frame P
  have h1 : K.S.IsFrameApproximationAtPrime P Z (fun _ : Unit => K.indexedBlockRow σ α) (Pi.single ((), j) 1) y₁ (K.invLogPow 90)
      (100 * K.π) := by
    have := (hFrameLaws K.S P _ _ _ _ _ _ hP (hrep P hP hMem56)).carry Z
      (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) _ 1 0 hV.1 (is_adapted_refl_zero _) (block_projection_preserves_row_eval K α)
    rwa [one_smul, sub_zero] at this
  have h2 := (hFrameLaws K.S P _ _ _ _ _ _ hP h1).smul t
  have h3 := (hFrameLaws K.S P _ _ _ _ _ _ hP h2).controlled_approx_of_same_point y ((t : ℝ) * K.invLogPow 90 + 2) (100 * K.π)
    (by linarith) le_rfl
  refine ⟨hframe, fun E hE => ?_⟩
  have hsub := (hModelGeom K.S P (K.indexedBlockRow σ) E hP hframe hE.1).sub (fun _ : Unit => α)
    (Pi.single (α, j) t) (t • Pi.single ((), j) 1) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ j' => by by_cases h : j' = j <;> simp [h])
    (fun x hx => by
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact (hx ⟨(), rfl⟩).elim)
  rw [hsub.2]
  exact h3.2 E hE

private theorem nonneg_and_le_two_mul_J_of_size {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hN : K.Admissible6) {b : Bool} {z : ℝ}
    (h : K.Size2 b z) : 0 ≤ z ∧ z ≤ 2 * K.J := by
  obtain ⟨hX1, hKParam2, hKScale, hW, hKSize, hx⟩ := hN.xs2
  have hIndexJ := hN.j_pos
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 12) ≤ K.J / (K.Q : ℝ) ^ 0 := hN.hundred_mul_div_pow_le hIndexJ.le (by norm_num)
  have hJDivLe : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self hIndexJ.le (hN.one_le_lam_pow 60)
  have hr : (0 : ℝ) ≤ K.r := Nat.cast_nonneg _
  rw [pow_zero, div_one] at h12
  cases b with
  | true =>
    have hz : z = K.hXAux := by simpa [ValueContext.Size2] using h
    subst hz
    constructor <;> linarith
  | false =>
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.offset26 + i * K.L := by
      simpa [ValueContext.Size2] using h
    have hL := hN.L_pos
    have hiLe : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
    have hiMulLe : (i : ℝ) * K.L ≤ K.J + K.L := by
      calc (i : ℝ) * K.L ≤ ((K.Q : ℝ) ^ 13 + 1) * K.L := mul_le_mul_of_nonneg_right hiLe hL.le
        _ = K.J + K.L := by rw [add_mul, hN.Q_pow_thirteen_mul_L, one_mul]
    have hL' : K.L ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left hIndexJ.le (hN.prime_pow_real_pos 12) (hN.pow_mono2 (by norm_num))
    have hxr : 0 ≤ 2 * K.x * K.r := by positivity
    have hJDivNonneg : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hIndexJ.le (hN.prime_pow_real_pos 12).le
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hL.le]
    · linarith

private theorem affine_height_eq_sum2 {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n) {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.affineHeight2 z a = ∑ i : σ × Fin n, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1) := by
  simp only [ValueContext.affineHeight2, GrowthScaleModels.weightedLevelMass, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring

theorem bounded_witt_representatives_reduction : BoundedWittRepresentativesReduction := by
  intro hInput hModelGeom hFrameLaws hAux hShearLaws A n K hK σ _ _ _ Z z a hZero20 hsize hcard hsum
  have hN := hK.num
  choose y hobj hrep using fun i : σ × Fin n =>
    exists_single_weight_approx_of_geodesic hModelGeom hFrameLaws hShearLaws hK Z z hZero20 hsize i (a i)
  set N : ℕ := Fintype.card (σ × Fin n) with hNSpec
  set R : ℕ := K.Q ^ 29 * K.ρ₁ with hRDef
  have hNLeQ : N ≤ K.Q ^ 16 := by
    rw [hNSpec, Fintype.card_prod, Fintype.card_fin, pow_succ]
    exact Nat.mul_le_mul hcard hN.scaled_linear_term_le_fourth_pow
  have hNLeQReal : (N : ℝ) ≤ (K.Q : ℝ) ^ 16 := by exact_mod_cast hNLeQ
  have hOneLeRho : 1 ≤ K.ρ₁ := hN.hCardBound4.2.1
  have hk : 1 ≤ K.k := (hN.one_le_Q_pow 122).trans hN.nodes.1
  have hRhoZeroLe : K.ρ₀ ≤ K.ρ := (Nat.le_mul_of_pos_left _ hk).trans hN.nodes.2.1
  have hNRLe : N * R ≤ K.ρ₀ := by
    calc N * R ≤ K.Q ^ 16 * R := Nat.mul_le_mul_right _ hNLeQ
      _ = K.Q ^ 45 * K.ρ₁ := by rw [hRDef]; ring
      _ ≤ K.ρ₀ := hN.hCardBound4.1
  have ha : ∀ i, (a i : ℝ) ≤ (K.Q : ℝ) ^ 28 := fun i =>
    (Finset.single_le_sum (fun x _ => (a x).2) (Finset.mem_univ i)).trans hsum
  have hrange : ∀ i, ⌈(a i : ℝ) * K.ρ₁⌉₊ + 1 ≤ R := by
    intro i
    have hc : ⌈(a i : ℝ) * K.ρ₁⌉₊ ≤ K.Q ^ 28 * K.ρ₁ := by
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (ha i) (Nat.cast_nonneg _)
    have h1 : 1 ≤ K.Q ^ 28 * K.ρ₁ := Nat.mul_le_mul (hN.one_le_Q_pow 28) hOneLeRho
    have hQ := hN.Q_lower_bound
    have : K.Q ^ 29 * K.ρ₁ = K.Q * (K.Q ^ 28 * K.ρ₁) := by ring
    rw [hRDef, this]
    nlinarith
  have hIndexJ := hN.j_pos
  have hL := hN.eventually_lam_pos
  set c : σ × Fin n → ℝ := fun i => ((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.invLogPow 90 * K.lam * K.J
    with hcEq
  have hApprox : ∀ i, A.AdmissibleData R ((a i : ℝ) * c i) (y i) := fun i =>
    ⟨(hobj i).1, (hobj i).2.1.mono (hrange i), (hobj i).2.2⟩
  have hSumEq : ∑ i, ((a i : ℝ) * c i + K.S.sizeLogCost) =
      K.affineHeight2 z a + (∑ i, (a i : ℝ)) * (K.invLogPow 90 * K.lam * K.J) + N * K.S.sizeLogCost := by
    rw [affine_height_eq_sum2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [hcEq, mul_add]
    rfl
  have hCostLe : (N : ℝ) * K.S.sizeLogCost ≤ K.J := by
    calc (N : ℝ) * K.S.sizeLogCost ≤ N * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.sizeLogCost (Nat.cast_nonneg _)
      _ ≤ (K.Q : ℝ) ^ 60 * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right (hNLeQReal.trans (hN.pow_mono2 (by norm_num)))
            (div_nonneg hIndexJ.le (hN.prime_pow_real_pos 60).le)
      _ = K.J := mul_div_cancel₀ _ (hN.prime_pow_real_pos 60).ne'
  have hs0 : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun i _ => (a i).2
  have hSumMulInvLogPowBound : (∑ i, (a i : ℝ)) * (K.invLogPow 90 * K.lam * K.J) ≤ K.invLogPow 62 * K.lam * K.J := by
    calc (∑ i, (a i : ℝ)) * (K.invLogPow 90 * K.lam * K.J)
        ≤ (K.Q : ℝ) ^ 28 * (K.invLogPow 90 * K.lam * K.J) :=
          mul_le_mul_of_nonneg_right hsum (by have := hN.errorBound_pos 90; positivity)
      _ = ((K.Q : ℝ) ^ 28 * K.invLogPow 90) * K.lam * K.J := by ring
      _ = K.invLogPow 62 * K.lam * K.J := by rw [hN.Q_pow_mul_invLogPow (by norm_num : 90 = 62 + 28)]
  have hHundredMulInvLogPowLe : 100 * K.invLogPow 62 ≤ K.invLogPow 60 := hN.hundred_mul_invLogPow_le (by norm_num)
  have hHundredLeLam : (100 : ℝ) ≤ K.lam := by
    have := hN.hundred_mul_pow_le_pow (i := 0) (j := 60) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact this.trans hN.logEventually
  have hOneLeInvLogPow : 1 ≤ K.invLogPow 60 := hN.one_le_invLogPow le_rfl
  have hHundredMulJLe : 100 * K.J ≤ K.invLogPow 60 * K.lam * K.J := by
    have : (100 : ℝ) ≤ K.invLogPow 60 * K.lam := by nlinarith
    exact mul_le_mul_of_nonneg_right this hIndexJ.le
  have hCostLeHeightAddError : ∑ i, ((a i : ℝ) * c i + K.S.sizeLogCost) ≤ K.affineHeight2 z a + K.invLogPow 60 * K.lam * K.J := by
    have h1 : 100 * (K.invLogPow 62 * K.lam * K.J) ≤ K.invLogPow 60 * K.lam * K.J := by
      have := mul_le_mul_of_nonneg_right hHundredMulInvLogPowLe (by positivity : 0 ≤ K.lam * K.J)
      linarith
    rw [hSumEq]
    linarith
  have hIndexMulKappaZLe : ∀ i : σ × Fin n, ((i.2 : ℕ) + 1) * K.S.κ * z i.1 ≤
      K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J) := by
    intro i
    have hj : ((i.2 : ℕ) : ℝ) + 1 ≤ K.Q := by
      have : (i.2 : ℕ) + 1 ≤ n := i.2.isLt
      exact (by exact_mod_cast this : ((i.2 : ℕ) : ℝ) + 1 ≤ n).trans hN.n_le_Q
    obtain ⟨hzLower, hz2⟩ := nonneg_and_le_two_mul_J_of_size hN (hsize i.1)
    have hκ := K.S.kappa_nonneg3
    exact mul_le_mul (mul_le_mul hj hN.ackermannBound2.2 hκ hN.qpow_pos.le) hz2 hzLower (by positivity)
  have hAffineHeightBound : K.affineHeight2 z a ≤ (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by
    rw [affine_height_eq_sum2]
    calc ∑ i, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1)
        ≤ ∑ i, (a i : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hIndexMulKappaZLe i) (a i).2
      _ = (∑ i, (a i : ℝ)) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by have := hN.qpow_pos; positivity)
  have hHeightAddErrorLeDOne : K.affineHeight2 z a + K.invLogPow 60 * K.lam * K.J ≤ K.D₁ := by
    have hInvLogPowLeLam : K.invLogPow 60 ≤ K.lam := (hN.errorBound_antitone (Nat.zero_le 60)).trans_eq ValueContext.Admissible6.invLogPow_zero
    have hW : 0 ≤ K.lam ^ 2 * K.J := by positivity
    have hHundredMulQPowLe : 100 * (K.Q : ℝ) ^ 29 ≤ (K.Q : ℝ) ^ 30 := hN.hundred_mul_pow_le_pow (by norm_num)
    have h1 := hN.one_le_lam_pow 29
    have hQ : (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) =
        4 / 5 * (K.Q : ℝ) ^ 29 * (K.lam ^ 2 * K.J) := by ring
    have hE : K.invLogPow 60 * K.lam * K.J ≤ K.lam ^ 2 * K.J := by
      have := mul_le_mul_of_nonneg_right hInvLogPowLeLam (by positivity : 0 ≤ K.lam * K.J)
      nlinarith
    have hc : 4 / 5 * (K.Q : ℝ) ^ 29 + 1 ≤ (K.Q : ℝ) ^ 30 := by linarith
    have := mul_le_mul_of_nonneg_right hc hW
    have hs := hN.hCardBound4.2.2.1
    nlinarith
  have hDOneLeDZero : K.D₁ ≤ K.D₀ := by
    have hDOneNonneg : 0 ≤ K.D₁ := le_trans (by positivity) hN.hCardBound4.2.2.1
    have hOneLeKCast : (1 : ℝ) ≤ K.k := by exact_mod_cast hk
    exact (le_mul_of_one_le_left hDOneNonneg hOneLeKCast).trans hN.nodes.2.2.1
  have hTotalCostBound : ∑ i, ((a i : ℝ) * c i + K.S.sizeLogCost) ≤ K.S.Db := by
    have h1 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 200 * K.ρ := by
      have := hN.one_le_lam_pow 200
      have : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.rho_one_le_and_coe
      nlinarith
    have h2 : K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := le_mul_of_one_le_left hN.D_pos2.le h1
    linarith [hN.low.2.1]
  have hNRBound : N * R ≤ K.S.depth5 :=
    (hNRLe.trans hRhoZeroLe).trans ((Nat.le_mul_of_pos_left _ (hN.one_le_Q_pow 200)).trans hN.low.1)
  have hPolynomialFamilyBound : K.S.ForMostGoodPrimes (N * (K.μ / (K.Q : ℝ) ^ 20)) fun P => IsFrameAtPrime P (K.indexedBlockRow σ) ∧
      ∀ i, K.S.IsFrameApproximationAtPrime P Z (K.indexedBlockRow σ) (Pi.single i (a i)) (y i) ((a i : ℝ) * K.invLogPow 90 + 2)
        (100 * K.π) := by
    have := (hInput K.S).all Finset.univ (K.μ / (K.Q : ℝ) ^ 20) _ fun i _ => hrep i
    rw [Finset.card_univ] at this
    exact (hInput K.S).mono this le_rfl fun P _ hP =>
      ⟨((hShearLaws K).1 σ).frame P, fun i => hP i (Finset.mem_univ i)⟩
  obtain ⟨x, ⟨hxSupport, hxAux, hxD⟩, hxSum⟩ := hAux K.S Z (K.indexedBlockRow σ) (fun i => Pi.single i (a i)) y R
    (fun i => (a i : ℝ) * c i) (fun i => (a i : ℝ) * K.invLogPow 90 + 2) (100 * K.π) _ hApprox hNRBound hTotalCostBound hPolynomialFamilyBound
  have hsa : ∑ i, Pi.single i (a i) = a := Finset.univ_sum_single a
  simp only [hsa] at hxSum
  have hSumLeInvLogPow : ∑ i, ((a i : ℝ) * K.invLogPow 90 + 2 + K.S.translateWitt) ≤ K.invLogPow 60 := by
    have hsplit : ∑ i, ((a i : ℝ) * K.invLogPow 90 + 2 + K.S.translateWitt) =
        (∑ i, (a i : ℝ)) * K.invLogPow 90 + N * (2 + K.S.translateWitt) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, ← hNSpec]
      ring
    rw [hsplit]
    have hs1 : (∑ i, (a i : ℝ)) * K.invLogPow 90 ≤ K.invLogPow 62 :=
      (mul_le_mul_of_nonneg_right hsum (hN.errorBound_pos 90).le).trans_eq
        (hN.Q_pow_mul_invLogPow (by norm_num : 90 = 62 + 28))
    have hQPowLeRhoZero : K.Q ^ 44 ≤ K.ρ₀ :=
      ((Nat.pow_le_pow_right (by linarith [hN.Q_lower_bound]) (by norm_num : 44 ≤ 45)).trans
        (Nat.le_mul_of_pos_right _ hOneLeRho)).trans hN.hCardBound4.1
    have hsq : (K.Q : ℝ) ^ 22 ≤ √(K.ρ₀ : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast hQPowLeRhoZero)
    have h6 := hN.hCardBound4.2.2.2
    have hQPowSixteenLeTwentyTwo : (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 22 := hN.pow_mono2 (by norm_num)
    have hTranslateWittNonneg : 0 ≤ K.S.translateWitt := Real.sqrt_nonneg _
    have hTranslationCostBound : (N : ℝ) * (2 + K.S.translateWitt) ≤ (K.Q : ℝ) ^ 16 * 3 :=
      mul_le_mul hNLeQReal (by linarith [hN.threshold_le_one]) (by positivity) (hN.prime_pow_real_pos 16).le
    have := hN.errorBound_pos 62
    linarith
  have hTotalErrorLeMu : N * (K.μ / (K.Q : ℝ) ^ 20) + N * K.S.levelBounds3 ≤ K.μ := by
    have hμ := hN.mu_nonneg
    have hExceptionalPrimeBound := hN.levelBounds3.1
    have h1 : (N : ℝ) * (K.μ / (K.Q : ℝ) ^ 20) ≤ K.μ / (K.Q : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right hNLeQReal (div_nonneg hμ (hN.prime_pow_real_pos 20).le)).trans_eq
        (hN.Q_pow_mul_div_pow K.μ (by norm_num : 20 = 4 + 16))
    have h2 : 100 * (K.μ / (K.Q : ℝ) ^ 4) ≤ K.μ / (K.Q : ℝ) ^ 0 := hN.hundred_mul_div_pow_le hμ (by norm_num)
    rw [pow_zero, div_one] at h2
    have h3 : (N : ℝ) * K.S.levelBounds3 ≤ (K.Q : ℝ) ^ 16 * K.S.levelBounds3 := mul_le_mul_of_nonneg_right hNLeQReal hExceptionalPrimeBound
    have h4 : 100 * (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 20 := hN.hundred_mul_pow_le_pow (by norm_num)
    have h5 := hN.levelBounds3.2.1
    have h6 : 100 * ((K.Q : ℝ) ^ 16 * K.S.levelBounds3) ≤ (K.Q : ℝ) ^ 20 * K.S.levelBounds3 := by
      have := mul_le_mul_of_nonneg_right h4 hExceptionalPrimeBound
      linarith
    linarith
  obtain ⟨B, hB, hq⟩ := hxSum
  refine ⟨x, ⟨hxSupport, hxAux.mono hNRLe, hxD.trans (hCostLeHeightAddError.trans hHeightAddErrorLeDOne)⟩,
    ⟨⟨hxSupport, hxAux.mono (by rw [one_mul]; exact hNRLe.trans hRhoZeroLe), ?_⟩, B, ?_, fun P hP hMem56 => ?_⟩,
    hxD.trans hCostLeHeightAddError⟩
  · rw [Nat.cast_one, one_mul]
    exact (hxD.trans (hCostLeHeightAddError.trans hHeightAddErrorLeDOne)).trans hDOneLeDZero
  · rw [Nat.cast_one, one_mul]
    exact hB.trans (mul_le_mul_of_nonneg_right hTotalErrorLeMu (zero_le_one.trans A.one_le_dim2))
  · obtain ⟨hfr, hd⟩ := hq P hP hMem56
    refine ⟨hfr, fun E hE => (hd E ?_).trans hSumLeInvLogPow⟩
    simpa using hE

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
