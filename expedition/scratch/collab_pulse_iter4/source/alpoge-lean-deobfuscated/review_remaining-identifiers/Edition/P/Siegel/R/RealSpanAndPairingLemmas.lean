/- Reading edition
Proves lemmas on real spans of integer matrix sets, casting of the symplectic trace
pairing, trace bounds from entry bounds, and commuting Siegel points being equal.
-/

import P.Siegel.T.TraceFormsAndRealSpanSymplecticLie
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.G
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem intCast_mem_realSpan {Λ : Set (TensorMatrix g ℤ)} {y : TensorMatrix g ℤ} (h : y ∈ Λ) : toReal2 y ∈ realSpan3 Λ := Submodule.subset_span ⟨y, h, rfl⟩
theorem realSpan_map_mem_of_generators {W : Type} [AddCommGroup W] [Module ℝ W] {Λ : Set (TensorMatrix g ℤ)} (f : TensorMatrix g ℝ →ₗ[ℝ] W) (U : Submodule ℝ W)
    (h : ∀ y ∈ Λ, f (toReal2 y) ∈ U) : ∀ y ∈ realSpan3 Λ, f y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem realSpan_mul_mem_of_stable {Λ Λ' : Set (TensorMatrix g ℤ)} {P Q : TensorMatrix g ℤ} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ') :
    ∀ y ∈ realSpan3 Λ, toReal2 P * y * toReal2 Q ∈ realSpan3 Λ' :=
  realSpan_map_mem_of_generators (LinearMap.mulRight ℝ (toReal2 Q) ∘ₗ LinearMap.mulLeft ℝ (toReal2 P)) _ fun y hy => by
    have := intCast_mem_realSpan (h y hy)
    rwa [castReal_mul, castReal_mul] at this
theorem symplecticPairing_intCast (y z : TensorMatrix g ℤ) : ((weightedTracePairing y z : ℤ) : ℝ) = weightedTracePairing (toReal2 y) (toReal2 z) := by
  have hJCast : ∀ i j, ((J (Fin g) ℤ i j : ℤ) : ℝ) = J (Fin g) ℝ i j := by
    rintro (i | i) (j | j) <;> simp [J, one_apply]
  have hW : toReal2 (WeightedTensor g ℤ) = WeightedTensor g ℝ := by ext p q; simp [toReal2, WeightedTensor, kroneckerMap_apply, hJCast]
  have e : weightedTracePairing (toReal2 y) (toReal2 z) = (toReal2 (y * WeightedTensor g ℤ * zᵀ * WeightedTensor g ℤ)).trace := by
    rw [castReal_mul, castReal_mul, castReal_mul, hW]; rfl
  rw [e]; simp [weightedTracePairing, trace, toReal2]
theorem abs_trace_le_card_mul_bound {n : Type} [Fintype n] {b : ℝ} {x : Matrix n n ℝ} (h : Control b x) : |x.trace| ≤ Fintype.card n * b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun c _ => h c c).trans (by simp))
theorem symplectic_form_entries_le_one : Control 1 (WeightedTensor g ℝ) := by
  have h : Control 1 (J (Fin g) ℝ) := by simpa using entryBound_J_mul (g := g) isLinearApproach_one
  exact bound_mono8 (entryBound_kronecker h h) (by norm_num)

theorem polyBounded_stabilizer_main : CommutatorDivisorAssembly := fun hStepOne t2 hEstimate13 g => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, hEstimate13⟩ := hEstimate13 g
  set P : ℕ := Fintype.card (SymplecticIndex g × SymplecticIndex g) with hP
  obtain ⟨c, hc⟩ := exists_pow_bound_const_mul ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, hHProp, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := hEstimate13 𝔩 τ N v hn hp
  let φ : Module.End ℝ (TensorMatrix g ℝ) := LinearMap.mulRight ℝ (toReal2 v) - LinearMap.mulLeft ℝ (toReal2 v)
  have hφ : ∀ y, φ y = y * toReal2 v - toReal2 v * y := fun _ => rfl
  have hφ' : ∀ y, φ (toReal2 y) = toReal2 (y * v - v * y) := fun y => by rw [castReal_sub, castReal_mul, castReal_mul, hφ]
  have cm : Commute (DomainSizeBound (hcLe2 τ) (hcLe2 τ)) φ := by
    ext1 y
    rw [pairAd_apply] at d0
    simp only [Module.End.mul_apply, pairAd_apply, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : realSpan3 (Set.range x) = Submodule.span ℝ (Set.range fun i => toReal2 (x i)) := by
    rw [realSpan3, ← Set.range_comp]; rfl
  let pairingMatrix : Matrix (Fin n) (Fin n) ℤ := of fun i j => weightedTracePairing (x i) (x j)
  let commutatorPairingMatrix : Matrix (Fin n) (Fin n) ℤ := of fun i j => weightedTracePairing (x i * v - v * x i) (x j * v - v * x j)
  have := hStepOne _ (shiftedVertexProduct (WeightedTensor g ℝ) (WeightedTensor g ℝ)) (thetaTerm7 (hcLe2 τ)) φ n (fun i => toReal2 (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix pairingMatrix) ((Int.castRingHom ℝ).mapMatrix commutatorPairingMatrix)
    (fun u w => (hHProp u w).trans ((trace_pairing_symm2 (transpose_eq_of_posSemidef hH.inv.posSemidef) (transpose_eq_of_posSemidef hH.posSemidef) _ _).trans (hHProp w u).symm))
    (fun u hu => (trace_mul_pos hH.inv hH hu).trans_eq (hHProp u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := intCast_mem_realSpan (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [thetaTerm7, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨symplecticPairing_intCast _ _, by rw [hφ', hφ']; exact symplecticPairing_intCast _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact realSpan_map_mem_of_generators φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix pairingMatrix).adjugate * (Int.castRingHom ℝ).mapMatrix commutatorPairingMatrix).trace =
      ((pairingMatrix.adjugate * commutatorPairingMatrix).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(pairingMatrix.adjugate * commutatorPairingMatrix).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix pairingMatrix i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := abs_trace_le_card_mul_bound (coeff_degree_bound_mul (coeff_degree_bound_mul (coeff_degree_bound_mul (entryBound_intCast_iff.2 (hx i)) symplectic_form_entries_le_one) (entryBound_transpose (entryBound_intCast_iff.2 (hx j)))) symplectic_form_entries_le_one)
      refine ((congrArg abs (symplecticPairing_intCast (x i) (x j))).trans_le this).trans ?_
      rw [← hP]; nlinarith [sq_nonneg B]
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
      nlinarith [mul_nonneg this (sq_nonneg B)]
    calc _ ≤ ((P * P : ℕ) : ℝ) * (4 * B ^ 2) * ((P * P).factorial * (((P : ℝ) ^ 4 + 1) * B ^ 2) ^ (P * P)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · refine Int.natCast_dvd.1 (Finset.dvd_sum fun i _ => dvdEntries_mul_left _ (fun i j => ?_) i i)
    exact Finset.dvd_sum fun p _ => dvdEntries_mul_right (dvdEntries_mul_right (dvdEntries_mul_right (hl i) _) _) _ p p

theorem eq_of_commute (l1 : coefficientNorm2) {τ τ' : CoordinateFamily g} (h : τ ∈ siegelProof g) (h' : τ' ∈ siegelProof g) (e : hcLe2 τ * hcLe2 τ' = hcLe2 τ' * hcLe2 τ) :
    τ = τ' := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ h
  obtain ⟨hFirstComp, -, hThirdComp, -⟩ := (l1 g).1 τ' h'
  refine (l1 g).2.1 h h' (sub_eq_zero.1 ((a3.add hThirdComp).isUnit.mul_left_cancel ?_))
  unfold extendModuli
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * hFirstComp - J (Fin g) ℝ * a1 + J (Fin g) ℝ * e

theorem pairing_mem_span_conj : GradedFamilyClosureAssembly := fun l1 hStepTwo _ g => ⟨fun _ h _ h' => eq_of_commute l1 h h', fun G _ ρ 𝒯 F => by
  have hTransport : ∀ {X : Type} [TopologicalSpace X] (f : (Bool → CoordinateFamily g) → X) (C : Set X),
      ContinuousOn f {τ | ∀ j, τ j ∈ siegelProof g} → Set.MapsTo f 𝒯 C →
      ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ siegelProof g}, f τ ∈ closure C :=
    fun f C hf hm τ hτ => ((hf τ hτ.2).mono F.mem).mem_closure hτ.1 hm
  have cc : ∀ j, ContinuousOn (fun τ : Bool → CoordinateFamily g => hcLe2 (τ j)) {τ | ∀ j, τ j ∈ siegelProof g} := fun j =>
    (l1 g).2.2.1.comp (continuous_apply j).continuousOn fun τ h => h j
  have hContLinear : Continuous (adTensor : MatrixFamily g ℝ → TensorMatrix g ℝ) := (adLinear ℝ).continuous_of_finiteDimensional
  refine ⟨⟨fun τ h => h.2, fun γ τ h => ⟨?_, fun j => (siegel_action_mem_and_equivariant hStepTwo _ (h.2 j)).1⟩,
    F.conn.subset_closure (fun τ h => ⟨subset_closure h, F.mem τ h⟩) Set.inter_subset_left, F.four,
    fun i j Λ hΛ τ h τ' h' y hy => ?_, fun j => ?_⟩, fun i j Λ hΛ τ h y hy hD γ => ?_⟩
  · refine hTransport (fun τ j => act2 (ρ j γ).1 (τ j)) 𝒯 (continuousOn_pi.2 fun j => ?_) (F.diagonal_equalizer_stable γ) τ h
    simp only [(hStepTwo g).1]
    exact ((hStepTwo g).2.2.2 _ ((hStepTwo g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
  · obtain ⟨τ₁, h₁⟩ := closure_nonempty_iff.1 ⟨τ, h.1⟩
    have k : ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ siegelProof g},
        DomainSizeBound (hcLe2 (τ j) - hcLe2 (τ₁ j)) (hcLe2 (τ i) - hcLe2 (τ₁ i)) y ∈ realSpan3 Λ := fun τ h => by
      have := hTransport (fun τ => adTensor (hcLe2 (τ j) - hcLe2 (τ₁ j)) * y - y * adTensor (hcLe2 (τ i) - hcLe2 (τ₁ i))) (realSpan3 Λ)
        (((hContLinear.comp_continuousOn ((cc j).sub continuousOn_const)).mul continuousOn_const).sub
          (continuousOn_const.mul (hContLinear.comp_continuousOn ((cc i).sub continuousOn_const))))
        (fun τ h => F.key i j Λ hΛ τ h τ₁ h₁ y hy) τ h
      rwa [(realSpan3 Λ).closed_of_finiteDimensional.closure_eq] at this
    have := sub_mem (k τ h) (k τ' h')
    rwa [← LinearMap.sub_apply, ← pairAd_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
  · obtain ⟨Z, h1, h2⟩ := F.split j
    refine ⟨Z, h1, fun U hU τ h x hx => ?_⟩
    have := hTransport (fun τ => (hcLe2 (τ j) - Z) * x - x * (hcLe2 (τ j) - Z)) U
      ((((cc j).sub continuousOn_const).mul continuousOn_const).sub
        (continuousOn_const.mul ((cc j).sub continuousOn_const))) (fun τ h => h2 U hU τ h x hx) τ h
    rwa [U.closed_of_finiteDimensional.closure_eq] at this
  · have k := add_mem (F.key i j Λ hΛ _ (F.diagonal_equalizer_stable γ⁻¹ τ h) τ h _ (intCast_mem_realSpan hy)) hD
    rw [pairAd_sub, LinearMap.sub_apply, sub_add_cancel, (siegel_action_mem_and_equivariant hStepTwo _ (F.mem τ h j)).2, (siegel_action_mem_and_equivariant hStepTwo _ (F.mem τ h i)).2,
      map_inv, map_inv] at k
    have := realSpan_mul_mem_of_stable (hΛ γ) _ k
    rwa [← pairAd_conj_equivariant, conjAct_conjAct_inv, conjAct_conjAct_inv, ← castReal_mul, ← castReal_mul] at this⟩

end Siegel2.uniformHeightOrSubspace.G
