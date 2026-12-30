import ZilberPink.Siegel.HeightBound.Endomorphisms.TensorTrace
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.G
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem tensorToReal_mem_realSpanTensor {Λ : Set (MatrixTensorSquare₂ g ℤ)} {y : MatrixTensorSquare₂ g ℤ} (h : y ∈ Λ) : tR y ∈ realSpanTensor Λ := Submodule.subset_span ⟨y, h, rfl⟩
theorem map_mem_of_mem_realSpanTensor {W : Type} [AddCommGroup W] [Module ℝ W] {Λ : Set (MatrixTensorSquare₂ g ℤ)} (f : MatrixTensorSquare₂ g ℝ →ₗ[ℝ] W) (U : Submodule ℝ W)
    (h : ∀ y ∈ Λ, f (tR y) ∈ U) : ∀ y ∈ realSpanTensor Λ, f y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem mul_mul_mem_realSpanTensor {Λ Λ' : Set (MatrixTensorSquare₂ g ℤ)} {P Q : MatrixTensorSquare₂ g ℤ} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ') :
    ∀ y ∈ realSpanTensor Λ, tR P * y * tR Q ∈ realSpanTensor Λ' :=
  map_mem_of_mem_realSpanTensor (LinearMap.mulRight ℝ (tR Q) ∘ₗ LinearMap.mulLeft ℝ (tR P)) _ fun y hy => by
    have := tensorToReal_mem_realSpanTensor (h y hy)
    rwa [tR_mul, tR_mul] at this
theorem intCast_bT_eq_bT_tR (y z : MatrixTensorSquare₂ g ℤ) : ((bT y z : ℤ) : ℝ) = bT (tR y) (tR z) := by
  have hJ : ∀ i j, ((J (Fin g) ℤ i j : ℤ) : ℝ) = J (Fin g) ℝ i j := by
    rintro (i | i) (j | j) <;> simp [J, one_apply]
  have hW : tR (SymplecticTensorSquare g ℤ) = SymplecticTensorSquare g ℝ := by ext p q; simp [tR, SymplecticTensorSquare, kroneckerMap_apply, hJ]
  have e : bT (tR y) (tR z) = (tR (y * SymplecticTensorSquare g ℤ * zᵀ * SymplecticTensorSquare g ℤ)).trace := by
    rw [tR_mul, tR_mul, tR_mul, hW]; rfl
  rw [e]; simp [bT, trace, tR]
theorem bd_trace {n : Type} [Fintype n] {b : ℝ} {x : Matrix n n ℝ} (h : Bd b x) : |x.trace| ≤ Fintype.card n * b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun c _ => h c c).trans (by simp))
theorem bd_W : Bd 1 (SymplecticTensorSquare g ℝ) := by
  have h : Bd 1 (J (Fin g) ℝ) := by simpa using entryBound_J_mul (g := g) bd_one
  exact bd_mono (bd_kron h h) (by norm_num)

theorem tensorCommutatorBoundOfParts_holds : TensorCommutatorBoundOfParts := fun cong t2 t3 g => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, t3⟩ := t3 g
  set P : ℕ := Fintype.card (SymplecticIndex g × SymplecticIndex g) with hP
  obtain ⟨c, hc⟩ := exists_mul_pow_le_pow_of_two_le ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, q1, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := t3 𝔩 τ N v hn hp
  let φ : Module.End ℝ (MatrixTensorSquare₂ g ℝ) := LinearMap.mulRight ℝ (tR v) - LinearMap.mulLeft ℝ (tR v)
  have hφ : ∀ y, φ y = y * tR v - tR v * y := fun _ => rfl
  have hφ' : ∀ y, φ (tR y) = tR (y * v - v * y) := fun y => by rw [tR_sub, tR_mul, tR_mul, hφ]
  have cm : Commute (AdTensorDifference (cx τ) (cx τ)) φ := by
    ext1 y
    rw [adTensorDifference_apply] at d0
    simp only [Module.End.mul_apply, adTensorDifference_apply, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : realSpanTensor (Set.range x) = Submodule.span ℝ (Set.range fun i => tR (x i)) := by
    rw [realSpanTensor, ← Set.range_comp]; rfl
  let Gz : Matrix (Fin n) (Fin n) ℤ := of fun i j => bT (x i) (x j)
  let Az : Matrix (Fin n) (Fin n) ℤ := of fun i j => bT (x i * v - v * x i) (x j * v - v * x j)
  have := cong _ (bl (SymplecticTensorSquare g ℝ) (SymplecticTensorSquare g ℝ)) (thT (cx τ)) φ n (fun i => tR (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix Gz) ((Int.castRingHom ℝ).mapMatrix Az)
    (fun u w => (q1 u w).trans ((tr_symm (transpose_eq_of_posSemidef₂ hH.inv.posSemidef) (transpose_eq_of_posSemidef₂ hH.posSemidef) _ _).trans (q1 w u).symm))
    (fun u hu => (tr_pos hH.inv hH hu).trans_eq (q1 u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := tensorToReal_mem_realSpanTensor (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [thT, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨intCast_bT_eq_bT_tR _ _, by rw [hφ', hφ']; exact intCast_bT_eq_bT_tR _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact map_mem_of_mem_realSpanTensor φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix Gz).adjugate * (Int.castRingHom ℝ).mapMatrix Az).trace =
      ((Gz.adjugate * Az).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(Gz.adjugate * Az).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix Gz i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := bd_trace (bd_mul (bd_mul (bd_mul (bd_cast.2 (hx i)) bd_W) (bd_tr (bd_cast.2 (hx j)))) bd_W)
      refine ((congrArg abs (intCast_bT_eq_bT_tR (x i) (x j))).trans_le this).trans ?_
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

theorem eq_of_complexStructure_commute (l1 : L1) {τ τ' : Pt g} (h : τ ∈ siegel g) (h' : τ' ∈ siegel g) (e : cx τ * cx τ' = cx τ' * cx τ) :
    τ = τ' := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ h
  obtain ⟨b1, -, b3, -⟩ := (l1 g).1 τ' h'
  refine (l1 g).2.1 h h' (sub_eq_zero.1 ((a3.add b3).isUnit.mul_left_cancel ?_))
  unfold qf
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * b1 - J (Fin g) ℝ * a1 + J (Fin g) ℝ * e

theorem fcl : CommutingStructuresOfParts := fun l1 l2 _ g => ⟨fun _ h _ h' => eq_of_complexStructure_commute l1 h h', fun G _ ρ 𝒯 F => by
  have clo : ∀ {X : Type} [TopologicalSpace X] (f : (Bool → Pt g) → X) (C : Set X),
      ContinuousOn f {τ | ∀ j, τ j ∈ siegel g} → Set.MapsTo f 𝒯 C →
      ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ siegel g}, f τ ∈ closure C :=
    fun f C hf hm τ hτ => ((hf τ hτ.2).mono F.mem).mem_closure hτ.1 hm
  have cc : ∀ j, ContinuousOn (fun τ : Bool → Pt g => cx (τ j)) {τ | ∀ j, τ j ∈ siegel g} := fun j =>
    (l1 g).2.2.1.comp (continuous_apply j).continuousOn fun τ h => h j
  have ca : Continuous (adT : Mat g ℝ → MatrixTensorSquare₂ g ℝ) := (adL ℝ).continuous_of_finiteDimensional
  refine ⟨⟨fun τ h => h.2, fun γ τ h => ⟨?_, fun j => (act_mem_siegel_and_complexStructure_act l2 _ (h.2 j)).1⟩,
    F.conn.subset_closure (fun τ h => ⟨subset_closure h, F.mem τ h⟩) Set.inter_subset_left, F.four,
    fun i j Λ hΛ τ h τ' h' y hy => ?_, fun j => ?_⟩, fun i j Λ hΛ τ h y hy hD γ => ?_⟩
  · refine clo (fun τ j => act (ρ j γ).1 (τ j)) 𝒯 (continuousOn_pi.2 fun j => ?_) (F.stab γ) τ h
    simp only [(l2 g).1]
    exact ((l2 g).2.2.2 _ ((l2 g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
  · obtain ⟨τ₁, h₁⟩ := closure_nonempty_iff.1 ⟨τ, h.1⟩
    have k : ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ siegel g},
        AdTensorDifference (cx (τ j) - cx (τ₁ j)) (cx (τ i) - cx (τ₁ i)) y ∈ realSpanTensor Λ := fun τ h => by
      have := clo (fun τ => adT (cx (τ j) - cx (τ₁ j)) * y - y * adT (cx (τ i) - cx (τ₁ i))) (realSpanTensor Λ)
        (((ca.comp_continuousOn ((cc j).sub continuousOn_const)).mul continuousOn_const).sub
          (continuousOn_const.mul (ca.comp_continuousOn ((cc i).sub continuousOn_const))))
        (fun τ h => F.key i j Λ hΛ τ h τ₁ h₁ y hy) τ h
      rwa [(realSpanTensor Λ).closed_of_finiteDimensional.closure_eq] at this
    have := sub_mem (k τ h) (k τ' h')
    rwa [← LinearMap.sub_apply, ← Dd_sub_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
  · obtain ⟨Z, h1, h2⟩ := F.split j
    refine ⟨Z, h1, fun U hU τ h x hx => ?_⟩
    have := clo (fun τ => (cx (τ j) - Z) * x - x * (cx (τ j) - Z)) U
      ((((cc j).sub continuousOn_const).mul continuousOn_const).sub
        (continuousOn_const.mul ((cc j).sub continuousOn_const))) (fun τ h => h2 U hU τ h x hx) τ h
    rwa [U.closed_of_finiteDimensional.closure_eq] at this
  · have k := add_mem (F.key i j Λ hΛ _ (F.stab γ⁻¹ τ h) τ h _ (tensorToReal_mem_realSpanTensor hy)) hD
    rw [Dd_sub_sub, LinearMap.sub_apply, sub_add_cancel, (act_mem_siegel_and_complexStructure_act l2 _ (F.mem τ h j)).2, (act_mem_siegel_and_complexStructure_act l2 _ (F.mem τ h i)).2,
      map_inv, map_inv] at k
    have := mul_mul_mem_realSpanTensor (hΛ γ) _ k
    rwa [← Dd_AdR_conj, adjointAction_adjointAction_inv, adjointAction_adjointAction_inv, ← tR_mul, ← tR_mul] at this⟩

end SiegelZilberPink.SiegelHeightBound.G
