/- Reading edition
Uses connectedness of punctured disks and local trivializations of the root covering map
to count connected components over a connected trivialized set and establish the degree-k
local sheet-count predicate at separable points.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric Polynomial Complex

namespace ArithmeticCore.MilnorWood2.RootMonodromy.LocalSheetCountAtSeparable

variable {k d : ℕ}

private theorem nat_degree_f_of_pos (hk : 0 < k) (u : WeightedPlaneAndMonicCoefficients k d) (T : ℂ) : (u.F T).natDegree = k := by
  have h1 : (X ^ k - C (T ^ (k + 1)) : ℂ[X]).degree = k := degree_X_pow_sub_C hk _
  have h2 : (∑ p : BelowDiagonalPairs k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree <
      (X ^ k - C (T ^ (k + 1)) : ℂ[X]).degree := by
    rw [h1]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun p _ => ?_
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 p.1.2.isLt)
  unfold WeightedPlaneAndMonicCoefficients.F
  rw [natDegree_add_eq_left_of_degree_lt h2, natDegree_eq_of_degree_eq_some h1]

private theorem isConnected_punctured_ball (β : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball β r \ {β}) := by
  have e : ball β r \ {β} = (fun p : ℝ × ℝ => β + p.1 * exp (p.2 * I)) '' (Ioo 0 r ×ˢ univ) := by
    ext t
    constructor
    · rintro ⟨ht, hNonzero⟩
      refine ⟨(‖t - β‖, arg (t - β)), ⟨⟨norm_pos_iff.2 (sub_ne_zero.2 hNonzero), ?_⟩, trivial⟩, ?_⟩
      · rwa [mem_ball, dist_eq_norm] at ht
      · simp only [norm_mul_exp_arg_mul_I]
        ring
    · rintro ⟨p, ⟨⟨hp0, hpr⟩, -⟩, rfl⟩
      have hn : ‖(p.1 : ℂ) * exp (p.2 * I)‖ = p.1 := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hp0.le]
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
        exact hpr
      · intro h
        have h' : (p.1 : ℂ) * exp (p.2 * I) = 0 := by
          simpa using congrArg (· - β) (mem_singleton_iff.1 h)
        rw [h', norm_zero] at hn
        exact hp0.ne hn
  rw [e]
  exact ((isConnected_Ioo hr).prod isConnected_univ).image _ (by fun_prop)

private theorem card_root_fiber_of_separable (hk : 0 < k) (u : WeightedPlaneAndMonicCoefficients k d) (β : ℂ) (hβ : (u.F β).Separable) :
    Nat.card ((fun z : {z : (WeightedPlaneAndMonicCoefficients k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' {(u, β)}) = k := by
  have hNonzero : u.F β ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [nat_degree_f_of_pos hk]; exact hk)
  let e : ((fun z : {z : (WeightedPlaneAndMonicCoefficients k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' {(u, β)}) ≃
      (u.F β).rootSet ℂ :=
    { toFun := fun z => ⟨z.1.1.2, by
        have h1 : z.1.1.1 = (u, β) := z.2
        have h2 := z.1.2
        rw [h1] at h2
        rw [mem_rootSet]
        exact ⟨hNonzero, by simpa [IsRoot] using h2⟩⟩
      invFun := fun Y => ⟨⟨((u, β), Y.1), by
        have := (mem_rootSet.1 Y.2).2
        simpa [IsRoot] using this⟩, rfl⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext (z.2 : z.1.1.1 = (u, β)).symm rfl))
      right_inv := fun Y => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hβ (IsAlgClosed.splits _),
    nat_degree_f_of_pos hk]

private theorem card_connectedComponents_of_trivial {I : Type} [TopologicalSpace I] [DiscreteTopology I] (u : WeightedPlaneAndMonicCoefficients k d)
    {U : Set (WeightedPlaneAndMonicCoefficients k d × ℂ)}
    (H : (fun z : {z : (WeightedPlaneAndMonicCoefficients k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U ≃ₜ U × I)
    (hH : ∀ x, (H x).1.1 = (fun z : {z : (WeightedPlaneAndMonicCoefficients k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) x)
    {O : Set ℂ} (hO : IsConnected O) (hInU3 : ∀ T ∈ O, (u, T) ∈ U ∧ (u.F T).Separable) :
    Nat.card (ConnectedComponents (u.separableRootLocus O)) = Nat.card I := by
  have hmem : ∀ z : u.separableRootLocus O, z.1.1 ∈ O ∧ (u.F z.1.1).Separable ∧ (u.F z.1.1).IsRoot z.1.2 := fun z => z.2
  have hMemOfRoot : ∀ w : ℂ × ℂ, w.1 ∈ O ∧ (u.F w.1).Separable ∧ (u.F w.1).IsRoot w.2 → w ∈ u.separableRootLocus O :=
    fun w h => h
  let P : u.separableRootLocus O → (fun z : {z : (WeightedPlaneAndMonicCoefficients k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U :=
    fun z => ⟨⟨((u, z.1.1), z.1.2), (hmem z).2.2⟩, (hInU3 _ (hmem z).1).1⟩
  have hPc : Continuous P := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  let φ : u.separableRootLocus O → I := fun z => (H (P z)).2
  have hφ : Continuous φ := (H.continuous.comp hPc).snd
  let Q : I → O → (fun z : {z : (WeightedPlaneAndMonicCoefficients k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1) ⁻¹' U :=
    fun i t => H.symm (⟨(u, t.1), (hInU3 _ t.2).1⟩, i)
  have hQ : ∀ i t, (Q i t).1.1.1 = (u, t.1) := by
    intro i t
    have := hH (H.symm (⟨(u, t.1), (hInU3 _ t.2).1⟩, i))
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm
  let s : I → O → u.separableRootLocus O := fun i t => ⟨(t.1, (Q i t).1.1.2), by
    have h2 := (Q i t).1.2
    rw [hQ i t] at h2
    exact hMemOfRoot _ ⟨t.2, (hInU3 _ t.2).2, h2⟩⟩
  have hCont : ∀ i, Continuous (s i) := by
    intro i
    refine Continuous.subtype_mk (Continuous.prodMk continuous_subtype_val ?_) _
    exact ((H.symm.continuous.comp (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
      continuous_const)).subtype_val.subtype_val).snd
  have hSection : ∀ i t, φ (s i t) = i := by
    intro i t
    have : P (s i t) = Q i t := Subtype.ext (Subtype.ext (Prod.ext (hQ i t).symm rfl))
    show (H (P (s i t))).2 = i
    rw [this]
    simp only [Q, Homeomorph.apply_symm_apply]
  have hSectionInv : ∀ z : u.separableRootLocus O, s (φ z) ⟨z.1.1, (hmem z).1⟩ = z := by
    intro z
    have hPz : H (P z) = (⟨(u, z.1.1), (hInU3 _ (hmem z).1).1⟩, φ z) :=
      Prod.ext (Subtype.ext (hH (P z))) rfl
    have : Q (φ z) ⟨z.1.1, (hmem z).1⟩ = P z := H.symm_apply_eq.2 hPz.symm
    apply Subtype.ext
    refine Prod.ext rfl ?_
    show (Q (φ z) ⟨z.1.1, (hmem z).1⟩).1.1.2 = z.1.2
    rw [this]
  have hconn : ∀ i, IsPreconnected (range (s i)) := by
    intro i
    have := isConnected_iff_connectedSpace.1 hO
    exact isPreconnected_range (hCont i)
  have hinj : Function.Injective hφ.connectedComponentsLift := by
    intro a b hab
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨z', rfl⟩ := ConnectedComponents.surjective_coe b
    rw [hφ.connectedComponentsLift_apply_coe, hφ.connectedComponentsLift_apply_coe] at hab
    have h1 : z ∈ range (s (φ z)) := ⟨_, hSectionInv z⟩
    have h2 : z' ∈ range (s (φ z)) := by rw [hab]; exact ⟨_, hSectionInv z'⟩
    exact ConnectedComponents.coe_eq_coe'.2 ((hconn _).subset_connectedComponent h2 h1)
  have hsurj : Function.Surjective hφ.connectedComponentsLift := by
    intro i
    obtain ⟨t, ht⟩ := hO.nonempty
    exact ⟨(s i ⟨t, ht⟩ : ConnectedComponents (u.separableRootLocus O)), by
      rw [hφ.connectedComponentsLift_apply_coe, hSection]⟩
  exact Nat.card_eq_of_bijective _ ⟨hinj, hsurj⟩

theorem local_branch_count_of_separable (hk : 0 < k)
    (hcov : IsCoveringMapOn (fun z : {z : (WeightedPlaneAndMonicCoefficients k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
      {w | (w.1.F w.2).Separable})
    (hopen : IsOpen {w : WeightedPlaneAndMonicCoefficients k d × ℂ | (w.1.F w.2).Separable}) (u : WeightedPlaneAndMonicCoefficients k d) (β : ℂ)
    (hβ : (u.F β).Separable) : u.HasLocalBranchCount β k := by
  obtain ⟨hdisc, U, hxU, hU, -, H, hH⟩ := hcov (u, β) hβ
  have hO : IsOpen {T : ℂ | (u, T) ∈ U ∧ (u.F T).Separable} :=
    (hU.inter hopen).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hO β ⟨hxU, hβ⟩
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  rw [card_connectedComponents_of_trivial u H hH (isConnected_punctured_ball β hr.1)
    (fun T hT => hball (ball_subset_ball hr.2.le hT.1)), card_root_fiber_of_separable hk u β hβ]

end ArithmeticCore.MilnorWood2.RootMonodromy.LocalSheetCountAtSeparable
