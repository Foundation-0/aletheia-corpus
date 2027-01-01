import Ising.Shared.Pressure.Curvature.Calc

/-!
# θ-curvature: conditional variance on disjoint cycles

Let `𝒜` be a finite family of edge sets closed under symmetric difference, and let `C_r`
(`r ∈ I`) be pairwise disjoint members of `𝒜`, each with a marked edge `e_r ∈ C_r`. Every
`A ∈ 𝒜` is uniquely `B ∆ ⋃_{r ∈ S} C_r` with `S ⊆ I` and `B` in the set `R` of members avoiding
all marked edges (`curvTheta_sum_cosets`); for the weights `exp ℓ_u` the bits `r ∈ S` are
independent given `B`, since the weight factorises over the disjoint supports
(`curvTheta_sum_factor`).

`curvTheta_condVar` is the conditional variance inequality: the variance of the additive
statistic `ℓ_v` is at least the average of `Σ_r V_r`, where `V_r` is the two-point variance of
`ℓ_v` when `C_r` is toggled (`curvTheta_pairVar`). The proof computes the second derivative of
`s ↦ log Z(u + s v)` in two ways, over `𝒜` and after summing out the bits, as in
`coerc_condVar`.
-/

open Filter Topology
open scoped symmDiff

namespace Ising3D

noncomputable section

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

section Cosets

variable {𝒜 : Finset (Finset α)} {I : Finset ι} {C : ι → Finset α}

/-- A marked edge lies in the union of a subfamily exactly when its cycle belongs to it. -/
theorem curvTheta_mem_biUnion_iff (hdisj : (I : Set ι).PairwiseDisjoint C) {S : Finset ι}
    (hS : S ⊆ I) {e : ι → α} (he : ∀ r ∈ I, e r ∈ C r) {r : ι} (hr : r ∈ I) :
    e r ∈ S.biUnion C ↔ r ∈ S := by
  constructor
  · intro h
    obtain ⟨r', hr', hm⟩ := Finset.mem_biUnion.1 h
    by_contra hne
    have hrr' : r' ≠ r := fun h' ↦ hne (h' ▸ hr')
    exact Finset.disjoint_left.1 (hdisj (hS hr') hr hrr') hm (he r hr)
  · intro h
    exact Finset.mem_biUnion.2 ⟨r, h, he r hr⟩

/-- The union of a subfamily of the disjoint cycles belongs to `𝒜`. -/
theorem curvTheta_biUnion_mem (h𝒜 : curvTheta_Closed 𝒜) (h0 : ∅ ∈ 𝒜)
    (hC : ∀ r ∈ I, C r ∈ 𝒜) (hdisj : (I : Set ι).PairwiseDisjoint C) {S : Finset ι}
    (hS : S ⊆ I) : S.biUnion C ∈ 𝒜 := by
  induction S using Finset.induction_on with
  | empty => simpa using h0
  | insert r S hrS ih =>
    have hS' : S ⊆ I := (Finset.subset_insert r S).trans hS
    have hr : r ∈ I := hS (Finset.mem_insert_self r S)
    rw [Finset.biUnion_insert]
    have hd : Disjoint (C r) (S.biUnion C) := by
      rw [Finset.disjoint_biUnion_right]
      intro r' hr'
      exact hdisj hr (hS' hr') (fun h ↦ hrS (h ▸ hr'))
    rw [← hd.symmDiff_eq_sup]
    exact h𝒜 _ (hC r hr) _ (ih hS')

/-- The union of a subfamily meets the cycle `C_r` in `C_r` or in `∅`. -/
theorem curvTheta_biUnion_inter (hdisj : (I : Set ι).PairwiseDisjoint C) {S : Finset ι}
    (hS : S ⊆ I) {r : ι} (hr : r ∈ I) :
    S.biUnion C ∩ C r = if r ∈ S then C r else ∅ := by
  split_ifs with h
  · exact Finset.inter_eq_right.2 (Finset.subset_biUnion_of_mem C h)
  · ext x
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨r', hr', hx⟩ hxr
    have hne : r' ≠ r := fun h' ↦ h (h' ▸ hr')
    exact Finset.disjoint_left.1 (hdisj (hS hr') hr hne) hx hxr

/-- An edge of `C_r` lies in the union of a subfamily iff `r` belongs to it. -/
theorem curvTheta_mem_biUnion_of_mem (hdisj : (I : Set ι).PairwiseDisjoint C) {S : Finset ι}
    (hS : S ⊆ I) {r : ι} (hr : r ∈ I) {x : α} (hx : x ∈ C r) :
    x ∈ S.biUnion C ↔ r ∈ S := by
  constructor
  · intro hm
    by_contra hn
    have h2 : x ∈ S.biUnion C ∩ C r := Finset.mem_inter.2 ⟨hm, hx⟩
    rw [curvTheta_biUnion_inter hdisj hS hr] at h2
    simp [hn] at h2
  · intro hm
    exact Finset.mem_biUnion.2 ⟨r, hm, hx⟩

/-- The state of the cycle `C_r` after toggling the subfamily `S`. -/
theorem curvTheta_symmDiff_inter (hdisj : (I : Set ι).PairwiseDisjoint C) {S : Finset ι}
    (hS : S ⊆ I) {r : ι} (hr : r ∈ I) (B : Finset α) :
    (B ∆ S.biUnion C) ∩ C r = if r ∈ S then C r \ B else B ∩ C r := by
  ext x
  by_cases hx : x ∈ C r
  · have hxU := curvTheta_mem_biUnion_of_mem hdisj hS hr hx
    split_ifs with hs <;> simp [Finset.mem_symmDiff, hx, hxU, hs]
  · split_ifs <;> simp [hx]

/-- The complementary state of the cycle `C_r` after toggling the subfamily `S`. -/
theorem curvTheta_sdiff_symmDiff (hdisj : (I : Set ι).PairwiseDisjoint C) {S : Finset ι}
    (hS : S ⊆ I) {r : ι} (hr : r ∈ I) (B : Finset α) :
    C r \ (B ∆ S.biUnion C) = if r ∈ S then B ∩ C r else C r \ B := by
  ext x
  by_cases hx : x ∈ C r
  · have hxU := curvTheta_mem_biUnion_of_mem hdisj hS hr hx
    split_ifs with hs <;> simp [Finset.mem_symmDiff, hx, hxU, hs]
  · split_ifs <;> simp [hx]

omit [DecidableEq ι] in
/-- Splitting an additive weight along the disjoint cycles:
`ℓ_w(X) = ℓ_w(X \ ⋃ C) + Σ_r ℓ_w(X ∩ C_r)`. -/
theorem curvTheta_ell_split (hdisj : (I : Set ι).PairwiseDisjoint C) (w : α → ℝ)
    (X : Finset α) :
    curvTheta_ell w X =
      curvTheta_ell w (X \ I.biUnion C) + ∑ r ∈ I, curvTheta_ell w (X ∩ C r) := by
  unfold curvTheta_ell
  have h2 : (I : Set ι).PairwiseDisjoint fun r ↦ X ∩ C r := fun r hr r' hr' hne ↦
    (hdisj hr hr' hne).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.sum_biUnion h2, ← Finset.inter_biUnion, add_comm,
    Finset.sum_inter_add_sum_sdiff]

/-- **Coset decomposition.** Every member of `𝒜` is uniquely `B ∆ ⋃_{r ∈ S} C_r` with
`S ⊆ I` and `B ∈ 𝒜` avoiding all marked edges. -/
theorem curvTheta_sum_cosets (h𝒜 : curvTheta_Closed 𝒜) (h0 : ∅ ∈ 𝒜)
    (hC : ∀ r ∈ I, C r ∈ 𝒜) (hdisj : (I : Set ι).PairwiseDisjoint C) (e : ι → α)
    (he : ∀ r ∈ I, e r ∈ C r) (F : Finset α → ℝ) :
    ∑ A ∈ 𝒜, F A = ∑ B ∈ 𝒜.filter (fun B ↦ ∀ r ∈ I, e r ∉ B),
      ∑ S ∈ I.powerset, F (B ∆ S.biUnion C) := by
  rw [← Finset.sum_product' (s := 𝒜.filter (fun B ↦ ∀ r ∈ I, e r ∉ B)) (t := I.powerset)
    (f := fun B S ↦ F (B ∆ S.biUnion C))]
  refine Finset.sum_bij' (fun A _ ↦ (A ∆ (I.filter (fun r ↦ e r ∈ A)).biUnion C,
      I.filter (fun r ↦ e r ∈ A))) (fun p _ ↦ p.1 ∆ p.2.biUnion C) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    have hS : I.filter (fun r ↦ e r ∈ A) ⊆ I := Finset.filter_subset _ _
    refine Finset.mem_product.2 ⟨Finset.mem_filter.2
      ⟨h𝒜 _ hA _ (curvTheta_biUnion_mem h𝒜 h0 hC hdisj hS), ?_⟩, Finset.mem_powerset.2 hS⟩
    intro r hr
    rw [Finset.mem_symmDiff, curvTheta_mem_biUnion_iff hdisj hS he hr]
    simp [hr]
  · intro p hp
    obtain ⟨hB, hS⟩ := Finset.mem_product.1 hp
    exact h𝒜 _ (Finset.mem_filter.1 hB).1 _
      (curvTheta_biUnion_mem h𝒜 h0 hC hdisj (Finset.mem_powerset.1 hS))
  · intro A _
    exact symmDiff_symmDiff_cancel_right _ _
  · intro p hp
    obtain ⟨hB, hS⟩ := Finset.mem_product.1 hp
    have hS' := Finset.mem_powerset.1 hS
    have hB' := (Finset.mem_filter.1 hB).2
    have hfilt : I.filter (fun r ↦ e r ∈ p.1 ∆ p.2.biUnion C) = p.2 := by
      ext r
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hr, hm⟩
        rw [Finset.mem_symmDiff, curvTheta_mem_biUnion_iff hdisj hS' he hr] at hm
        have := hB' r hr
        tauto
      · intro hr
        refine ⟨hS' hr, ?_⟩
        rw [Finset.mem_symmDiff, curvTheta_mem_biUnion_iff hdisj hS' he (hS' hr)]
        exact Or.inr ⟨hr, hB' r (hS' hr)⟩
    rw [hfilt, symmDiff_symmDiff_cancel_right]
  · intro A _
    simp only [symmDiff_symmDiff_cancel_right]

/-- The weights of a coset factorise over the cycles:
`Σ_{S ⊆ I} exp ℓ_w(B ∆ ⋃_S C) = exp ℓ_w(B \ ⋃ C) · ∏_r (exp ℓ_w(B ∩ C_r) + exp ℓ_w(C_r \ B))`. -/
theorem curvTheta_sum_exp_coset (hdisj : (I : Set ι).PairwiseDisjoint C) (B : Finset α)
    (w : α → ℝ) :
    ∑ S ∈ I.powerset, Real.exp (curvTheta_ell w (B ∆ S.biUnion C)) =
      Real.exp (curvTheta_ell w (B \ I.biUnion C)) *
        ∏ r ∈ I, (Real.exp (curvTheta_ell w (B ∩ C r)) +
          Real.exp (curvTheta_ell w (C r \ B))) := by
  have key : ∀ S ∈ I.powerset, Real.exp (curvTheta_ell w (B ∆ S.biUnion C)) =
      Real.exp (curvTheta_ell w (B \ I.biUnion C)) *
        ((∏ r ∈ S, Real.exp (curvTheta_ell w (C r \ B))) *
          ∏ r ∈ I \ S, Real.exp (curvTheta_ell w (B ∩ C r))) := by
    intro S hS
    have hS' := Finset.mem_powerset.1 hS
    have hUV : S.biUnion C ⊆ I.biUnion C := Finset.biUnion_subset_biUnion_of_subset_left C hS'
    have h1 : (B ∆ S.biUnion C) \ I.biUnion C = B \ I.biUnion C := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_symmDiff]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact ⟨h.1, hx⟩
        · exact absurd (hUV h.1) hx
      · rintro ⟨hb, hx⟩
        exact ⟨Or.inl ⟨hb, fun h ↦ hx (hUV h)⟩, hx⟩
    have h2 : ∀ r ∈ I, Real.exp (curvTheta_ell w ((B ∆ S.biUnion C) ∩ C r)) =
        if r ∈ S then Real.exp (curvTheta_ell w (C r \ B))
        else Real.exp (curvTheta_ell w (B ∩ C r)) := fun r hr ↦ by
      rw [curvTheta_symmDiff_inter hdisj hS' hr]
      split_ifs <;> rfl
    rw [curvTheta_ell_split hdisj w (B ∆ S.biUnion C), h1, Real.exp_add, Real.exp_sum,
      Finset.prod_congr rfl h2, Finset.prod_ite, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hS', Finset.filter_notMem_eq_sdiff]
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← Finset.prod_add]
  congr 1
  exact Finset.prod_congr rfl fun r _ ↦ add_comm _ _

/-- The coset potential `Ψ_w(B) = ℓ_w(B \ ⋃ C) + Σ_r log(exp ℓ_w(B ∩ C_r) + exp ℓ_w(C_r \ B))`,
the logarithm of the total weight of the coset of `B`. -/
def curvTheta_Psi (I : Finset ι) (C : ι → Finset α) (w : α → ℝ) (B : Finset α) : ℝ :=
  curvTheta_ell w (B \ I.biUnion C) + ∑ r ∈ I, Real.log (Real.exp (curvTheta_ell w (B ∩ C r)) +
    Real.exp (curvTheta_ell w (C r \ B)))

/-- **Summing out the cycle bits.** For an observable `γ` that is constant on cosets,
`Σ_{A ∈ 𝒜} γ(A) exp ℓ_w(A) = Σ_{B ∈ R} γ(B) exp Ψ_w(B)`. -/
theorem curvTheta_sum_factor (h𝒜 : curvTheta_Closed 𝒜) (h0 : ∅ ∈ 𝒜)
    (hC : ∀ r ∈ I, C r ∈ 𝒜) (hdisj : (I : Set ι).PairwiseDisjoint C) (e : ι → α)
    (he : ∀ r ∈ I, e r ∈ C r) (γ : Finset α → ℝ)
    (hγ : ∀ B ∈ 𝒜, ∀ S ⊆ I, γ (B ∆ S.biUnion C) = γ B) (w : α → ℝ) :
    ∑ A ∈ 𝒜, γ A * Real.exp (curvTheta_ell w A) =
      ∑ B ∈ 𝒜.filter (fun B ↦ ∀ r ∈ I, e r ∉ B), γ B * Real.exp (curvTheta_Psi I C w B) := by
  rw [curvTheta_sum_cosets h𝒜 h0 hC hdisj e he]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hB' := (Finset.mem_filter.1 hB).1
  have e1 : ∀ S ∈ I.powerset, γ (B ∆ S.biUnion C) * Real.exp (curvTheta_ell w (B ∆ S.biUnion C)) =
      γ B * Real.exp (curvTheta_ell w (B ∆ S.biUnion C)) := fun S hS ↦ by
    rw [hγ B hB' S (Finset.mem_powerset.1 hS)]
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, curvTheta_sum_exp_coset hdisj B w,
    curvTheta_Psi, Real.exp_add, Real.exp_sum]
  congr 2
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Real.exp_log (by positivity)]

/-- The two-point variance of `C_r` is the same on the whole coset. -/
theorem curvTheta_pairVar_symmDiff (hdisj : (I : Set ι).PairwiseDisjoint C) {S : Finset ι}
    (hS : S ⊆ I) {r : ι} (hr : r ∈ I) (u v : α → ℝ) (B : Finset α) :
    curvTheta_pairVar u v (C r) (B ∆ S.biUnion C) = curvTheta_pairVar u v (C r) B := by
  unfold curvTheta_pairVar
  rw [curvTheta_symmDiff_inter hdisj hS hr, curvTheta_sdiff_symmDiff hdisj hS hr]
  split_ifs
  · ring
  · rfl

end Cosets

/-- **Conditional variance on disjoint cycles.** If `𝒜` is closed under symmetric difference
and the `C_r` (`r ∈ I`) are pairwise disjoint members of `𝒜` with marked edges `e_r ∈ C_r`,
then `⟨Σ_r V_r⟩ ≤ Var(ℓ_v)` in the weights `exp ℓ_u`, where `V_r(A)` is the two-point variance
of `ℓ_v` under toggling `C_r` at `A` (`curvTheta_pairVar`). -/
theorem curvTheta_condVar {𝒜 : Finset (Finset α)} (h𝒜 : curvTheta_Closed 𝒜)
    (hne : 𝒜.Nonempty) (I : Finset ι) (C : ι → Finset α) (hC : ∀ r ∈ I, C r ∈ 𝒜)
    (hdisj : (I : Set ι).PairwiseDisjoint C) (e : ι → α) (he : ∀ r ∈ I, e r ∈ C r)
    (u v : α → ℝ) :
    curvTheta_avg 𝒜 u (fun A ↦ ∑ r ∈ I, curvTheta_pairVar u v (C r) A) ≤
      curvTheta_var 𝒜 u v := by
  obtain ⟨A₀, hA₀⟩ := hne
  have h0 : ∅ ∈ 𝒜 := by simpa using h𝒜 A₀ hA₀ A₀ hA₀
  set R := 𝒜.filter (fun B ↦ ∀ r ∈ I, e r ∉ B) with hR
  have hRne : R.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨h0, fun r _ ↦ Finset.notMem_empty _⟩⟩
  set V := I.biUnion C with hV
  set φ : Finset α → ℝ → ℝ := fun B s ↦
    curvTheta_ell u (B \ V) + s * curvTheta_ell v (B \ V) +
      ∑ r ∈ I, curvTheta_two (curvTheta_ell u (B ∩ C r)) (curvTheta_ell v (B ∩ C r))
        (curvTheta_ell u (C r \ B)) (curvTheta_ell v (C r \ B)) s with hφdef
  set φ' : Finset α → ℝ → ℝ := fun B s ↦
    curvTheta_ell v (B \ V) +
      ∑ r ∈ I, curvTheta_two' (curvTheta_ell u (B ∩ C r)) (curvTheta_ell v (B ∩ C r))
        (curvTheta_ell u (C r \ B)) (curvTheta_ell v (C r \ B)) s with hφ'def
  set φ'' : Finset α → ℝ → ℝ := fun B s ↦
    ∑ r ∈ I, curvTheta_two'' (curvTheta_ell u (B ∩ C r)) (curvTheta_ell v (B ∩ C r))
        (curvTheta_ell u (C r \ B)) (curvTheta_ell v (C r \ B)) s with hφ''def
  have hφ : ∀ B (s : ℝ), HasDerivAt (φ B) (φ' B s) s := fun B s ↦ by
    have h := ((hasDerivAt_mul_const (curvTheta_ell v (B \ V))).const_add
      (curvTheta_ell u (B \ V))).add
      (HasDerivAt.fun_sum fun r (_ : r ∈ I) ↦ curvTheta_hasDerivAt_two
        (curvTheta_ell u (B ∩ C r)) (curvTheta_ell v (B ∩ C r))
        (curvTheta_ell u (C r \ B)) (curvTheta_ell v (C r \ B)) s)
    convert h using 1
  have hφ' : ∀ B (s : ℝ), HasDerivAt (φ' B) (φ'' B s) s := fun B s ↦ by
    have h := (HasDerivAt.fun_sum fun r (_ : r ∈ I) ↦ curvTheta_hasDerivAt_two'
        (curvTheta_ell u (B ∩ C r)) (curvTheta_ell v (B ∩ C r))
        (curvTheta_ell u (C r \ B)) (curvTheta_ell v (C r \ B)) s).const_add
      (curvTheta_ell v (B \ V))
    convert h using 1
  have hPsi : ∀ B (s : ℝ), curvTheta_Psi I C (u + s • v) B = φ B s := fun B s ↦ by
    simp only [curvTheta_Psi, curvTheta_ell_add_smul, curvTheta_two, hφdef, hV]
  have hZ : ∀ s : ℝ, curvTheta_Z 𝒜 (u + s • v) = ∑ B ∈ R, Real.exp (φ B s) := by
    intro s
    have h := curvTheta_sum_factor h𝒜 h0 hC hdisj e he (fun _ ↦ 1) (fun _ _ _ _ ↦ rfl)
      (u + s • v)
    simp only [one_mul] at h
    rw [curvTheta_Z, h]
    exact Finset.sum_congr rfl fun B _ ↦ by rw [hPsi]
  have hmean : ∀ s : ℝ, curvTheta_avg 𝒜 (u + s • v) (curvTheta_ell v) =
      (∑ B ∈ R, φ' B s * Real.exp (φ B s)) / ∑ B ∈ R, Real.exp (φ B s) := by
    intro s
    have h1 := curvTheta_hasDerivAt_logZ ⟨A₀, hA₀⟩ u v s
    have h2 := coerc_logSumExp_hasDerivAt R hRne φ φ' s (fun B _ ↦ hφ B s)
    have hfun : (fun y ↦ Real.log (curvTheta_Z 𝒜 (u + y • v))) =
        fun y ↦ Real.log (∑ B ∈ R, Real.exp (φ B y)) := funext fun y ↦ by rw [hZ y]
    rw [hfun] at h1
    exact h1.unique h2
  have hV1 := curvTheta_hasDerivAt_avg ⟨A₀, hA₀⟩ u v 0
  rw [funext hmean] at hV1
  have hV2 := coerc_logSumExp_hasDerivAt_mean R hRne φ φ' φ'' 0 (fun B _ ↦ hφ B 0)
    (fun B _ ↦ hφ' B 0)
  have hvar := hV1.unique hV2
  simp only [zero_smul, add_zero] at hvar
  have hsq := coerc_sq_mean_le R (fun B ↦ φ' B 0) (fun B ↦ Real.exp (φ B 0))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hRne)
  have hγ : curvTheta_avg 𝒜 u (fun A ↦ ∑ r ∈ I, curvTheta_pairVar u v (C r) A) =
      (∑ B ∈ R, φ'' B 0 * Real.exp (φ B 0)) / ∑ B ∈ R, Real.exp (φ B 0) := by
    have hnum := curvTheta_sum_factor h𝒜 h0 hC hdisj e he
      (fun A ↦ ∑ r ∈ I, curvTheta_pairVar u v (C r) A)
      (fun B _ S hS ↦ Finset.sum_congr rfl fun r hr ↦
        curvTheta_pairVar_symmDiff hdisj hS hr u v B) u
    have hZ0 := hZ 0
    simp only [zero_smul, add_zero] at hZ0
    unfold curvTheta_avg
    rw [hnum, hZ0]
    refine congrArg (· / ∑ B ∈ R, Real.exp (φ B 0)) (Finset.sum_congr rfl fun B _ ↦ ?_)
    have hP := hPsi B 0
    simp only [zero_smul, add_zero] at hP
    rw [hP]
    refine congrArg (· * Real.exp (φ B 0)) ?_
    simp only [hφ''def, curvTheta_two'', curvTheta_pairVar, zero_mul, add_zero]
  rw [hγ, hvar]
  have hsplit : ∑ B ∈ R, (φ'' B 0 + φ' B 0 ^ 2) * Real.exp (φ B 0) =
      ∑ B ∈ R, φ'' B 0 * Real.exp (φ B 0) + ∑ B ∈ R, φ' B 0 ^ 2 * Real.exp (φ B 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun B _ ↦ by ring
  rw [hsplit, add_div]
  linarith

end

end Ising3D
