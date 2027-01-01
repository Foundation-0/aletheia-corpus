import Ising.Shared.Anisotropic.NormalForms.NormalLoc

/-!
# The cluster property of products of exponentials of connected local generators

For a bond set `K` let `N|_K` be the matrix with the variables of the bonds outside `K` set to
`0` (`bondRestrict`). Let `K₁, K₂` be bond sets without common site.

* Local matrices whose coefficients are supported in `K₁` resp. `K₂` commute
  (`combAN_commute_of_disjoint`): they act on disjoint sets of sites.
* For a local matrix `X` with connected support and no constant term,
  `X|_{K₁ ∪ K₂} = X|_{K₁} + X|_{K₂}` (`combAN_res_union`): a connected support inside
  `K₁ ∪ K₂` lies in `K₁` or in `K₂`.
* Hence, for a product `P = ∏ exp X_i` of truncated exponentials of such generators,
  `P|_{K₁ ∪ K₂} ≡ P|_{K₁} P|_{K₂}` modulo degree `> N` (`combAN_prodExp_cluster`), using
  `exp (a + b) = exp a exp b` for commuting nilpotent `a, b`.
* `combAN_coeff_eq_of_not_connected`: if two such products agree modulo degree `> d`
  (`d < N`), then their coefficients of degree `d + 1` with disconnected support agree. This is
  the connectedness of the generators produced by the homological step of Lemma `aniso:normal`.
-/

open Finset
open scoped Matrix

namespace Ising3D

variable {Ω : Finset Site}

/-! ### Restriction -/

/-- The matrix with the variables of the bonds outside `K` set to `0`. -/
noncomputable def combAN_res (K : Finset Bond) (N : combA_Mat Ω) : combA_Mat Ω :=
  N.map (bondRestrict K)

/-- The coefficients of a restricted matrix. -/
theorem combAN_coeff_res (K : Finset Bond) (N : combA_Mat Ω) (S' S : combA_State Ω)
    (ν : Bond →₀ ℕ) : MvPowerSeries.coeff ν (combAN_res K N S' S) =
      if ν.support ⊆ K then MvPowerSeries.coeff ν (N S' S) else 0 := rfl

/-- The non-zero coefficients of `N|_K` are supported in `K`. -/
theorem combAN_res_sup (K : Finset Bond) (N : combA_Mat Ω) {S' S : combA_State Ω}
    {ν : Bond →₀ ℕ} (h : MvPowerSeries.coeff ν (combAN_res K N S' S) ≠ 0) : ν.support ⊆ K := by
  rw [combAN_coeff_res] at h
  by_contra h'
  simp [h'] at h

/-- Restriction preserves locality. -/
theorem combAN_loc_res {𝔅 : Finset Bond} {N : combA_Mat Ω} (h : combAN_Loc 𝔅 N)
    (K : Finset Bond) : combAN_Loc 𝔅 (combAN_res K N) := by
  refine ⟨fun S' S ν hν ↦ h.sup S' S ν ?_, fun S' S ν hν ↦ h.grading S' S ν ?_,
    fun ν S T S' T' hST hS hT ↦ ?_⟩
  · intro h0
    rw [combAN_coeff_res, h0, ite_self] at hν
    exact hν rfl
  · intro h0
    rw [combAN_coeff_res, h0, ite_self] at hν
    exact hν rfl
  · rw [combAN_coeff_res, combAN_coeff_res, h.localized ν S T S' T' hST hS hT]

/-- Restriction preserves the order. -/
theorem combAN_ord_res {j : ℕ} {N : combA_Mat Ω} (h : combAN_Ord j N) (K : Finset Bond) :
    combAN_Ord j (combAN_res K N) :=
  fun S' S μ hμ ↦ by rw [combAN_coeff_res, h S' S μ hμ, ite_self]

/-- Restriction preserves agreement modulo degree `> d`. -/
theorem combAN_eqModDeg_res {d : ℕ} {M N : combA_Mat Ω} (h : combA_EqModDeg d M N)
    (K : Finset Bond) : combA_EqModDeg d (combAN_res K M) (combAN_res K N) :=
  fun S' S μ hμ ↦ by rw [combAN_coeff_res, combAN_coeff_res, h S' S μ hμ]

/-- Restriction is multiplicative. -/
theorem combAN_res_mul (K : Finset Bond) (M N : combA_Mat Ω) :
    combAN_res K (M * N) = combAN_res K M * combAN_res K N :=
  Matrix.map_mul

/-- Restriction is additive. -/
theorem combAN_res_add (K : Finset Bond) (M N : combA_Mat Ω) :
    combAN_res K (M + N) = combAN_res K M + combAN_res K N := by
  ext S' S
  simp [combAN_res, Matrix.map_apply]

/-- Restriction commutes with differences. -/
theorem combAN_res_sub (K : Finset Bond) (M N : combA_Mat Ω) :
    combAN_res K (M - N) = combAN_res K M - combAN_res K N := by
  ext S' S
  simp [combAN_res, Matrix.map_apply]

/-- Restriction fixes the identity. -/
theorem combAN_res_one (K : Finset Bond) : combAN_res K (1 : combA_Mat Ω) = 1 := by
  ext S' S
  simp only [combAN_res, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Restriction commutes with constant scalars. -/
theorem combAN_res_smul (K : Finset Bond) (c : RatFunc ℚ) (M : combA_Mat Ω) :
    combAN_res K ((MvPowerSeries.C c : BondSeries) • M) =
      (MvPowerSeries.C c : BondSeries) • combAN_res K M := by
  ext S' S
  simp only [combAN_res, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    bondRestrict_C]

/-- Restriction commutes with finite sums. -/
theorem combAN_res_sum (K : Finset Bond) {ι : Type*} (s : Finset ι) (M : ι → combA_Mat Ω) :
    combAN_res K (∑ i ∈ s, M i) = ∑ i ∈ s, combAN_res K (M i) := by
  ext S' S
  simp only [combAN_res, Matrix.map_apply, Matrix.sum_apply, map_sum]

/-- Restriction commutes with powers. -/
theorem combAN_res_pow (K : Finset Bond) (X : combA_Mat Ω) (k : ℕ) :
    combAN_res K (X ^ k) = combAN_res K X ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, combAN_res_one]
  | succ k ih => rw [pow_succ, pow_succ, combAN_res_mul, ih]

/-- Restriction commutes with the truncated exponential. -/
theorem combAN_res_expTrunc (K : Finset Bond) (X : combA_Mat Ω) (d : ℕ) :
    combAN_res K (combA_expTrunc X d) = combA_expTrunc (combAN_res K X) d := by
  rw [combA_expTrunc, combA_expTrunc, combAN_res_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [combAN_res_smul, combAN_res_pow]

/-! ### Commutation of local operators on disjoint sites -/

/-- Two bond sets without common site have no common bond. -/
theorem combAN_not_mem_of_disjoint {K₁ K₂ : Finset Bond}
    (hK : Disjoint (sitesOf K₁) (sitesOf K₂)) {b : Bond} (h₁ : b ∈ K₁) : b ∉ K₂ := by
  intro h₂
  exact Finset.disjoint_left.mp hK ((mem_sitesOf_iff K₁ b.1).mpr ⟨b, h₁, Or.inl rfl⟩)
    ((mem_sitesOf_iff K₂ b.1).mpr ⟨b, h₂, Or.inl rfl⟩)

/-- Local matrices whose coefficients are supported in bond sets without common site
commute. -/
theorem combAN_commute_of_disjoint {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω)
    {K₁ K₂ : Finset Bond} (hK : Disjoint (sitesOf K₁) (sitesOf K₂)) {N₁ N₂ : combA_Mat Ω}
    (h₁ : combAN_Loc 𝔅 N₁) (h₂ : combAN_Loc 𝔅 N₂)
    (hs₁ : ∀ S' S ν, MvPowerSeries.coeff ν (N₁ S' S) ≠ 0 → ν.support ⊆ K₁)
    (hs₂ : ∀ S' S ν, MvPowerSeries.coeff ν (N₂ S' S) ≠ 0 → ν.support ⊆ K₂) :
    N₁ * N₂ = N₂ * N₁ := by
  classical
  ext S' S ν
  have hswap : ∀ f : (Bond →₀ ℕ) × (Bond →₀ ℕ) → RatFunc ℚ,
      ∑ p ∈ antidiagonal ν, f p = ∑ p ∈ antidiagonal ν, f p.swap := fun f ↦
    Finset.sum_nbij' Prod.swap Prod.swap (by simp [add_comm]) (by simp [add_comm]) (by simp)
      (by simp) (by simp)
  rw [combAN_coeff_mul_apply, combAN_coeff_mul_apply, hswap (fun p ↦ ∑ U : combA_State Ω,
      MvPowerSeries.coeff p.1 (N₂ S' U) * MvPowerSeries.coeff p.2 (N₁ U S))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  by_cases hp1 : p.1.support ⊆ 𝔅 ∧ p.1.support ⊆ K₁
  swap
  · have hz : ∀ U V, MvPowerSeries.coeff p.1 (N₁ U V) = 0 := fun U V ↦ by
      by_contra h0
      exact hp1 ⟨h₁.sup U V p.1 h0, hs₁ U V p.1 h0⟩
    simp [hz]
  by_cases hp2 : p.2.support ⊆ 𝔅 ∧ p.2.support ⊆ K₂
  swap
  · have hz : ∀ U V, MvPowerSeries.coeff p.2 (N₂ U V) = 0 := fun U V ↦ by
      by_contra h0
      exact hp2 ⟨h₂.sup U V p.2 h0, hs₂ U V p.2 h0⟩
    simp [hz]
  rw [combAN_sum_shift h𝔅 h₂ _ S hp2.1, combAN_sum_shift h𝔅 h₁ _ S hp1.1]
  -- the boundary of each part avoids the sites of the other part
  have hdisj : ∀ (A : Finset Site) {μ μ' : Bond →₀ ℕ}, μ.support ⊆ K₁ → μ'.support ⊆ K₂ →
      symmDiff A (combA_bdry μ') ∩ sitesOf μ.support = A ∩ sitesOf μ.support ∧
        symmDiff A (combA_bdry μ) ∩ sitesOf μ'.support = A ∩ sitesOf μ'.support := by
    intro A μ μ' hμ hμ'
    have hs1 : sitesOf μ.support ⊆ sitesOf K₁ := sitesOf_mono hμ
    have hs2 : sitesOf μ'.support ⊆ sitesOf K₂ := sitesOf_mono hμ'
    have hb1 : combA_bdry μ ⊆ sitesOf K₁ := (combAN_bdry_subset_sitesOf μ).trans hs1
    have hb2 : combA_bdry μ' ⊆ sitesOf K₂ := (combAN_bdry_subset_sitesOf μ').trans hs2
    constructor
    · rw [combAN_symmDiff_inter, Finset.disjoint_iff_inter_eq_empty.mp
        ((hK.symm.mono_left hb2).mono_right hs1)]
      exact symmDiff_bot _
    · rw [combAN_symmDiff_inter, Finset.disjoint_iff_inter_eq_empty.mp
        ((hK.mono_left hb1).mono_right hs2)]
      exact symmDiff_bot _
  have hd := hdisj (S : Finset Site) hp1.2 hp2.2
  by_cases hS' : (S' : Finset Site) =
      symmDiff (symmDiff (S : Finset Site) (combA_bdry p.2)) (combA_bdry p.1)
  · have e1 := h₁.localized p.1 (combAN_shift h𝔅 S hp2.1) S S' (combAN_shift h𝔅 S hp1.1)
      (by rw [combAN_shift_coe]; exact hd.1) hS' rfl
    have e2 := h₂.localized p.2 (combAN_shift h𝔅 S hp1.1) S S' (combAN_shift h𝔅 S hp2.1)
      (by rw [combAN_shift_coe]; exact hd.2)
      (by rw [combAN_shift_coe, hS', symmDiff_right_comm]) rfl
    rw [e1, e2, mul_comm]
  · have z1 : MvPowerSeries.coeff p.1 (N₁ S' (combAN_shift h𝔅 S hp2.1)) = 0 := by
      by_contra h0
      exact hS' (h₁.grading _ _ p.1 h0)
    have z2 : MvPowerSeries.coeff p.2 (N₂ S' (combAN_shift h𝔅 S hp1.1)) = 0 := by
      by_contra h0
      have := h₂.grading _ _ p.2 h0
      rw [combAN_shift_coe, symmDiff_right_comm] at this
      exact hS' this
    rw [z1, z2, zero_mul, zero_mul]

/-! ### Connected supports and site-disjoint bond sets -/

/-- A connected bond set inside the union of two bond sets without common site lies in one of
them. -/
theorem combAN_subset_or_subset {J K₁ K₂ : Finset Bond} (hJ : bondConnects J (sitesOf J))
    (hsub : J ⊆ K₁ ∪ K₂) (hK : Disjoint (sitesOf K₁) (sitesOf K₂)) : J ⊆ K₁ ∨ J ⊆ K₂ := by
  by_contra h
  simp only [not_or, Finset.not_subset] at h
  obtain ⟨⟨b₂, hb₂J, hb₂K₁⟩, ⟨b₁, hb₁J, hb₁K₂⟩⟩ := h
  have hb₁ : b₁ ∈ K₁ := (Finset.mem_union.mp (hsub hb₁J)).resolve_right hb₁K₂
  have hb₂ : b₂ ∈ K₂ := (Finset.mem_union.mp (hsub hb₂J)).resolve_left hb₂K₁
  have hx : b₁.1 ∈ sitesOf J := (mem_sitesOf_iff J _).mpr ⟨b₁, hb₁J, Or.inl rfl⟩
  have hy : b₂.1 ∈ sitesOf J := (mem_sitesOf_iff J _).mpr ⟨b₂, hb₂J, Or.inl rfl⟩
  have hreach := hJ _ hx _ hy
  have hmem : b₂.1 ∈ sitesOf K₁ := by
    refine mem_of_reachable_of_adj_closed (T := {z | z ∈ sitesOf K₁}) hreach
      ((mem_sitesOf_iff K₁ _).mpr ⟨b₁, hb₁, Or.inl rfl⟩) ?_
    intro u v hu huv
    obtain ⟨b, hb, hbuv⟩ := (bondGraph_adj_iff J u v).mp huv
    have hbu : b.1 = u ∨ b.1 + unitVec b.2 = u := by
      rcases hbuv with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hbv : b.1 = v ∨ b.1 + unitVec b.2 = v := by
      rcases hbuv with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr h2
      · exact Or.inl h1
    rcases Finset.mem_union.mp (hsub hb) with hbK | hbK
    · exact (mem_sitesOf_iff K₁ v).mpr ⟨b, hbK, hbv⟩
    · exact absurd ((mem_sitesOf_iff K₂ u).mpr ⟨b, hbK, hbu⟩)
        (Finset.disjoint_left.mp hK hu)
  exact Finset.disjoint_left.mp hK hmem ((mem_sitesOf_iff K₂ _).mpr ⟨b₂, hb₂, Or.inl rfl⟩)

/-- For a matrix with connected support and no constant term,
`X|_{K₁ ∪ K₂} = X|_{K₁} + X|_{K₂}` when `K₁, K₂` have no common site. -/
theorem combAN_res_union {X : combA_Mat Ω} (hc : combAN_Conn X) (h0 : combAN_Ord 1 X)
    {K₁ K₂ : Finset Bond} (hK : Disjoint (sitesOf K₁) (sitesOf K₂)) :
    combAN_res (K₁ ∪ K₂) X = combAN_res K₁ X + combAN_res K₂ X := by
  ext S' S ν
  rw [Matrix.add_apply, map_add, combAN_coeff_res, combAN_coeff_res, combAN_coeff_res]
  by_cases hν : MvPowerSeries.coeff ν (X S' S) = 0
  · simp [hν]
  have hconn := hc S' S ν hν
  have hne : ν.support.Nonempty := by
    refine Finset.ne_empty_iff_nonempty.mp fun h ↦ ?_
    rw [Finsupp.support_eq_empty] at h
    subst h
    exact hν (h0 S' S 0 (by rw [map_zero]; omega))
  by_cases h12 : ν.support ⊆ K₁ ∪ K₂
  · rcases combAN_subset_or_subset hconn h12 hK with h1 | h2
    · have h2 : ¬ ν.support ⊆ K₂ := fun h2 ↦ by
        obtain ⟨b, hb⟩ := hne
        exact combAN_not_mem_of_disjoint hK (h1 hb) (h2 hb)
      simp [h12, h1, h2]
    · have h1 : ¬ ν.support ⊆ K₁ := fun h1 ↦ by
        obtain ⟨b, hb⟩ := hne
        exact combAN_not_mem_of_disjoint hK (h1 hb) (h2 hb)
      simp [h12, h1, h2]
  · have h1 : ¬ ν.support ⊆ K₁ := fun h ↦ h12 (h.trans Finset.subset_union_left)
    have h2 : ¬ ν.support ⊆ K₂ := fun h ↦ h12 (h.trans Finset.subset_union_right)
    simp [h12, h1, h2]

/-- A bond set that is not connected splits into two non-empty bond sets without common site. -/
theorem combAN_split {J : Finset Bond} (h : ¬ bondConnects J (sitesOf J)) :
    ∃ K₁ K₂ : Finset Bond, K₁ ∪ K₂ = J ∧ Disjoint (sitesOf K₁) (sitesOf K₂) ∧
      K₁.Nonempty ∧ K₂.Nonempty := by
  classical
  obtain ⟨A, hA, ⟨x, hx⟩, ⟨y, hy⟩⟩ := exists_cut_of_not_bondConnects h
  refine ⟨J.filter (fun b ↦ b.1 ∈ A), J.filter (fun b ↦ b.1 ∉ A),
    Finset.filter_union_filter_not_eq (p := fun b : Bond ↦ b.1 ∈ A) J, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨b, hb, hbz⟩ := (mem_sitesOf_iff _ z).mp hz1
    obtain ⟨b', hb', hb'z⟩ := (mem_sitesOf_iff _ z).mp hz2
    rw [Finset.mem_filter] at hb hb'
    have hzA : z ∈ A := by
      rcases hbz with rfl | rfl
      · exact hb.2
      · exact (hA b hb.1).mp hb.2
    rcases hb'z with rfl | rfl
    · exact hb'.2 hzA
    · exact hb'.2 ((hA b' hb'.1).mpr hzA)
  · rw [Finset.mem_inter] at hx
    obtain ⟨b, hb, hbx⟩ := (mem_sitesOf_iff J x).mp hx.1
    refine ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩⟩
    rcases hbx with rfl | rfl
    · exact hx.2
    · exact (hA b hb).mpr hx.2
  · rw [Finset.mem_sdiff] at hy
    obtain ⟨b, hb, hby⟩ := (mem_sitesOf_iff J y).mp hy.1
    refine ⟨b, Finset.mem_filter.mpr ⟨hb, fun hbA ↦ hy.2 ?_⟩⟩
    rcases hby with rfl | rfl
    · exact hbA
    · exact (hA b hb).mp hbA

/-! ### Products of exponentials -/

/-- The product `exp X₁ exp X₂ ⋯` of the exponentials truncated at degree `N`. -/
noncomputable def combAN_prodExp (N : ℕ) (L : List (combA_Mat Ω)) : combA_Mat Ω :=
  (L.map fun X ↦ combA_expTrunc X N).prod

/-- The empty product. -/
theorem combAN_prodExp_nil (N : ℕ) : combAN_prodExp N ([] : List (combA_Mat Ω)) = 1 := rfl

/-- The product recursion. -/
theorem combAN_prodExp_cons (N : ℕ) (X : combA_Mat Ω) (L : List (combA_Mat Ω)) :
    combAN_prodExp N (X :: L) = combA_expTrunc X N * combAN_prodExp N L := by
  simp [combAN_prodExp]

/-- Products of exponentials of a concatenation. -/
theorem combAN_prodExp_append (N : ℕ) (L₁ L₂ : List (combA_Mat Ω)) :
    combAN_prodExp N (L₁ ++ L₂) = combAN_prodExp N L₁ * combAN_prodExp N L₂ := by
  simp [combAN_prodExp, List.map_append, List.prod_append]

/-- Restriction of a product of exponentials. -/
theorem combAN_res_prodExp (K : Finset Bond) (N : ℕ) (L : List (combA_Mat Ω)) :
    combAN_res K (combAN_prodExp N L) = combAN_prodExp N (L.map (combAN_res K)) := by
  induction L with
  | nil => rw [combAN_prodExp_nil, List.map_nil, combAN_prodExp_nil, combAN_res_one]
  | cons X L ih =>
    rw [combAN_prodExp_cons, combAN_res_mul, combAN_res_expTrunc, ih, List.map_cons,
      combAN_prodExp_cons]

/-- The generators: local, with connected support and without constant term. -/
def combAN_Gen (𝔅 : Finset Bond) (X : combA_Mat Ω) : Prop :=
  combAN_Loc 𝔅 X ∧ combAN_Conn X ∧ combAN_Ord 1 X

/-- A matrix commuting with `B` has a truncated exponential commuting with `B`. -/
theorem combAN_commute_expTrunc {A B : combA_Mat Ω} (h : Commute A B) (d : ℕ) :
    Commute (combA_expTrunc A d) B :=
  Commute.sum_left _ _ _ fun k _ ↦ (h.pow_left k).smul_left _

/-- A product of exponentials of matrices commuting with `B` commutes with `B`. -/
theorem combAN_commute_prodExp {B : combA_Mat Ω} (N : ℕ) {L : List (combA_Mat Ω)}
    (h : ∀ X ∈ L, Commute X B) : Commute (combAN_prodExp N L) B := by
  induction L with
  | nil => exact Commute.one_left B
  | cons X L ih =>
    rw [combAN_prodExp_cons]
    exact (combAN_commute_expTrunc (h X (List.mem_cons_self ..)) N).mul_left
      (ih fun Y hY ↦ h Y (List.mem_cons_of_mem X hY))

/-- The truncated exponential of a matrix of order `1` minus the identity has order `1`. -/
theorem combAN_ord_expTrunc_sub_one {X : combA_Mat Ω} (hX : combAN_Ord 1 X) (d : ℕ) :
    combAN_Ord 1 (combA_expTrunc X d - 1) := by
  refine combAN_ord_one_of_noConst fun S' S ↦ ?_
  have h0 : ∀ S' S, MvPowerSeries.constantCoeff (X S' S) = 0 := fun S' S ↦ by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hX S' S 0 (by rw [map_zero]; omega)
  rw [Matrix.sub_apply, map_sub, combAN_constantCoeff_expTrunc h0, Matrix.one_apply]
  split_ifs <;> simp

/-- A product of exponentials of matrices of order `1` minus the identity has order `1`. -/
theorem combAN_ord_prodExp_sub_one (N : ℕ) {L : List (combA_Mat Ω)}
    (h : ∀ X ∈ L, combAN_Ord 1 X) : combAN_Ord 1 (combAN_prodExp N L - 1) := by
  induction L with
  | nil => rw [combAN_prodExp_nil, sub_self]; exact combAN_ord_zero 1
  | cons X L ih =>
    rw [combAN_prodExp_cons]
    have e : combA_expTrunc X N * combAN_prodExp N L - 1 =
        (combA_expTrunc X N - 1) * combAN_prodExp N L + (combAN_prodExp N L - 1) := by
      noncomm_ring
    rw [e]
    refine combAN_ord_add ?_ (ih fun Y hY ↦ h Y (List.mem_cons_of_mem X hY))
    have h0 : combAN_Ord 0 (combAN_prodExp N L) := fun _ _ _ hμ ↦ absurd hμ (Nat.not_lt_zero _)
    exact combAN_ord_mul (combAN_ord_expTrunc_sub_one (h X (List.mem_cons_self ..)) N) h0

/-- **Cluster property.** For bond sets `K₁, K₂` without common site and a product `P` of
exponentials of generators, `P|_{K₁ ∪ K₂} ≡ P|_{K₁} P|_{K₂}` modulo degree `> j`, `j ≤ N`. -/
theorem combAN_prodExp_cluster {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) {K₁ K₂ : Finset Bond}
    (hK : Disjoint (sitesOf K₁) (sitesOf K₂)) {j N : ℕ} (hjN : j ≤ N)
    (L : List (combA_Mat Ω)) (hL : ∀ X ∈ L, combAN_Gen 𝔅 X) :
    (combAN_res (K₁ ∪ K₂) (combAN_prodExp N L)).map (combAN_degMk j) =
      (combAN_res K₁ (combAN_prodExp N L) * combAN_res K₂ (combAN_prodExp N L)).map
        (combAN_degMk j) := by
  induction L with
  | nil =>
    rw [combAN_prodExp_nil, combAN_res_one, combAN_res_one, combAN_res_one, mul_one]
  | cons X L ih =>
    have hX := hL X (List.mem_cons_self ..)
    have ih' := ih fun Y hY ↦ hL Y (List.mem_cons_of_mem X hY)
    -- the two restrictions of the generator commute
    have hcomm : ∀ Y ∈ X :: L, Commute (combAN_res K₂ X) (combAN_res K₁ Y) := by
      intro Y hY
      have hY' := hL Y hY
      exact (combAN_commute_of_disjoint h𝔅 hK (combAN_loc_res hY'.1 K₁) (combAN_loc_res hX.1 K₂)
        (fun _ _ _ h ↦ combAN_res_sup K₁ Y h) (fun _ _ _ h ↦ combAN_res_sup K₂ X h)).symm
    have hc12 : Commute ((combAN_res K₁ X).map (combAN_degMk j))
        ((combAN_res K₂ X).map (combAN_degMk j)) := by
      have := (hcomm X (List.mem_cons_self ..)).symm
      unfold Commute SemiconjBy at this ⊢
      rw [← Matrix.map_mul, ← Matrix.map_mul, this]
    have hc2P : Commute (combA_expTrunc (combAN_res K₂ X) N)
        (combAN_res K₁ (combAN_prodExp N L)) := by
      rw [combAN_res_prodExp]
      refine combAN_commute_expTrunc ?_ N
      refine (combAN_commute_prodExp N fun Y hY ↦ ?_).symm
      obtain ⟨Y', hY', rfl⟩ := List.mem_map.mp hY
      exact (hcomm Y' (List.mem_cons_of_mem X hY')).symm
    have hO1 := combAN_ord_res hX.2.2 K₁
    have hO2 := combAN_ord_res hX.2.2 K₂
    have hE : (combA_expTrunc (combAN_res (K₁ ∪ K₂) X) N).map (combAN_degMk j) =
        (combA_expTrunc (combAN_res K₁ X) N * combA_expTrunc (combAN_res K₂ X) N).map
          (combAN_degMk j) := by
      rw [combAN_res_union hX.2.1 hX.2.2 hK, combAN_map_expTrunc hjN (combAN_ord_add hO1 hO2),
        Matrix.map_add _ (map_add _),
        IsNilpotent.exp_add_of_commute hc12 (combAN_isNilpotent_map hO1)
          (combAN_isNilpotent_map hO2), Matrix.map_mul, combAN_map_expTrunc hjN hO1,
        combAN_map_expTrunc hjN hO2]
    have hr : ∀ K, combAN_res K (combAN_prodExp N (X :: L)) =
        combA_expTrunc (combAN_res K X) N * combAN_res K (combAN_prodExp N L) := fun K ↦ by
      rw [combAN_prodExp_cons, combAN_res_mul, combAN_res_expTrunc]
    have hm : combA_expTrunc (combAN_res K₁ X) N * combA_expTrunc (combAN_res K₂ X) N *
        (combAN_res K₁ (combAN_prodExp N L) * combAN_res K₂ (combAN_prodExp N L)) =
        combA_expTrunc (combAN_res K₁ X) N * combAN_res K₁ (combAN_prodExp N L) *
          (combA_expTrunc (combAN_res K₂ X) N * combAN_res K₂ (combAN_prodExp N L)) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc
        (combA_expTrunc (combAN_res K₂ X) N), hc2P.eq, Matrix.mul_assoc]
    rw [hr, hr, hr, Matrix.map_mul, hE, ih', ← Matrix.map_mul, hm]

/-- **Connectedness of the new terms.** If two products of exponentials of generators agree
modulo degree `> d` (`d < N`), their coefficients of degree `d + 1` with disconnected support
agree. -/
theorem combAN_coeff_eq_of_not_connected {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) {N d : ℕ}
    (hd : d + 1 ≤ N) {L₁ L₂ : List (combA_Mat Ω)} (h₁ : ∀ X ∈ L₁, combAN_Gen 𝔅 X)
    (h₂ : ∀ X ∈ L₂, combAN_Gen 𝔅 X)
    (heq : combA_EqModDeg d (combAN_prodExp N L₁) (combAN_prodExp N L₂)) {ν : Bond →₀ ℕ}
    (hν : ν.degree = d + 1) (hc : ¬ bondConnects ν.support (sitesOf ν.support))
    (S' S : combA_State Ω) :
    MvPowerSeries.coeff ν (combAN_prodExp N L₁ S' S) =
      MvPowerSeries.coeff ν (combAN_prodExp N L₂ S' S) := by
  obtain ⟨K₁, K₂, hunion, hK, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ := combAN_split hc
  -- reduction to the product of the two restrictions
  have key : ∀ L : List (combA_Mat Ω), (∀ X ∈ L, combAN_Gen 𝔅 X) →
      MvPowerSeries.coeff ν (combAN_prodExp N L S' S) = MvPowerSeries.coeff ν
        ((combAN_res K₁ (combAN_prodExp N L) * combAN_res K₂ (combAN_prodExp N L)) S' S) := by
    intro L hL
    have h1 : MvPowerSeries.coeff ν (combAN_prodExp N L S' S) =
        MvPowerSeries.coeff ν (combAN_res (K₁ ∪ K₂) (combAN_prodExp N L) S' S) := by
      rw [combAN_coeff_res, hunion, ite_eq_left subset_rfl]
    rw [h1]
    have h2 := combAN_prodExp_cluster h𝔅 hK (le_refl N) L hL
    exact combAN_degMk_eq_iff.mp (congrFun (congrFun h2 S') S) ν (by omega)
  rw [key L₁ h₁, key L₂ h₂]
  set P₁ := combAN_prodExp N L₁
  set P₂ := combAN_prodExp N L₂
  have hΔ : ∀ K, combAN_Ord (d + 1) (combAN_res K P₁ - combAN_res K P₂) := fun K ↦
    combAN_eqModDeg_iff_ord.mp (combAN_eqModDeg_res heq K)
  have hb₂K₁ : b₂ ∉ K₁ := fun h ↦ combAN_not_mem_of_disjoint hK h hb₂
  have hb₁K₂ : b₁ ∉ K₂ := combAN_not_mem_of_disjoint hK hb₁
  have hνK₁ : ¬ ν.support ⊆ K₁ := fun h ↦ hb₂K₁ (h (hunion ▸ Finset.mem_union_right _ hb₂))
  have hνK₂ : ¬ ν.support ⊆ K₂ := fun h ↦ hb₁K₂ (h (hunion ▸ Finset.mem_union_left _ hb₁))
  have hO : ∀ K, combAN_Ord 1 (combAN_res K P₂ - 1) := fun K ↦ by
    have := combAN_ord_res (combAN_ord_prodExp_sub_one N fun X hX ↦ (h₂ X hX).2.2) K
    rwa [combAN_res_sub, combAN_res_one] at this
  set Δ₁ := combAN_res K₁ P₁ - combAN_res K₁ P₂ with hΔ₁
  set Δ₂ := combAN_res K₂ P₁ - combAN_res K₂ P₂ with hΔ₂
  have e : combAN_res K₁ P₁ * combAN_res K₂ P₁ = combAN_res K₁ P₂ * combAN_res K₂ P₂ +
      (Δ₁ + Δ₂ + Δ₁ * (combAN_res K₂ P₂ - 1) + (combAN_res K₁ P₂ - 1) * Δ₂ + Δ₁ * Δ₂) := by
    rw [hΔ₁, hΔ₂]
    noncomm_ring
  have z1 : MvPowerSeries.coeff ν (Δ₁ S' S) = 0 := by
    rw [hΔ₁, ← combAN_res_sub, combAN_coeff_res, ite_eq_right hνK₁]
  have z2 : MvPowerSeries.coeff ν (Δ₂ S' S) = 0 := by
    rw [hΔ₂, ← combAN_res_sub, combAN_coeff_res, ite_eq_right hνK₂]
  have z3 : MvPowerSeries.coeff ν ((Δ₁ * (combAN_res K₂ P₂ - 1)) S' S) = 0 :=
    combAN_ord_mul (hΔ K₁) (hO K₂) S' S ν (by omega)
  have z4 : MvPowerSeries.coeff ν (((combAN_res K₁ P₂ - 1) * Δ₂) S' S) = 0 :=
    combAN_ord_mul (hO K₁) (hΔ K₂) S' S ν (by omega)
  have z5 : MvPowerSeries.coeff ν ((Δ₁ * Δ₂) S' S) = 0 :=
    combAN_ord_mul (hΔ K₁) (hΔ K₂) S' S ν (by omega)
  rw [e, Matrix.add_apply, map_add]
  simp only [Matrix.add_apply, map_add, z1, z2, z3, z4, z5, add_zero]

end Ising3D
