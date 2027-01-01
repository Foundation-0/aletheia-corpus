import Ising.Shared.LowTemperature.Expansion.GeomCore

/-!
# Slicing `ℤ³` at fixed `x` and the all-set geometry (helpers for `LowTGeom`)

For `S ⊆ ℤ³` and `j ∈ ℤ`, the slice `T_j = {(y, z) : (j, y, z) ∈ S} ⊆ ℤ²`. Exits in the
transverse directions are computed slice by slice, so `B(S) = Σ_j b(T_j)` over the occupied
`x`-values, while `|S| = Σ_j |T_j|`. With planar isoperimetry and superadditivity of `d` this gives
`A(S) ≤ |S| ≤ d(B(S))`; two occupied slices make the last step strict, which pins down the equality
case. No connectedness is assumed.
-/

namespace Ising3D

/-- The slice `T_j = {(y, z) : (j, y, z) ∈ S}` of `S ⊆ ℤ³` in the plane `x = j`. -/
def lowTG_slice (S : Finset Site) (j : ℤ) : Finset (ℤ × ℤ) :=
  (S.filter fun v ↦ v 0 = j).image fun v ↦ (v 1, v 2)

/-- A site is determined by its three coordinates: `v = (v₀, v₁, v₂)`. -/
theorem lowTG_site_eta (v : Site) : v = ![v 0, v 1, v 2] := by
  funext i
  fin_cases i <;> rfl

/-- `(y, z) ∈ T_j ↔ (j, y, z) ∈ S`. -/
theorem lowTG_mem_slice (S : Finset Site) (j : ℤ) (p : ℤ × ℤ) :
    p ∈ lowTG_slice S j ↔ ![j, p.1, p.2] ∈ S := by
  simp only [lowTG_slice, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨v, ⟨hv, rfl⟩, rfl⟩
    rw [lowTG_site_eta v] at hv
    exact hv
  · intro h
    exact ⟨_, ⟨h, rfl⟩, rfl⟩

/-- `|T_j| = |{v ∈ S : v₀ = j}|`. -/
theorem lowTG_card_slice (S : Finset Site) (j : ℤ) :
    (lowTG_slice S j).card = (S.filter fun v ↦ v 0 = j).card := by
  apply Finset.card_image_of_injOn
  intro v hv w hw h
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv hw
  simp only [Prod.mk.injEq] at h
  rw [lowTG_site_eta v, lowTG_site_eta w, hv.2, hw.2, h.1, h.2]

/-- `|S| = Σ_{j ∈ X} |T_j|` for any `X` containing all occupied `x`-values. -/
theorem lowTG_card_eq_sum_slice (S : Finset Site) (X : Finset ℤ) (hX : ∀ v ∈ S, v 0 ∈ X) :
    S.card = ∑ j ∈ X, (lowTG_slice S j).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v : Site ↦ v 0) (t := X) fun v hv ↦ hX v hv]
  exact Finset.sum_congr rfl fun j _ ↦ (lowTG_card_slice S j).symm

/-- `(j, y, z) + e_y = (j, y + 1, z)`. -/
theorem lowTG_vec_add_e1 (j y z : ℤ) : ![j, y, z] + unitVec 1 = ![j, y + 1, z] := by
  funext i
  fin_cases i <;> simp [unitVec]

/-- `(j, y, z) + e_z = (j, y, z + 1)`. -/
theorem lowTG_vec_add_e2 (j y z : ℤ) : ![j, y, z] + unitVec 2 = ![j, y, z + 1] := by
  funext i
  fin_cases i <;> simp [unitVec]

/-- The `y`-exits of `T_j` are the slice of the `y`-exits of `S`. -/
theorem lowTG_slice_exits_h (S : Finset Site) (j : ℤ) :
    lowTG_exits ((1 : ℤ), (0 : ℤ)) (lowTG_slice S j) =
      lowTG_slice (lowTG_exits (unitVec 1) S) j := by
  ext p
  simp only [lowTG_exits, Finset.mem_filter, lowTG_mem_slice, lowTG_vec_add_e1, Prod.fst_add,
    Prod.snd_add, add_zero]

/-- The `z`-exits of `T_j` are the slice of the `z`-exits of `S`. -/
theorem lowTG_slice_exits_v (S : Finset Site) (j : ℤ) :
    lowTG_exits ((0 : ℤ), (1 : ℤ)) (lowTG_slice S j) =
      lowTG_slice (lowTG_exits (unitVec 2) S) j := by
  ext p
  simp only [lowTG_exits, Finset.mem_filter, lowTG_mem_slice, lowTG_vec_add_e2, Prod.fst_add,
    Prod.snd_add, add_zero]

/-- Transverse costs add over slices: `B(S) = Σ_j b(T_j)` over the occupied `x`-values `j`. -/
theorem lowTG_B_eq_sum (S : Finset Site) :
    lowT_B S = ∑ j ∈ S.image (· 0), lowT_pB (lowTG_slice S j) := by
  have hX : ∀ (i : Fin 3), ∀ v ∈ lowTG_exits (unitVec i) S, v 0 ∈ S.image (· 0) :=
    fun i v hv ↦ Finset.mem_image_of_mem _ (Finset.mem_filter.1 hv).1
  rw [lowTG_B_eq, lowTG_card_eq_sum_slice _ _ (hX 1), lowTG_card_eq_sum_slice _ _ (hX 2),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lowTG_pB_eq, lowTG_slice_exits_h, lowTG_slice_exits_v]

/-- The slice at an occupied `x`-value is nonempty. -/
theorem lowTG_slice_nonempty {S : Finset Site} {j : ℤ} (hj : j ∈ S.image (· 0)) :
    (lowTG_slice S j).Nonempty := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hj
  exact ⟨(v 1, v 2), Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hv, rfl⟩, rfl⟩⟩

/-- `A(∅) = B(∅) = 0`, and `A(S) ≥ 1`, `B(S) ≥ 2` for nonempty `S`. -/
theorem lowTG_A_B_bounds (S : Finset Site) :
    (S = ∅ → lowT_A S = 0 ∧ lowT_B S = 0) ∧ (S.Nonempty → 1 ≤ lowT_A S ∧ 2 ≤ lowT_B S) := by
  refine ⟨?_, fun hS ↦ ?_⟩
  · rintro rfl
    simp [lowTG_A_eq, lowTG_B_eq, lowTG_exits]
  · rw [lowTG_A_eq, lowTG_B_eq]
    have h0 := (lowTG_exits_nonempty 0 hS).card_pos
    have h1 := (lowTG_exits_nonempty 1 hS).card_pos
    have h2 := (lowTG_exits_nonempty 2 hS).card_pos
    omega

/-- The slice chain: `|S| = Σ_j |T_j| ≤ Σ_j d(b(T_j))`, each `b(T_j) ≥ 2`. -/
theorem lowTG_card_le_sum_d (S : Finset Site) :
    S.card ≤ ∑ j ∈ S.image (· 0), lowT_d (lowT_pB (lowTG_slice S j)) := by
  rw [lowTG_card_eq_sum_slice S (S.image (· 0)) fun v hv ↦ Finset.mem_image_of_mem _ hv]
  exact Finset.sum_le_sum fun j hj ↦ (lowTG_planar_iso _ (lowTG_slice_nonempty hj)).2

/-- **All-set bounds.** For every finite `S ⊆ ℤ³` (empty or not): `A(S) ≤ |S| ≤ d(B(S))`. -/
theorem lowTG_allSet_bounds (S : Finset Site) :
    lowT_A S ≤ S.card ∧ S.card ≤ lowT_d (lowT_B S) := by
  refine ⟨?_, ?_⟩
  · rw [lowTG_A_eq]
    exact Finset.card_filter_le _ _
  · rw [lowTG_B_eq_sum]
    exact (lowTG_card_le_sum_d S).trans (lowTG_sum_d_le _ _)

/-- Two occupied slices make the bound strict: `|S| + 2 ≤ d(B(S))`. -/
theorem lowTG_card_add_two_le {S : Finset Site} {j₁ j₂ : ℤ} (h₁ : j₁ ∈ S.image (· 0))
    (h₂ : j₂ ∈ S.image (· 0)) (hne : j₁ ≠ j₂) : S.card + 2 ≤ lowT_d (lowT_B S) := by
  rw [lowTG_B_eq_sum]
  have := lowTG_sum_d_strict (S.image (· 0)) (fun j ↦ lowT_pB (lowTG_slice S j))
    (fun j hj ↦ (lowTG_planar_iso _ (lowTG_slice_nonempty hj)).1) h₁ h₂ hne
  have := lowTG_card_le_sum_d S
  omega

/-- The plane rectangle `{x₀} × [y₀, y₀ + a) × [z₀, z₀ + b)` lies in the plane `x = x₀`. -/
theorem lowTG_prect_fst {x₀ y₀ z₀ : ℤ} {a b : ℕ} {v : Site}
    (hv : v ∈ lowT_prect x₀ y₀ z₀ a b) : v 0 = x₀ := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hv
  rfl

/-- The slice of the plane rectangle at `x₀` is the planar rectangle. -/
theorem lowTG_slice_prect (x₀ y₀ z₀ : ℤ) (a b : ℕ) :
    lowTG_slice (lowT_prect x₀ y₀ z₀ a b) x₀ = lowT_rect y₀ z₀ a b := by
  ext p
  rw [lowTG_mem_slice]
  constructor
  · intro h
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 h
    have h1 : q.1 = p.1 := congrFun hqp 1
    have h2 : q.2 = p.2 := congrFun hqp 2
    rwa [show p = q from Prod.ext h1.symm h2.symm]
  · intro h
    exact Finset.mem_image.2 ⟨p, h, rfl⟩

/-- A set in one plane `x = x₀` has `A(S) = |S|`: every site is an `x`-exit. -/
theorem lowTG_A_eq_card_of_plane {S : Finset Site} {x₀ : ℤ} (h : ∀ v ∈ S, v 0 = x₀) :
    lowT_A S = S.card := by
  rw [lowTG_A_eq]
  congr 1
  refine Finset.filter_true_of_mem fun v hv hv' ↦ ?_
  have h1 := h _ hv'
  have h2 := h _ hv
  simp [unitVec] at h1
  omega

/-- For a set in one plane `x = x₀`, `B(S) = b(T_{x₀})` and `|S| = |T_{x₀}|`. -/
theorem lowTG_plane_slice {S : Finset Site} (hS : S.Nonempty) {x₀ : ℤ}
    (h : ∀ v ∈ S, v 0 = x₀) :
    lowT_B S = lowT_pB (lowTG_slice S x₀) ∧ S.card = (lowTG_slice S x₀).card := by
  have hX : S.image (· 0) = {x₀} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun j hj ↦ ?_⟩
    · obtain ⟨v, hv⟩ := hS
      exact Finset.mem_image.2 ⟨v, hv, h v hv⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hj
      exact h v hv
  refine ⟨?_, ?_⟩
  · rw [lowTG_B_eq_sum, hX, Finset.sum_singleton]
  · rw [lowTG_card_eq_sum_slice S {x₀} fun v hv ↦ Finset.mem_singleton.2 (h v hv),
      Finset.sum_singleton]

/-- **All-set equality.** For nonempty `S`, `A(S) = d(B(S))` iff `S` is a filled balanced
rectangle in one plane `x = x₀`. -/
theorem lowTG_allSet_eq_iff (S : Finset Site) (hS : S.Nonempty) :
    lowT_A S = lowT_d (lowT_B S) ↔
      ∃ (x₀ y₀ z₀ : ℤ) (a b : ℕ), lowT_Balanced (lowT_B S) a b ∧
        S = lowT_prect x₀ y₀ z₀ a b := by
  constructor
  · intro heq
    obtain ⟨hA, hB⟩ := lowTG_allSet_bounds S
    obtain ⟨v₀, hv₀⟩ := hS
    -- a single occupied slice
    have hplane : ∀ v ∈ S, v 0 = v₀ 0 := by
      intro v hv
      by_contra hne
      have := lowTG_card_add_two_le (Finset.mem_image_of_mem (· 0) hv)
        (Finset.mem_image_of_mem (· 0) hv₀) hne
      omega
    obtain ⟨hBT, hcT⟩ := lowTG_plane_slice ⟨v₀, hv₀⟩ hplane
    have hTne : (lowTG_slice S (v₀ 0)).Nonempty :=
      lowTG_slice_nonempty (Finset.mem_image_of_mem (· 0) hv₀)
    have hTeq : (lowTG_slice S (v₀ 0)).card = lowT_d (lowT_pB (lowTG_slice S (v₀ 0))) := by
      rw [← hBT, ← hcT]
      omega
    obtain ⟨y₀, z₀, a, b, hbal, hrect⟩ := (lowTG_planar_eq_iff _ hTne).1 hTeq
    refine ⟨v₀ 0, y₀, z₀, a, b, hBT ▸ hbal, ?_⟩
    ext v
    constructor
    · intro hv
      have hp : (v 1, v 2) ∈ lowTG_slice S (v₀ 0) := by
        rw [lowTG_mem_slice, ← hplane v hv]
        rw [lowTG_site_eta v] at hv
        exact hv
      rw [hrect] at hp
      refine Finset.mem_image.2 ⟨(v 1, v 2), hp, ?_⟩
      have hv' := lowTG_site_eta v
      rw [hplane v hv] at hv'
      exact hv'.symm
    · intro hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      rw [← hrect, lowTG_mem_slice] at hp
      exact hp
  · rintro ⟨x₀, y₀, z₀, a, b, hbal, rfl⟩
    have hplane : ∀ v ∈ lowT_prect x₀ y₀ z₀ a b, v 0 = x₀ := fun v hv ↦ lowTG_prect_fst hv
    obtain ⟨hBT, hcT⟩ := lowTG_plane_slice hS hplane
    rw [lowTG_slice_prect] at hBT hcT
    have hTne : (lowT_rect y₀ z₀ a b).Nonempty := by
      rw [← lowTG_slice_prect x₀]
      obtain ⟨v, hv⟩ := hS
      exact lowTG_slice_nonempty (Finset.mem_image.2 ⟨v, hv, hplane v hv⟩)
    rw [hBT] at hbal ⊢
    rw [lowTG_A_eq_card_of_plane hplane, hcT]
    exact (lowTG_planar_eq_iff _ hTne).2 ⟨y₀, z₀, a, b, hbal, rfl⟩

end Ising3D
