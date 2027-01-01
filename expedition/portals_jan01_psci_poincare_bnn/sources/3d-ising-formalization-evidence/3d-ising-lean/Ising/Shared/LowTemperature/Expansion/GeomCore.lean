import Ising.Shared.LowTemperature.Expansion.QuadCore

/-!
# Boundary counting and planar isoperimetry (helpers for `LowTGeom`)

For a finite set `T` in an additive group and a step `e`, the cut
`{v : exactly one of v, v + e lies in T}` is the symmetric difference of `T` and its translate
`T - e`, so its cardinality is `2 |X_e(T)|`, where `X_e(T) = {v ∈ T : v + e ∉ T}` is the exit
set. Hence `A(S) = |X_x(S)|`, `B(S) = |X_y(S)| + |X_z(S)|` and `b(T) = |X_(1,0)(T)| + |X_(0,1)(T)|`.

Planar isoperimetry: every occupied row and column of `T ⊆ ℤ²` contains an exit, so
`b(T) ≥ r + s` for the projection sizes `r, s`, while `|T| ≤ r s ≤ d(r + s)`. In the equality case
`T` is the product of its projections, each projection has a single exit (so is an interval), and
`|r - s| ≤ 1`.
-/

namespace Ising3D

section Exits

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The exit set `X_e(T) = {v ∈ T : v + e ∉ T}`. -/
def lowTG_exits (e : G) (T : Finset G) : Finset G := T.filter fun v ↦ v + e ∉ T

/-- The cut `{v : exactly one of v, v + e lies in T}` (supported in `T ∪ (T - e)`) has cardinality
`2 |X_e(T)|`. -/
theorem lowTG_card_cut (e : G) (T : Finset G) :
    ((T ∪ T.image (· - e)).filter fun v ↦ (v ∈ T) ≠ (v + e ∈ T)).card =
      2 * (lowTG_exits e T).card := by
  set U := T.image (· - e) with hU
  have hmem : ∀ v, v ∈ U ↔ v + e ∈ T := by
    intro v
    simp only [hU, Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
    · intro h
      exact ⟨v + e, h, by simp⟩
  have hcut : ((T ∪ U).filter fun v ↦ (v ∈ T) ≠ (v + e ∈ T)) = (T \ U) ∪ (U \ T) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, ← hmem]
    tauto
  have hex : lowTG_exits e T = T \ U := by
    ext v
    simp only [lowTG_exits, Finset.mem_filter, Finset.mem_sdiff, hmem]
  have hcard : U.card = T.card :=
    Finset.card_image_of_injective _ fun a b h ↦ by simpa using h
  rw [hcut, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, hex,
    Finset.card_sdiff_comm hcard.symm]
  ring

end Exits

/-- `|∂_i S| = 2 |X_{e_i}(S)|`. -/
theorem lowTG_bdry_card (i : Fin 3) (S : Finset Site) :
    (lowT_bdry i S).card = 2 * (lowTG_exits (unitVec i) S).card :=
  lowTG_card_cut _ _

/-- `A(S) = |X_x(S)|`. -/
theorem lowTG_A_eq (S : Finset Site) : lowT_A S = (lowTG_exits (unitVec 0) S).card := by
  unfold lowT_A
  rw [lowTG_bdry_card]
  omega

/-- `B(S) = |X_y(S)| + |X_z(S)|`. -/
theorem lowTG_B_eq (S : Finset Site) :
    lowT_B S = (lowTG_exits (unitVec 1) S).card + (lowTG_exits (unitVec 2) S).card := by
  unfold lowT_B
  rw [lowTG_bdry_card, lowTG_bdry_card]
  omega

/-- `b(T) = |X_(1,0)(T)| + |X_(0,1)(T)|`. -/
theorem lowTG_pB_eq (T : Finset (ℤ × ℤ)) :
    lowT_pB T = (lowTG_exits ((1 : ℤ), (0 : ℤ)) T).card +
      (lowTG_exits ((0 : ℤ), (1 : ℤ)) T).card := by
  unfold lowT_pB lowT_pbdry
  rw [lowTG_card_cut, lowTG_card_cut]
  omega

/-- A nonempty `S ⊆ ℤ³` has an exit in every direction: a site maximizing the `i`-th coordinate. -/
theorem lowTG_exits_nonempty (i : Fin 3) {S : Finset Site} (hS : S.Nonempty) :
    (lowTG_exits (unitVec i) S).Nonempty := by
  obtain ⟨v, hv, hmax⟩ := S.exists_max_image (fun w ↦ w i) hS
  refine ⟨v, Finset.mem_filter.2 ⟨hv, fun h ↦ ?_⟩⟩
  have := hmax _ h
  simp [unitVec] at this

/-! ## Planar isoperimetry -/

/-- Every occupied row `z = const` of `T` contains a horizontal exit (its rightmost site):
`|π₂(T)| ≤ |X_(1,0)(T)|`. -/
theorem lowTG_card_snd_le (T : Finset (ℤ × ℤ)) :
    (T.image Prod.snd).card ≤ (lowTG_exits ((1 : ℤ), (0 : ℤ)) T).card := by
  calc (T.image Prod.snd).card ≤ ((lowTG_exits ((1 : ℤ), (0 : ℤ)) T).image Prod.snd).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
        have hne : (T.filter fun q ↦ q.2 = p.2).Nonempty := ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩
        obtain ⟨q, hq, hmax⟩ := (T.filter fun q ↦ q.2 = p.2).exists_max_image Prod.fst hne
        rw [Finset.mem_filter] at hq
        refine Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq.1, fun h ↦ ?_⟩, hq.2⟩
        have := hmax _ (Finset.mem_filter.2 ⟨h, by simp [hq.2]⟩)
        simp at this
    _ ≤ _ := Finset.card_image_le

/-- Every occupied column `y = const` of `T` contains a vertical exit (its top site):
`|π₁(T)| ≤ |X_(0,1)(T)|`. -/
theorem lowTG_card_fst_le (T : Finset (ℤ × ℤ)) :
    (T.image Prod.fst).card ≤ (lowTG_exits ((0 : ℤ), (1 : ℤ)) T).card := by
  calc (T.image Prod.fst).card ≤ ((lowTG_exits ((0 : ℤ), (1 : ℤ)) T).image Prod.fst).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
        have hne : (T.filter fun q ↦ q.1 = p.1).Nonempty := ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩
        obtain ⟨q, hq, hmax⟩ := (T.filter fun q ↦ q.1 = p.1).exists_max_image Prod.snd hne
        rw [Finset.mem_filter] at hq
        refine Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq.1, fun h ↦ ?_⟩, hq.2⟩
        have := hmax _ (Finset.mem_filter.2 ⟨h, by simp [hq.2]⟩)
        simp at this
    _ ≤ _ := Finset.card_image_le

/-- `T` lies in the product of its two projections. -/
theorem lowTG_subset_proj (T : Finset (ℤ × ℤ)) : T ⊆ T.image Prod.fst ×ˢ T.image Prod.snd := by
  intro p hp
  exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩

/-- The projection estimates: `r + s ≤ b(T)`, `|T| ≤ r s`, and `r, s ≥ 1` for nonempty `T`. -/
theorem lowTG_planar_proj (T : Finset (ℤ × ℤ)) (hT : T.Nonempty) :
    (T.image Prod.fst).card + (T.image Prod.snd).card ≤ lowT_pB T ∧
      T.card ≤ (T.image Prod.fst).card * (T.image Prod.snd).card ∧
      1 ≤ (T.image Prod.fst).card ∧ 1 ≤ (T.image Prod.snd).card := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lowTG_pB_eq]
    have := lowTG_card_snd_le T
    have := lowTG_card_fst_le T
    omega
  · rw [← Finset.card_product]
    exact Finset.card_le_card (lowTG_subset_proj T)
  · exact Finset.card_pos.2 (hT.image _)
  · exact Finset.card_pos.2 (hT.image _)

/-- **Planar isoperimetry.** For nonempty `T ⊆ ℤ²`: `b(T) ≥ 2` and `|T| ≤ d(b(T))`. -/
theorem lowTG_planar_iso (T : Finset (ℤ × ℤ)) (hT : T.Nonempty) :
    2 ≤ lowT_pB T ∧ T.card ≤ lowT_d (lowT_pB T) := by
  obtain ⟨h1, h2, h3, h4⟩ := lowTG_planar_proj T hT
  refine ⟨by omega, ?_⟩
  exact h2.trans ((lowTG_mul_le_d _ _).trans (lowTG_d_mono h1))

/-- Horizontal exits of a product: `X_(1,0)(Y × Z) = X_1(Y) × Z`. -/
theorem lowTG_exits_prod_h (Y Z : Finset ℤ) :
    lowTG_exits ((1 : ℤ), (0 : ℤ)) (Y ×ˢ Z) = lowTG_exits (1 : ℤ) Y ×ˢ Z := by
  ext p
  simp only [lowTG_exits, Finset.mem_filter, Finset.mem_product, Prod.fst_add, Prod.snd_add,
    add_zero]
  tauto

/-- Vertical exits of a product: `X_(0,1)(Y × Z) = Y × X_1(Z)`. -/
theorem lowTG_exits_prod_v (Y Z : Finset ℤ) :
    lowTG_exits ((0 : ℤ), (1 : ℤ)) (Y ×ˢ Z) = Y ×ˢ lowTG_exits (1 : ℤ) Z := by
  ext p
  simp only [lowTG_exits, Finset.mem_filter, Finset.mem_product, Prod.fst_add, Prod.snd_add,
    add_zero]
  tauto

/-- A nonempty finite `Y ⊆ ℤ` with at most one exit `y ∈ Y, y + 1 ∉ Y` is an interval:
`Y = [min Y, min Y + |Y|)`. -/
theorem lowTG_interval_of_exits (Y : Finset ℤ) (hY : Y.Nonempty)
    (h : (lowTG_exits (1 : ℤ) Y).card ≤ 1) :
    Y = Finset.Ico (Y.min' hY) (Y.min' hY + Y.card) := by
  obtain ⟨m, hm⟩ : ∃ m, m = Y.min' hY := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = Y.max' hY := ⟨_, rfl⟩
  rw [← hm]
  have hmY : m ∈ Y := hm ▸ Y.min'_mem hY
  have hMY : M ∈ Y := hM ▸ Y.max'_mem hY
  have hle : ∀ y ∈ Y, m ≤ y ∧ y ≤ M := fun y hy ↦
    ⟨hm ▸ Y.min'_le y hy, hM ▸ Y.le_max' y hy⟩
  have hMex : M ∈ lowTG_exits (1 : ℤ) Y := by
    refine Finset.mem_filter.2 ⟨hMY, fun h' ↦ ?_⟩
    have := (hle _ h').2
    omega
  have honly : ∀ y ∈ Y, y + 1 ∉ Y → y = M := fun y hy hy' ↦
    Finset.card_le_one.1 h _ (Finset.mem_filter.2 ⟨hy, hy'⟩) _ hMex
  have hsub : ∀ k : ℕ, m + k ≤ M → m + k ∈ Y := by
    intro k
    induction k with
    | zero => intro _; simpa using hmY
    | succ k ih =>
      intro hk
      have hk' := ih (by omega)
      by_contra hn
      have := honly _ hk' (by rwa [Nat.cast_succ, ← add_assoc] at hn)
      omega
  have hIcc : ∀ y, y ∈ Y ↔ m ≤ y ∧ y ≤ M := by
    intro y
    refine ⟨hle y, fun hy ↦ ?_⟩
    have := hsub (y - m).toNat (by omega)
    rwa [show m + ((y - m).toNat : ℤ) = y by omega] at this
  have hcard : (Y.card : ℤ) = M + 1 - m := by
    have hY' : Y = Finset.Icc m M := by
      ext y
      rw [hIcc, Finset.mem_Icc]
    have hmM := (hle M hMY).1
    rw [hY', Int.card_Icc]
    omega
  ext y
  rw [hIcc, Finset.mem_Ico]
  omega

/-- An interval `[y₀, y₀ + a)` with `a ≥ 1` has exactly one exit. -/
theorem lowTG_exits_Ico (y₀ : ℤ) {a : ℕ} (ha : 1 ≤ a) :
    (lowTG_exits (1 : ℤ) (Finset.Ico y₀ (y₀ + a))).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨y₀ + a - 1, ?_⟩
  ext y
  simp only [lowTG_exits, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
  omega

/-- `|[y₀, y₀ + a) × [z₀, z₀ + b)| = a b`. -/
theorem lowTG_card_rect (y₀ z₀ : ℤ) (a b : ℕ) : (lowT_rect y₀ z₀ a b).card = a * b := by
  unfold lowT_rect
  rw [Finset.card_product, Int.card_Ico, Int.card_Ico]
  simp

/-- `b([y₀, y₀ + a) × [z₀, z₀ + b)) = a + b` for `a, b ≥ 1`. -/
theorem lowTG_pB_rect (y₀ z₀ : ℤ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    lowT_pB (lowT_rect y₀ z₀ a b) = a + b := by
  rw [lowTG_pB_eq]
  unfold lowT_rect
  rw [lowTG_exits_prod_h, lowTG_exits_prod_v, Finset.card_product, Finset.card_product,
    lowTG_exits_Ico _ ha, lowTG_exits_Ico _ hb, Int.card_Ico, Int.card_Ico]
  simp only [add_sub_cancel_left, Int.toNat_natCast]
  ring

/-- **Planar equality.** For nonempty `T`, `|T| = d(b(T))` iff `T` is a filled rectangle with
balanced side lengths `⌊b(T)/2⌋`, `⌈b(T)/2⌉`. -/
theorem lowTG_planar_eq_iff (T : Finset (ℤ × ℤ)) (hT : T.Nonempty) :
    T.card = lowT_d (lowT_pB T) ↔
      ∃ (y₀ z₀ : ℤ) (a b : ℕ), lowT_Balanced (lowT_pB T) a b ∧ T = lowT_rect y₀ z₀ a b := by
  constructor
  · intro heq
    obtain ⟨h1, h2, h3, h4⟩ := lowTG_planar_proj T hT
    have hsnd := lowTG_card_snd_le T
    have hfst := lowTG_card_fst_le T
    have hpB := lowTG_pB_eq T
    have hsub := lowTG_subset_proj T
    have hYne : (T.image Prod.fst).Nonempty := hT.image _
    have hZne : (T.image Prod.snd).Nonempty := hT.image _
    set Y := T.image Prod.fst with hYdef
    set Z := T.image Prod.snd with hZdef
    have hmul := lowTG_mul_le_d Y.card Z.card
    have hmono := lowTG_d_mono h1
    -- `b(T) = r + s`, since `d` is strictly increasing on `[1, ∞)`
    have hb : lowT_pB T = Y.card + Z.card := by
      by_contra hne
      have := lowTG_d_strictMono (show 1 ≤ Y.card + Z.card by omega)
        (lt_of_le_of_ne h1 (Ne.symm hne))
      omega
    have hrs : Y.card * Z.card = lowT_d (Y.card + Z.card) := by
      rw [← hb]
      omega
    -- `T` is the product of its projections
    have hprod : T = Y ×ˢ Z :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_product]; omega)
    -- each exit count is the projection size
    have hexh : (lowTG_exits ((1 : ℤ), (0 : ℤ)) T).card = Z.card := by omega
    have hexv : (lowTG_exits ((0 : ℤ), (1 : ℤ)) T).card = Y.card := by omega
    rw [hprod, lowTG_exits_prod_h, Finset.card_product] at hexh
    rw [hprod, lowTG_exits_prod_v, Finset.card_product] at hexv
    have hY1 : (lowTG_exits (1 : ℤ) Y).card ≤ 1 := by
      by_contra hc
      have : 2 * Z.card ≤ (lowTG_exits (1 : ℤ) Y).card * Z.card :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hZ1 : (lowTG_exits (1 : ℤ) Z).card ≤ 1 := by
      by_contra hc
      have : Y.card * 2 ≤ Y.card * (lowTG_exits (1 : ℤ) Z).card :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    refine ⟨Y.min' hYne, Z.min' hZne, Y.card, Z.card, ?_, ?_⟩
    · rw [hb, lowTG_balanced_iff]
      exact (lowTG_mul_eq_d_iff _ _).1 hrs
    · unfold lowT_rect
      rw [← lowTG_interval_of_exits Y hYne hY1, ← lowTG_interval_of_exits Z hZne hZ1]
      exact hprod
  · rintro ⟨y₀, z₀, a, b, hbal, rfl⟩
    obtain ⟨hYne, hZne⟩ := Finset.nonempty_product.1 hT
    have ha : 1 ≤ a := by
      have := Finset.nonempty_Ico.1 hYne
      omega
    have hb : 1 ≤ b := by
      have := Finset.nonempty_Ico.1 hZne
      omega
    rw [lowTG_pB_rect _ _ ha hb] at hbal ⊢
    rw [lowTG_card_rect]
    exact (lowTG_mul_eq_d_iff a b).2 ((lowTG_balanced_iff a b).1 hbal)

end Ising3D
