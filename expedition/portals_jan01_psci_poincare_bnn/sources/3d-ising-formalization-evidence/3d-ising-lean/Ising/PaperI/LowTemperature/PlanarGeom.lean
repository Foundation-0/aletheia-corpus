import Ising.Shared.LowTemperature.Expansion.GeomCore
import Ising.Shared.LowTemperature.Expansion.GasBasic

/-!
# Planar geometry for the two-dimensional analogue of the low-temperature expansion

A finite `S ⊆ ℤ²` has the weight `Q^{|∂_x S|/2} V^{|∂_y S|/2}`, where `∂_x S`, `∂_y S` are the
horizontal and vertical bonds with exactly one end in `S` (`lowT_pbdry`). The cut in a direction
`e` has `2 |X_e(S)|` elements, `X_e(S)` the exit set (`lowTG_card_cut`), so the exponent pair is
`(|X_(1,0)(S)|, |X_(0,1)(S)|)`.

* Every occupied row and column contains an exit, so a nonempty `S` has both exponents `≥ 1`.
* If `S` is nonempty with `|X_(0,1)(S)| = 1`, then `S` is a vertical interval `{c} × [m, m + ℓ)`
  (one occupied column, which has a single exit), and its exponent pair is `(ℓ, 1)`.
* Hence, for `1 ≤ a ≤ L`, the nonempty subsets of the square `[0, L)²` with exponent pair
  `(a, 1)` are the `L (L + 1 - a)` vertical intervals of length `a` in the square.
-/

namespace Ising3D

/-- The exponent `(|∂_x S|/2, |∂_y S|/2)` of the weight `Q^{|∂_x S|/2} V^{|∂_y S|/2}` of a finite
set `S ⊆ ℤ²`. -/
noncomputable def combR_lt2_expo (S : Finset (ℤ × ℤ)) : Fin 2 →₀ ℕ :=
  lowT_mono ((lowT_pbdry (1, 0) S).card / 2) ((lowT_pbdry (0, 1) S).card / 2)

/-- `|∂_e S| = 2 |X_e(S)|`. -/
theorem combR_lt2_pbdry_card (e : ℤ × ℤ) (S : Finset (ℤ × ℤ)) :
    (lowT_pbdry e S).card = 2 * (lowTG_exits e S).card :=
  lowTG_card_cut e S

/-- The `Q`-exponent of `S` is the number of its horizontal exits. -/
theorem combR_lt2_expo_zero (S : Finset (ℤ × ℤ)) :
    combR_lt2_expo S 0 = (lowTG_exits ((1 : ℤ), (0 : ℤ)) S).card := by
  rw [combR_lt2_expo, lowTM_mono_zero, combR_lt2_pbdry_card]
  omega

/-- The `V`-exponent of `S` is the number of its vertical exits. -/
theorem combR_lt2_expo_one (S : Finset (ℤ × ℤ)) :
    combR_lt2_expo S 1 = (lowTG_exits ((0 : ℤ), (1 : ℤ)) S).card := by
  rw [combR_lt2_expo, lowTM_mono_one, combR_lt2_pbdry_card]
  omega

/-- The empty set has weight `1`. -/
theorem combR_lt2_expo_empty : combR_lt2_expo ∅ = 0 := by
  simp [combR_lt2_expo, lowT_pbdry, lowT_mono]

/-- A nonempty set has `Q`-exponent at least `1`. -/
theorem combR_lt2_one_le_expo_zero {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) :
    1 ≤ combR_lt2_expo S 0 := by
  rw [combR_lt2_expo_zero]
  exact (Finset.card_pos.2 (hS.image Prod.snd)).trans_le (lowTG_card_snd_le S)

/-- A nonempty set has `V`-exponent at least `1`. -/
theorem combR_lt2_one_le_expo_one {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) :
    1 ≤ combR_lt2_expo S 1 := by
  rw [combR_lt2_expo_one]
  exact (Finset.card_pos.2 (hS.image Prod.fst)).trans_le (lowTG_card_fst_le S)

/-- A nonempty set with a single vertical exit is a vertical interval `{c} × [m, m + ℓ)`,
`ℓ ≥ 1`. -/
theorem combR_lt2_eq_interval {S : Finset (ℤ × ℤ)} (hS : S.Nonempty)
    (h : (lowTG_exits ((0 : ℤ), (1 : ℤ)) S).card = 1) :
    ∃ (c m : ℤ) (ℓ : ℕ), 1 ≤ ℓ ∧ S = {c} ×ˢ Finset.Ico m (m + ℓ) := by
  have hY : (S.image Prod.fst).card = 1 :=
    le_antisymm (h ▸ lowTG_card_fst_le S) (Finset.card_pos.2 (hS.image _))
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hY
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = S.image Prod.snd := ⟨_, rfl⟩
  have hSZ : S = {c} ×ˢ Z := by
    apply subset_antisymm
    · rw [← hc, hZ]
      exact lowTG_subset_proj S
    · intro p hp
      rw [Finset.mem_product, Finset.mem_singleton] at hp
      obtain ⟨q, hq, hq2⟩ := Finset.mem_image.1 (hZ ▸ hp.2)
      have hq1 : q.1 = c := by
        have : q.1 ∈ S.image Prod.fst := Finset.mem_image_of_mem _ hq
        rwa [hc, Finset.mem_singleton] at this
      have hqp : q = p := Prod.ext (hq1.trans hp.1.symm) hq2
      rwa [← hqp]
  have hZne : Z.Nonempty := hZ ▸ hS.image _
  have hex : (lowTG_exits (1 : ℤ) Z).card ≤ 1 := by
    rw [hSZ, lowTG_exits_prod_v, Finset.card_product, Finset.card_singleton, one_mul] at h
    omega
  refine ⟨c, Z.min' hZne, Z.card, Finset.card_pos.2 hZne, ?_⟩
  rw [hSZ]
  congr 1
  exact lowTG_interval_of_exits Z hZne hex

/-- A singleton has exactly one exit. -/
theorem combR_lt2_exits_singleton (c : ℤ) : lowTG_exits (1 : ℤ) ({c} : Finset ℤ) = {c} := by
  ext y
  simp only [lowTG_exits, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · exact fun h ↦ h.1
  · intro h
    exact ⟨h, by omega⟩

/-- The vertical interval `{c} × [m, m + ℓ)`, `ℓ ≥ 1`, has exponent pair `(ℓ, 1)`: weight
`Q^ℓ V`. -/
theorem combR_lt2_expo_interval (c m : ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    combR_lt2_expo ({c} ×ˢ Finset.Ico m (m + ℓ)) = lowT_mono ℓ 1 := by
  rw [← lowTM_mono_eq (combR_lt2_expo _), combR_lt2_expo_zero, combR_lt2_expo_one,
    lowTG_exits_prod_h, lowTG_exits_prod_v, Finset.card_product, Finset.card_product,
    lowTG_exits_Ico _ hℓ, combR_lt2_exits_singleton, Int.card_Ico, Finset.card_singleton]
  simp

/-- Membership in the square `[0, L)²`. -/
theorem combR_lt2_mem_square {L : ℕ} {p : ℤ × ℤ} :
    p ∈ (Finset.range L ×ˢ Finset.range L).image (fun q : ℕ × ℕ ↦ ((q.1 : ℤ), (q.2 : ℤ))) ↔
      0 ≤ p.1 ∧ p.1 < L ∧ 0 ≤ p.2 ∧ p.2 < L := by
  constructor
  · rintro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
    dsimp only
    exact ⟨by positivity, by exact_mod_cast hq.1, by positivity, by exact_mod_cast hq.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine Finset.mem_image.2 ⟨(p.1.toNat, p.2.toNat), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    · ext <;> simp <;> omega

/-- **Counting the vertical intervals.** For `1 ≤ a ≤ L`, the nonempty subsets of the square
`[0, L)²` with exponent pair `(a, 1)` are the vertical intervals of length `a` in the square;
there are `L (L + 1 - a)` of them. -/
theorem combR_lt2_card_filter (L a : ℕ) (ha : 1 ≤ a) (haL : a ≤ L) :
    (((Finset.range L ×ˢ Finset.range L).image
        (fun q : ℕ × ℕ ↦ ((q.1 : ℤ), (q.2 : ℤ)))).powerset.filter
      fun S ↦ S.Nonempty ∧ combR_lt2_expo S = lowT_mono a 1).card = L * (L + 1 - a) := by
  set box := (Finset.range L ×ˢ Finset.range L).image (fun q : ℕ × ℕ ↦ ((q.1 : ℤ), (q.2 : ℤ)))
    with hbox
  set I : ℕ × ℕ → Finset (ℤ × ℤ) := fun p ↦ {(p.1 : ℤ)} ×ˢ Finset.Ico (p.2 : ℤ) (p.2 + a)
    with hI
  have hinj : Function.Injective I := by
    intro p p' hpp
    have hmem : ((p.1 : ℤ), (p.2 : ℤ)) ∈ I p := by
      simp only [hI, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico]
      exact ⟨trivial, le_refl _, by omega⟩
    have hmem' : ((p'.1 : ℤ), (p'.2 : ℤ)) ∈ I p' := by
      simp only [hI, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico]
      exact ⟨trivial, le_refl _, by omega⟩
    rw [hpp] at hmem
    rw [← hpp] at hmem'
    simp only [hI, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at hmem hmem'
    exact Prod.ext (by omega) (by omega)
  have himage : box.powerset.filter (fun S ↦ S.Nonempty ∧ combR_lt2_expo S = lowT_mono a 1) =
      (Finset.range L ×ˢ Finset.range (L + 1 - a)).image I := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.mem_product,
      Finset.mem_range]
    constructor
    · rintro ⟨hSbox, hSne, hSe⟩
      have h1 : (lowTG_exits ((0 : ℤ), (1 : ℤ)) S).card = 1 := by
        rw [← combR_lt2_expo_one, hSe, lowTM_mono_one]
      obtain ⟨c, m, ℓ, hℓ, rfl⟩ := combR_lt2_eq_interval hSne h1
      rw [combR_lt2_expo_interval c m hℓ, lowTM_mono_inj] at hSe
      obtain ⟨rfl, -⟩ := hSe
      have hlo : (c, m) ∈ box := hSbox (by simp; omega)
      have hhi : (c, m + ℓ - 1) ∈ box := hSbox (by simp; omega)
      rw [hbox, combR_lt2_mem_square] at hlo hhi
      refine ⟨(c.toNat, m.toNat), ⟨by omega, by omega⟩, ?_⟩
      simp only [hI]
      congr 1
      · rw [Int.toNat_of_nonneg hlo.1]
      · rw [Int.toNat_of_nonneg hlo.2.2.1]
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      refine ⟨fun q hq ↦ ?_, ⟨((p.1 : ℤ), (p.2 : ℤ)), ?_⟩, combR_lt2_expo_interval _ _ ha⟩
      · simp only [hI, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at hq
        rw [hbox, combR_lt2_mem_square]
        omega
      · simp only [hI, Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico]
        exact ⟨trivial, le_refl _, by omega⟩
  rw [himage, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_range,
    Finset.card_range]

end Ising3D
