import Ising.Shared.Strips.Slices.SlicePole
import Ising.Shared.Anisotropic.NormalForms.Residue

/-!
# Widths of the contributing site sets and the bulk residue by translation classes
(audit entry BRp)

`manuscript/ising_obstructions_combined.tex`, l.804-818 (proof of Proposition
`aniso:first-pole`): "For any pair of spanning trees contributing to transverse grade `(j, k)`,
both trees cross every occupied transverse cut; because their combined edge counts are
`2j, 2k`, the widths of `X` are at most `j + 1, k + 1`, so the four-box difference counts its
translation class exactly once", which gives eq. `aniso:bulk-residue` as a sum over translation
classes `[X]` of `2r`-site sets `X ⊆ ℤ²`.

* `combQA_dirCount_ge`: a bond set connecting `S` has at least `y_d - x_d` bonds of direction
  `d` for all `x, y ∈ S` (it crosses every occupied cut).
* `combQA_width_bound` (BRp): if `F, F'` are spanning trees of `X` with `n₁(F) + n₁(F') = 2j`
  and `n₂(F) + n₂(F') = 2k`, then `X` occupies at most `j + 1` levels in direction `1` and at
  most `k + 1` in direction `2`.
* `combQA_cornerSets j k n`: the `n`-subsets of the box `[0, j] × [0, k]` of the transverse
  plane that touch the two near faces; `combQA_translate_unique`: every non-empty finite planar
  set has exactly one translate with minimal coordinates `0`, so the corner sets are
  representatives of the translation classes of the sets of widths at most `j + 1, k + 1`.
* `combQA_bulk_residue_classes` (eq. `aniso:bulk-residue`): for `j + k = 2r - 1`,
  `lim_{q → ζ} (1 - q^r) R_{j,k}(q) = Σ_{[X]} Σ_{F, F'} a_F(ζ) a_{F'}(ζ⁻¹)`, the sum over the
  translation classes and over the pairs of all-odd spanning trees of `X` with
  `n₁(F) + n₁(F') = 2j`, `n₂(F) + n₂(F') = 2k`.

The library states the residue as a sum over the `2r`-subsets of a large square that meet its
two far faces (`slice_htFreeEnergy_residue`, `anchoredSets`).

The last statement is proved by comparing two systems of representatives of the translation
classes: the anchored sets of the library (maximal coordinates `N`) and the corner sets (minimal
coordinates `0`), see `combQA_wid_sum_anchoredSets_eq`.
-/

set_option autoImplicit false

open Finset
open scoped PowerSeries LaurentSeries

namespace Ising3D

/-- A bond set connecting `S` crosses every occupied cut: it has at least `y_d - x_d` bonds of
direction `d`, for all `x, y ∈ S`. -/
theorem combQA_dirCount_ge {J : Finset Bond} {S : Finset Site} (hJ : bondConnects J S)
    (d : Fin 3) {x y : Site} (hx : x ∈ S) (hy : y ∈ S) : y d - x d ≤ (dirCount J d : ℤ) := by
  have hsub : Finset.Ico (x d) (y d) ⊆ (J.filter fun b ↦ b.2 = d).image fun b ↦ b.1 d := by
    intro c hc
    rw [Finset.mem_Ico] at hc
    obtain ⟨b, hb, hbd, hbc⟩ := exists_bond_level_of_reachable (hJ x hx y hy) d hc.1 hc.2
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hbd⟩, hbc⟩
  have h₁ := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Int.card_Ico] at h₁
  rw [dirCount]
  omega

/-- **BRp** (l.805-808). If `F` and `F'` are all-odd spanning trees of the same set `X` with
`n₁(F) + n₁(F') = 2j` and `n₂(F) + n₂(F') = 2k`, then the widths of `X` are at most `j + 1` and
`k + 1`: any two sites of `X` differ by at most `j` in direction `1` and by at most `k` in
direction `2`. -/
theorem combQA_width_bound {F F' : Finset Bond} {X : Finset Site} (hF : IsOddSpanTree F X)
    (hF' : IsOddSpanTree F' X) {j k : ℕ} (h1 : dirCount F 1 + dirCount F' 1 = 2 * j)
    (h2 : dirCount F 2 + dirCount F' 2 = 2 * k) {x y : Site} (hx : x ∈ X) (hy : y ∈ X) :
    y 1 - x 1 ≤ (j : ℤ) ∧ y 2 - x 2 ≤ (k : ℤ) := by
  have a1 := combQA_dirCount_ge hF.1 1 hx hy
  have a2 := combQA_dirCount_ge hF'.1 1 hx hy
  have b1 := combQA_dirCount_ge hF.1 2 hx hy
  have b2 := combQA_dirCount_ge hF'.1 2 hx hy
  constructor <;> omega

/-- The `n`-subsets of the box `[0, j] × [0, k]` of the transverse plane `x 0 = 0` that touch
the two near faces `x 1 = 0` and `x 2 = 0`: the representatives with minimal coordinates `0` of
the translation classes of the planar `n`-sets of widths at most `j + 1` and `k + 1`. -/
def combQA_cornerSets (j k n : ℕ) : Finset (Finset Site) :=
  ((crossSection (j + 1) (k + 1)).powersetCard n).filter
    fun S ↦ (∃ x ∈ S, x 1 = 0) ∧ (∃ x ∈ S, x 2 = 0)

/-- Membership in `combQA_cornerSets`. -/
theorem combQA_wid_mem_cornerSets {j k n : ℕ} {S : Finset Site} :
    S ∈ combQA_cornerSets j k n ↔ S ⊆ crossSection (j + 1) (k + 1) ∧ S.card = n ∧
      (∃ x ∈ S, x 1 = 0) ∧ (∃ x ∈ S, x 2 = 0) := by
  rw [combQA_cornerSets, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

/-- Every non-empty finite set of sites has exactly one translate by a vector of the transverse
plane (`a 0 = 0`) whose minimal coordinates in the directions `1` and `2` are `0`: each
translation class has exactly one such representative. -/
theorem combQA_translate_unique {S : Finset Site} (hS : S.Nonempty) :
    ∃! a : Site, a 0 = 0 ∧ (∀ x ∈ S, 0 ≤ x 1 + a 1 ∧ 0 ≤ x 2 + a 2) ∧
      (∃ x ∈ S, x 1 + a 1 = 0) ∧ ∃ x ∈ S, x 2 + a 2 = 0 := by
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image S (fun x : Site ↦ x 1) hS
  obtain ⟨q, hq, hqmin⟩ := Finset.exists_min_image S (fun x : Site ↦ x 2) hS
  refine ⟨![0, -p 1, -q 2], ⟨by simp, fun x hx ↦ ?_, ⟨p, hp, by simp⟩, ⟨q, hq, by simp⟩⟩, ?_⟩
  · have h1 := hpmin x hx
    have h2 := hqmin x hx
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
      Matrix.tail_cons, Matrix.head_cons]
    omega
  · rintro b ⟨hb0, hb, ⟨u, hu, hu1⟩, ⟨v, hv, hv2⟩⟩
    have h1 := hpmin u hu
    have h2 := (hb p hp).1
    have h3 := hqmin v hv
    have h4 := (hb q hq).2
    funext i
    fin_cases i
    · simpa using hb0
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      omega
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      omega

/-- A planar set with a pair of spanning trees of transverse grade `(j, k)` has its
representative among the corner sets: the translate with minimal coordinates `0` lies in the
box `[0, j] × [0, k]`. -/
theorem combQA_translate_mem_cornerSets {F F' : Finset Bond} {X : Finset Site}
    (hF : IsOddSpanTree F X) (hF' : IsOddSpanTree F' X) {j k : ℕ}
    (h1 : dirCount F 1 + dirCount F' 1 = 2 * j) (h2 : dirCount F 2 + dirCount F' 2 = 2 * k)
    (hplane : ∀ x ∈ X, x 0 = 0) :
    ∃ a : Site, X.image (· + a) ∈ combQA_cornerSets j k X.card := by
  have hne : X.Nonempty := Finset.card_pos.mp (by have := hF.2.1; omega)
  obtain ⟨a, ⟨ha0, ha, ⟨u, hu, hu1⟩, ⟨v, hv, hv2⟩⟩, -⟩ := combQA_translate_unique hne
  refine ⟨a, combQA_wid_mem_cornerSets.mpr ⟨?_, Finset.card_image_of_injective _
    (add_left_injective _), ⟨_, Finset.mem_image_of_mem _ hu, hu1⟩,
    ⟨_, Finset.mem_image_of_mem _ hv, hv2⟩⟩⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  rw [crossSection, mem_box_three_iff]
  have h0 := hplane x hx
  have h3 := ha x hx
  have h4 := (combQA_width_bound hF hF' h1 h2 hu hx).1
  have h5 := (combQA_width_bound hF hF' h1 h2 hv hx).2
  simp only [Pi.add_apply]
  omega

/-! ### Extreme coordinates and the two normal forms of a translation class -/

/-- The minimal `d`-coordinate of a finite set of sites (`0` for the empty set). -/
def combQA_wid_lo (S : Finset Site) (d : Fin 3) : ℤ :=
  if h : S.Nonempty then S.inf' h fun x ↦ x d else 0

/-- The maximal `d`-coordinate of a finite set of sites (`0` for the empty set). -/
def combQA_wid_hi (S : Finset Site) (d : Fin 3) : ℤ :=
  if h : S.Nonempty then S.sup' h fun x ↦ x d else 0

/-- The minimal coordinate is a lower bound, and it is attained on a non-empty set. -/
theorem combQA_wid_lo_spec {S : Finset Site} (hS : S.Nonempty) (d : Fin 3) :
    (∀ x ∈ S, combQA_wid_lo S d ≤ x d) ∧ ∃ x ∈ S, x d = combQA_wid_lo S d := by
  simp only [combQA_wid_lo, hS, ↓reduceDIte]
  refine ⟨fun x hx ↦ Finset.inf'_le _ hx, ?_⟩
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_inf' hS fun x : Site ↦ x d
  exact ⟨x, hx, he.symm⟩

/-- The maximal coordinate is an upper bound, and it is attained on a non-empty set. -/
theorem combQA_wid_hi_spec {S : Finset Site} (hS : S.Nonempty) (d : Fin 3) :
    (∀ x ∈ S, x d ≤ combQA_wid_hi S d) ∧ ∃ x ∈ S, x d = combQA_wid_hi S d := by
  simp only [combQA_wid_hi, hS, ↓reduceDIte]
  refine ⟨fun x hx ↦ Finset.le_sup' (fun x : Site ↦ x d) hx, ?_⟩
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' hS fun x : Site ↦ x d
  exact ⟨x, hx, he.symm⟩

/-- A lower bound of the `d`-coordinates that is attained is the minimal coordinate. -/
theorem combQA_wid_lo_eq {S : Finset Site} {d : Fin 3} {m : ℤ} (h1 : ∀ x ∈ S, m ≤ x d)
    (h2 : ∃ x ∈ S, x d = m) : combQA_wid_lo S d = m := by
  obtain ⟨x, hx, rfl⟩ := h2
  obtain ⟨hle, y, hy, hye⟩ := combQA_wid_lo_spec ⟨x, hx⟩ d
  exact le_antisymm (hle x hx) (hye ▸ h1 y hy)

/-- An upper bound of the `d`-coordinates that is attained is the maximal coordinate. -/
theorem combQA_wid_hi_eq {S : Finset Site} {d : Fin 3} {m : ℤ} (h1 : ∀ x ∈ S, x d ≤ m)
    (h2 : ∃ x ∈ S, x d = m) : combQA_wid_hi S d = m := by
  obtain ⟨x, hx, rfl⟩ := h2
  obtain ⟨hle, y, hy, hye⟩ := combQA_wid_hi_spec ⟨x, hx⟩ d
  exact le_antisymm (hye ▸ h1 y hy) (hle x hx)

/-- The minimal coordinate of a translate. -/
theorem combQA_wid_lo_image_add {S : Finset Site} (hS : S.Nonempty) (a : Site) (d : Fin 3) :
    combQA_wid_lo (S.image (· + a)) d = combQA_wid_lo S d + a d := by
  obtain ⟨hle, y, hy, hye⟩ := combQA_wid_lo_spec hS d
  refine combQA_wid_lo_eq (fun z hz ↦ ?_) ⟨y + a, Finset.mem_image_of_mem _ hy, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have := hle x hx
    simp only [Pi.add_apply]
    omega
  · simp only [Pi.add_apply]
    omega

/-- The maximal coordinate of a translate. -/
theorem combQA_wid_hi_image_add {S : Finset Site} (hS : S.Nonempty) (a : Site) (d : Fin 3) :
    combQA_wid_hi (S.image (· + a)) d = combQA_wid_hi S d + a d := by
  obtain ⟨hle, y, hy, hye⟩ := combQA_wid_hi_spec hS d
  refine combQA_wid_hi_eq (fun z hz ↦ ?_) ⟨y + a, Finset.mem_image_of_mem _ hy, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have := hle x hx
    simp only [Pi.add_apply]
    omega
  · simp only [Pi.add_apply]
    omega

/-- Translating by `a` and then by `b` with `a + b = 0` gives the set back. -/
theorem combQA_wid_image_image_add (S : Finset Site) {a b : Site} (h : a + b = 0) :
    (S.image (· + a)).image (· + b) = S := by
  rw [Finset.image_image]
  have : ((· + b) ∘ (· + a) : Site → Site) = id := by
    funext x
    simp only [Function.comp_apply, id_eq, add_assoc, h, add_zero]
  rw [this, Finset.image_id]

/-- The corner representative of a set of sites: its translate in the transverse plane whose
minimal coordinates in the directions `1` and `2` are `0`. -/
def combQA_wid_corner (S : Finset Site) : Finset Site :=
  S.image (· + ![0, -combQA_wid_lo S 1, -combQA_wid_lo S 2])

/-- The anchored representative of a set of sites: its translate in the transverse plane whose
maximal coordinates in the directions `1` and `2` are `N`. -/
def combQA_wid_anchor (N : ℕ) (S : Finset Site) : Finset Site :=
  S.image (· + ![0, (N : ℤ) - combQA_wid_hi S 1, (N : ℤ) - combQA_wid_hi S 2])

/-- An anchored set of extents at most `j, k` has its corner representative among the corner
sets, and the anchored representative of the latter is the set itself. -/
theorem combQA_wid_corner_of_anchored {j k N n : ℕ} {S : Finset Site}
    (hS : S ∈ anchoredSets N n)
    (hext : ∀ x ∈ S, ∀ y ∈ S, y 1 - x 1 ≤ (j : ℤ) ∧ y 2 - x 2 ≤ (k : ℤ)) :
    combQA_wid_corner S ∈ combQA_cornerSets j k n ∧
      combQA_wid_anchor N (combQA_wid_corner S) = S := by
  rw [mem_anchoredSets] at hS
  obtain ⟨hsub, hcard, ⟨u, hu, hu1⟩, ⟨v, hv, hv2⟩⟩ := hS
  have hne : S.Nonempty := ⟨u, hu⟩
  have hbox : ∀ x ∈ S, x 0 = 0 ∧ x 1 ≤ (N : ℤ) ∧ x 2 ≤ (N : ℤ) := by
    intro x hx
    have := hsub hx
    rw [crossSection, mem_box_three_iff] at this
    omega
  have hhi1 : combQA_wid_hi S 1 = N := combQA_wid_hi_eq (fun x hx ↦ (hbox x hx).2.1) ⟨u, hu, hu1⟩
  have hhi2 : combQA_wid_hi S 2 = N := combQA_wid_hi_eq (fun x hx ↦ (hbox x hx).2.2) ⟨v, hv, hv2⟩
  obtain ⟨hlo1, p, hp, hp1⟩ := combQA_wid_lo_spec hne 1
  obtain ⟨hlo2, q, hq, hq2⟩ := combQA_wid_lo_spec hne 2
  refine ⟨combQA_wid_mem_cornerSets.mpr ⟨?_, ?_, ⟨_, Finset.mem_image_of_mem _ hp, ?_⟩,
    ⟨_, Finset.mem_image_of_mem _ hq, ?_⟩⟩, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rw [crossSection, mem_box_three_iff]
    have h0 := hbox x hx
    have h1 := hlo1 x hx
    have h2 := hlo2 x hx
    have h3 := (hext p hp x hx).1
    have h4 := (hext q hq x hx).2
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    omega
  · rw [combQA_wid_corner, Finset.card_image_of_injective _ (add_left_injective _), hcard]
  · simp [hp1]
  · simp [hq2]
  · rw [combQA_wid_anchor, combQA_wid_corner, combQA_wid_hi_image_add hne,
      combQA_wid_hi_image_add hne, hhi1, hhi2]
    refine combQA_wid_image_image_add S ?_
    funext i
    fin_cases i <;> simp

/-- A corner set has its anchored representative among the anchored sets (for `N ≥ j, k`), and
the corner representative of the latter is the set itself. -/
theorem combQA_wid_anchor_of_corner {j k N n : ℕ} (hj : j ≤ N) (hk : k ≤ N) {T : Finset Site}
    (hT : T ∈ combQA_cornerSets j k n) :
    combQA_wid_anchor N T ∈ anchoredSets N n ∧
      combQA_wid_corner (combQA_wid_anchor N T) = T := by
  rw [combQA_wid_mem_cornerSets] at hT
  obtain ⟨hsub, hcard, ⟨u, hu, hu1⟩, ⟨v, hv, hv2⟩⟩ := hT
  have hne : T.Nonempty := ⟨u, hu⟩
  have hbox : ∀ x ∈ T, x 0 = 0 ∧ (0 ≤ x 1 ∧ x 1 ≤ (j : ℤ)) ∧ 0 ≤ x 2 ∧ x 2 ≤ (k : ℤ) := by
    intro x hx
    have := hsub hx
    rw [crossSection, mem_box_three_iff] at this
    omega
  have hlo1 : combQA_wid_lo T 1 = 0 :=
    combQA_wid_lo_eq (fun x hx ↦ (hbox x hx).2.1.1) ⟨u, hu, hu1⟩
  have hlo2 : combQA_wid_lo T 2 = 0 :=
    combQA_wid_lo_eq (fun x hx ↦ (hbox x hx).2.2.1) ⟨v, hv, hv2⟩
  obtain ⟨hhi1, p, hp, hp1⟩ := combQA_wid_hi_spec hne 1
  obtain ⟨hhi2, q, hq, hq2⟩ := combQA_wid_hi_spec hne 2
  refine ⟨mem_anchoredSets.mpr ⟨?_, ?_, ⟨_, Finset.mem_image_of_mem _ hp, ?_⟩,
    ⟨_, Finset.mem_image_of_mem _ hq, ?_⟩⟩, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rw [crossSection, mem_box_three_iff]
    have h0 := hbox x hx
    have h1 := hhi1 x hx
    have h2 := hhi2 x hx
    have h3 := hbox p hp
    have h4 := hbox q hq
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    omega
  · rw [combQA_wid_anchor, Finset.card_image_of_injective _ (add_left_injective _), hcard]
  · simp [hp1]
  · simp [hq2]
  · rw [combQA_wid_corner, combQA_wid_anchor, combQA_wid_lo_image_add hne,
      combQA_wid_lo_image_add hne, hlo1, hlo2]
    refine combQA_wid_image_image_add T ?_
    funext i
    fin_cases i <;> simp

/-- **One representative per translation class.** For a translation-invariant function `φ` of
finite sets of sites that vanishes on the anchored sets of extent larger than `j` or `k`, the
sum of `φ` over the anchored `n`-sets of the `(N + 1) × (N + 1)` cross-section (`N ≥ j, k`) is
its sum over the corner sets of the box `[0, j] × [0, k]`. -/
theorem combQA_wid_sum_anchoredSets_eq {M : Type*} [AddCommMonoid M] (φ : Finset Site → M)
    (hφ : ∀ (S : Finset Site) (a : Site), φ (S.image (· + a)) = φ S) {j k N n : ℕ}
    (hj : j ≤ N) (hk : k ≤ N)
    (hext : ∀ S ∈ anchoredSets N n, φ S ≠ 0 →
      ∀ x ∈ S, ∀ y ∈ S, y 1 - x 1 ≤ (j : ℤ) ∧ y 2 - x 2 ≤ (k : ℤ)) :
    ∑ S ∈ anchoredSets N n, φ S = ∑ S ∈ combQA_cornerSets j k n, φ S := by
  refine Finset.sum_bij_ne_zero (fun S _ _ ↦ combQA_wid_corner S)
    (fun S h₁ h₂ ↦ (combQA_wid_corner_of_anchored h₁ (hext S h₁ h₂)).1) ?_ ?_ ?_
  · intro S₁ h₁ h₁' S₂ h₂ h₂' he
    have e₁ := (combQA_wid_corner_of_anchored h₁ (hext S₁ h₁ h₁')).2
    have e₂ := (combQA_wid_corner_of_anchored h₂ (hext S₂ h₂ h₂')).2
    rw [← e₁, ← e₂, he]
  · intro T hT hT'
    obtain ⟨hmem, hinv⟩ := combQA_wid_anchor_of_corner hj hk hT
    exact ⟨combQA_wid_anchor N T, hmem, by rwa [combQA_wid_anchor, hφ], hinv⟩
  · intro S _ _
    exact (hφ S _).symm

/-! ### Pairs of spanning trees of a planar set -/

open Classical in
/-- The all-odd spanning trees of a translate are the translates of the all-odd spanning
trees. -/
theorem combQA_wid_trees_image_add (S : Finset Site) (a : Site) :
    (bonds (S.image (· + a))).powerset.filter (fun F ↦ IsOddSpanTree F (S.image (· + a))) =
      ((bonds S).powerset.filter (fun F ↦ IsOddSpanTree F S)).image (shift a) := by
  have hS : (S.image (· + a)).image (· + -a) = S :=
    combQA_wid_image_image_add S (add_neg_cancel a)
  ext F
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨-, hF⟩
    have h := isOddSpanTree_shift (-a) hF
    rw [hS] at h
    exact ⟨shift (-a) F, ⟨subset_bonds_of_isOddSpanTree h, h⟩,
      by rw [shift_shift, neg_add_cancel, shift_zero]⟩
  · rintro ⟨G, ⟨-, hG⟩, rfl⟩
    have h := isOddSpanTree_shift a hG
    exact ⟨subset_bonds_of_isOddSpanTree h, h⟩

open Classical in
/-- The pair amplitude of transverse grade `(j, k)` of a set of sites:
`Σ_{F, F'} a_F(z) a_{F'}(w)` over the pairs of all-odd spanning trees of `S` with
`n₁(F) + n₁(F') = 2j` and `n₂(F) + n₂(F') = 2k`. -/
noncomputable def combQA_wid_pairAmp (z w : ℂ) (j k : ℕ) (S : Finset Site) : ℂ :=
  ∑ F ∈ (bonds S).powerset.filter (fun F ↦ IsOddSpanTree F S),
    ∑ F' ∈ (bonds S).powerset.filter (fun F ↦ IsOddSpanTree F S),
      if dirCount F 1 + dirCount F' 1 = 2 * j ∧ dirCount F 2 + dirCount F' 2 = 2 * k
      then ratEval z (bondAmp F) * ratEval w (bondAmp F') else 0

/-- The pair amplitude is translation invariant. -/
theorem combQA_wid_pairAmp_image_add (z w : ℂ) (j k : ℕ) (S : Finset Site) (a : Site) :
    combQA_wid_pairAmp z w j k (S.image (· + a)) = combQA_wid_pairAmp z w j k S := by
  classical
  rw [combQA_wid_pairAmp, combQA_wid_pairAmp, combQA_wid_trees_image_add,
    Finset.sum_image fun F _ F' _ h ↦ shift_injective a h]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [Finset.sum_image fun F _ F' _ h ↦ shift_injective a h]
  refine Finset.sum_congr rfl fun F' _ ↦ ?_
  simp only [dirCount_shift, bondAmp_shift]

/-- A set with non-zero pair amplitude of grade `(j, k)` has a pair of all-odd spanning trees
of that grade. -/
theorem combQA_wid_pairAmp_ne_zero {z w : ℂ} {j k : ℕ} {S : Finset Site}
    (h : combQA_wid_pairAmp z w j k S ≠ 0) :
    ∃ F F' : Finset Bond, IsOddSpanTree F S ∧ IsOddSpanTree F' S ∧
      dirCount F 1 + dirCount F' 1 = 2 * j ∧ dirCount F 2 + dirCount F' 2 = 2 * k := by
  classical
  rw [combQA_wid_pairAmp] at h
  obtain ⟨F, hF, hF0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨F', hF', hF0'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hF0
  refine ⟨F, F', (Finset.mem_filter.mp hF).2, (Finset.mem_filter.mp hF').2, ?_⟩
  by_contra hc
  exact hF0' (by simp only [hc, ↓reduceIte])

/-- An all-odd spanning tree of a set of sites of the plane `x 0 = 0` has only bonds of the
directions `1` and `2`: `n₁(F) + n₂(F) = |S| - 1`. -/
theorem combQA_wid_dirCount_planar {F : Finset Bond} {S : Finset Site}
    (hF : IsOddSpanTree F S) (hplane : ∀ x ∈ S, x 0 = 0) :
    dirCount F 1 + dirCount F 2 + 1 = S.card := by
  have hsub := subset_bonds_of_isOddSpanTree hF
  have hc0 : dirCount F 0 = 0 := by
    rw [dirCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hb0
    have hm := mem_bonds_iff.mp (hsub hb)
    have h1 := hplane _ hm.1
    have h2 := hplane _ hm.2
    rw [add_unitVec_apply, h1] at h2
    simp only [hb0, ↓reduceIte] at h2
    omega
  have hc : F.card = dirCount F 0 + dirCount F 1 + dirCount F 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun b : Bond ↦ b.2) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Fin.sum_univ_three]
    rfl
  have := hF.2.1
  omega

/-- For a planar set of `2r` sites and `j + k = 2r - 1`, the pair amplitude of the library
(pairs of trees with `2k` bonds of direction `2`, both amplitudes at `ζ`) is the pair amplitude
of grade `(j, k)` with the second amplitude at `ζ⁻¹`. -/
theorem combQA_wid_treePairAmp_eq {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {j k : ℕ}
    (h : j + k + 1 = 2 * r) {S : Finset Site} (hplane : ∀ x ∈ S, x 0 = 0)
    (hS : S.card = 2 * r) :
    treePairAmp ζ S (2 * k) = combQA_wid_pairAmp ζ ζ⁻¹ j k S := by
  classical
  rw [treePairAmp, combQA_wid_pairAmp]
  refine Finset.sum_congr rfl fun F hF ↦ Finset.sum_congr rfl fun F' hF' ↦ ?_
  have hT := (Finset.mem_filter.mp hF).2
  have hT' := (Finset.mem_filter.mp hF').2
  have e1 := combQA_wid_dirCount_planar hT hplane
  have e2 := combQA_wid_dirCount_planar hT' hplane
  rw [(combA_ratEval_inv_bondAmp hζ hT' hS).2]
  exact if_congr (by omega) rfl rfl

open Classical in
/-- **Eq. `aniso:bulk-residue`** (l.810-818), by translation classes. For `j + k = 2r - 1`, a
primitive `r`-th root of unity `ζ` and the rational function `R` with expansion `R_{j,k}`:
`(1 - q^r) R` is regular at `ζ` and its value there is
`Σ_{[X]} Σ_{F, F'} a_F(ζ) a_{F'}(ζ⁻¹)`, where `[X]` runs over the translation classes of
`2r`-site sets of `ℤ²` (represented by the corner sets; only classes of widths at most
`j + 1, k + 1` contribute) and `F, F'` over the all-odd spanning trees of `ℤ²[X]` with
`n₁(F) + n₁(F') = 2j` and `n₂(F) + n₂(F') = 2k`. -/
theorem combQA_bulk_residue_classes {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {j k : ℕ}
    (h : j + k + 1 = 2 * r) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * R ∈ regAt ζ ∧
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * R) =
        ∑ X ∈ combQA_cornerSets j k (2 * r),
          ∑ F ∈ (bonds X).powerset.filter (fun F ↦ IsOddSpanTree F X),
            ∑ F' ∈ (bonds X).powerset.filter (fun F ↦ IsOddSpanTree F X),
              if dirCount F 1 + dirCount F' 1 = 2 * j ∧ dirCount F 2 + dirCount F' 2 = 2 * k
              then ratEval ζ (bondAmp F) * ratEval ζ⁻¹ (bondAmp F') else 0 := by
  have hN := slice_htFreeEnergy_residue hζ (N := 2 * j + 2 * k) h (by omega) (by omega) R hR
  refine ⟨hN.1, ?_⟩
  rw [hN.2]
  have h1 : ∑ S ∈ anchoredSets (2 * j + 2 * k) (2 * r), treePairAmp ζ S (2 * k) =
      ∑ S ∈ anchoredSets (2 * j + 2 * k) (2 * r), combQA_wid_pairAmp ζ ζ⁻¹ j k S := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [mem_anchoredSets] at hS
    refine combQA_wid_treePairAmp_eq hζ h (fun x hx ↦ ?_) hS.2.1
    have := hS.1 hx
    rw [crossSection, mem_box_three_iff] at this
    omega
  rw [h1]
  exact combQA_wid_sum_anchoredSets_eq (combQA_wid_pairAmp ζ ζ⁻¹ j k)
    (combQA_wid_pairAmp_image_add ζ ζ⁻¹ j k) (by omega) (by omega)
    fun S _ hne x hx y hy ↦ by
      obtain ⟨F, F', hF, hF', e1, e2⟩ := combQA_wid_pairAmp_ne_zero hne
      exact combQA_width_bound hF hF' e1 e2 hx hy

end Ising3D
