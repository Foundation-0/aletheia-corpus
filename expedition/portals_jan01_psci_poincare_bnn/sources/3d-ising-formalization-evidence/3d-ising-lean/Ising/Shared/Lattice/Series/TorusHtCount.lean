import Ising.Shared.Lattice.Series.TorusHtBox

/-!
# Counting the embedded boxes that contain a cluster of the torus

Let `P` be a set of oriented bonds `(x, i)` of the torus `(ℤ/L)³`, `L ≥ 3`, and `K` the
corresponding edge set. In direction `d`:

* `torusHtFits P d m c`: every bond of `P` lies in the window of length `m` starting at `c`,
  i.e. `(x_d - c) mod L + [i = d] < m` — so that `K` lies in the box of sides `n` embedded at
  `a` iff `torusHtFits P d (n d) (a d)` for every `d` (`torusHt_image_subset_boxEdges`);
* `torusHtCutLevels P d`: the levels `x_d` of the bonds of `P` in direction `d` (the cuts
  between `x_d` and `x_d + 1` crossed by `K`);
* `torusHtSiteLevels P d`: the `d`-coordinates of the ends of the bonds of `P`.

A window of length `L` starting at `c` contains `P` iff `c - 1` is not a cut level, and a window
of length `L - 1` iff `c - 1` is not a site level (`torusHtFits_self_iff`,
`torusHtFits_pred_iff`). If `K` has nonzero cluster weight (hence is connected) and fewer than
`L` bonds, exactly one site level is not a cut level (`torusHt_card_siteLevels_sdiff`): the
levels cannot all be cut levels because `K` has fewer than `L` bonds, and two uncut site levels
would split `K` into two vertex-disjoint parts. Hence the signed number of embedded boxes with
sides `L - ε_d` that contain `K` is `1` (`torusHt_mult_eq_one`).
-/

namespace Ising3D

/-! ### Arithmetic of `ZMod.val` -/

/-- The representative of `u + 1` in `[0, L)`. -/
theorem torusHt_val_add_one {L : ℕ} [NeZero L] (hL : 2 ≤ L) (u : ZMod L) :
    (u + 1).val = if u.val + 1 = L then 0 else u.val + 1 := by
  have h1 : (1 : ZMod L).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have h2 := ZMod.val_lt u
  rw [ZMod.val_add, h1]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- The representative of `u` is not the last one iff `u ≠ -1`. -/
theorem torusHt_val_add_one_lt {L : ℕ} [NeZero L] (hL : 2 ≤ L) (u : ZMod L) :
    u.val + 1 < L ↔ u + 1 ≠ 0 := by
  have h2 := ZMod.val_lt u
  have h3 := torusHt_val_add_one hL u
  rw [Ne, ← ZMod.val_eq_zero]
  split_ifs at h3 with h <;> omega

/-- The representative of `u` is not one of the last two iff `u ≠ -1` and `u ≠ -2`. -/
theorem torusHt_val_add_two_lt {L : ℕ} [NeZero L] (hL : 2 ≤ L) (u : ZMod L) :
    u.val + 1 < L - 1 ↔ u + 1 ≠ 0 ∧ u + 1 + 1 ≠ 0 := by
  have h2 := ZMod.val_lt u
  have h3 := torusHt_val_add_one hL u
  rw [← torusHt_val_add_one_lt hL u, ← torusHt_val_add_one_lt hL (u + 1)]
  split_ifs at h3 with h <;> omega

/-- The height `(y - c - 1) mod L` above the cut at `c` increases by one from `y` to `y + 1`,
unless `y = c`. -/
theorem torusHt_height_add_one {L : ℕ} [NeZero L] (hL : 2 ≤ L) {c y : ZMod L} (hy : y ≠ c) :
    (y + 1 - c - 1).val = (y - c - 1).val + 1 := by
  have h1 : y + 1 - c - 1 = (y - c - 1) + 1 := by ring
  have h2 : (y - c - 1) + 1 ≠ 0 := fun h ↦ hy (by linear_combination h)
  have h3 := (torusHt_val_add_one_lt hL (y - c - 1)).2 h2
  have h4 := torusHt_val_add_one hL (y - c - 1)
  rw [h1]
  split_ifs at h4 <;> omega

/-- The level `c` itself has the largest height above the cut at `c`. -/
theorem torusHt_height_lt {L : ℕ} [NeZero L] (hL : 2 ≤ L) {c y : ZMod L} (hy : y ≠ c) :
    (y - c - 1).val < (c - c - 1).val := by
  have h2 : (y - c - 1) + 1 ≠ 0 := fun h ↦ hy (by linear_combination h)
  have h3 := (torusHt_val_add_one_lt hL (y - c - 1)).2 h2
  have h4 : ¬ ((c - c - 1 : ZMod L).val + 1 < L) := by
    rw [torusHt_val_add_one_lt hL, not_not]
    ring
  omega

/-! ### Windows, cut levels and site levels -/

/-- In direction `d`, every oriented bond `(x, i)` of `P` lies in the window of length `m`
starting at `c`: `(x_d - c) mod L + [i = d] < m`. -/
def torusHtFits {L : ℕ} (P : Finset (InfraSite L × Fin 3)) (d : Fin 3) (m : ℕ) (c : ZMod L) :
    Prop :=
  ∀ p ∈ P, (p.1 d - c).val + (if p.2 = d then 1 else 0) < m

/-- Fitting in a window is decidable. -/
instance torusHtFitsDecidable {L : ℕ} (P : Finset (InfraSite L × Fin 3)) (d : Fin 3) (m : ℕ)
    (c : ZMod L) : Decidable (torusHtFits P d m c) :=
  Finset.decidableDforallFinset

/-- The levels `x_d` of the bonds `(x, d)` of `P` in direction `d`. -/
def torusHtCutLevels {L : ℕ} (P : Finset (InfraSite L × Fin 3)) (d : Fin 3) :
    Finset (ZMod L) :=
  (P.filter fun p ↦ p.2 = d).image fun p ↦ p.1 d

/-- The `d`-coordinates of the ends of the bonds of `P`. -/
def torusHtSiteLevels {L : ℕ} (P : Finset (InfraSite L × Fin 3)) (d : Fin 3) :
    Finset (ZMod L) :=
  P.image (fun p ↦ p.1 d) ∪ (P.filter fun p ↦ p.2 = d).image fun p ↦ p.1 d + 1

/-- The edge set of `P` lies in the box of sides `n d ≤ L` embedded at `a` iff `P` fits, in
every direction `d`, in the window of length `n d` starting at `a d`. -/
theorem torusHt_image_subset_boxEdges {L : ℕ} [NeZero L] (hL : 3 ≤ L) (a : InfraSite L)
    {n : Fin 3 → ℕ} (hn : ∀ d, n d ≤ L) (P : Finset (InfraSite L × Fin 3)) :
    P.image (torusHtBond L) ⊆ torusHtBoxEdges L a n ↔
      ∀ d, torusHtFits P d (n d) (a d) := by
  rw [Finset.image_subset_iff]
  constructor
  · intro h d p hp
    exact (torusHt_bond_mem_boxEdges hL a hn p).1 (h p hp) d
  · intro h p hp
    exact (torusHt_bond_mem_boxEdges hL a hn p).2 fun d ↦ h d p hp

/-- `P` fits in the window of length `L` starting at `c` iff the cut below `c` is not crossed:
`c - 1` is not a cut level. -/
theorem torusHtFits_self_iff {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (P : Finset (InfraSite L × Fin 3)) (d : Fin 3) (c : ZMod L) :
    torusHtFits P d L c ↔ c - 1 ∉ torusHtCutLevels P d := by
  constructor
  · intro h hc
    obtain ⟨p, hp, hpc⟩ := Finset.mem_image.1 hc
    rw [Finset.mem_filter] at hp
    have hpc' : p.1 d = c - 1 := hpc
    have h1 := h p hp.1
    simp only [hp.2, ↓reduceIte] at h1
    rw [torusHt_val_add_one_lt hL] at h1
    exact h1 (by rw [hpc']; ring)
  · intro h p hp
    by_cases hd : p.2 = d
    · simp only [hd, ↓reduceIte]
      rw [torusHt_val_add_one_lt hL]
      intro h0
      refine h (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, hd⟩, ?_⟩)
      show p.1 d = c - 1
      linear_combination h0
    · simp only [hd, ↓reduceIte, add_zero]
      exact ZMod.val_lt _

/-- `P` fits in the window of length `L - 1` starting at `c` iff no end of a bond of `P` is at
level `c - 1`. -/
theorem torusHtFits_pred_iff {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (P : Finset (InfraSite L × Fin 3)) (d : Fin 3) (c : ZMod L) :
    torusHtFits P d (L - 1) c ↔ c - 1 ∉ torusHtSiteLevels P d := by
  constructor
  · intro h hc
    rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨p, hp, hpc⟩ := Finset.mem_image.1 hc
      have hpc' : p.1 d = c - 1 := hpc
      have h1 := h p hp
      have h0 : p.1 d - c + 1 = 0 := by rw [hpc']; ring
      by_cases hd : p.2 = d
      · simp only [hd, ↓reduceIte] at h1
        exact ((torusHt_val_add_two_lt hL _).1 h1).1 h0
      · simp only [hd, ↓reduceIte, add_zero] at h1
        have h2 : (p.1 d - c).val + 1 < L := by omega
        exact (torusHt_val_add_one_lt hL _).1 h2 h0
    · obtain ⟨p, hp, hpc⟩ := Finset.mem_image.1 hc
      rw [Finset.mem_filter] at hp
      have hpc' : p.1 d + 1 = c - 1 := hpc
      have h1 := h p hp.1
      simp only [hp.2, ↓reduceIte] at h1
      exact ((torusHt_val_add_two_lt hL _).1 h1).2 (by linear_combination hpc')
  · intro h p hp
    have h1 : p.1 d - c + 1 ≠ 0 := fun h0 ↦
      h (Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, hp, by
        show p.1 d = c - 1
        linear_combination h0⟩))
    by_cases hd : p.2 = d
    · simp only [hd, ↓reduceIte]
      rw [torusHt_val_add_two_lt hL]
      refine ⟨h1, fun h0 ↦ h (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨p, Finset.mem_filter.2 ⟨hp, hd⟩, ?_⟩))⟩
      show p.1 d + 1 = c - 1
      linear_combination h0
    · simp only [hd, ↓reduceIte, add_zero]
      have h2 := (torusHt_val_add_one_lt hL _).2 h1
      omega

/-! ### Connected clusters -/

/-- If a property `g` of the sites takes the same value at the two ends of every bond of `P`
but is not constant on `P`, then the edge set of `P` splits into two nonempty vertex-disjoint
parts and its cluster weight vanishes. -/
theorem torusHtGraphWeight_eq_zero_of_split {L : ℕ} (P : Finset (InfraSite L × Fin 3))
    (g : InfraSite L → Prop) (hg : ∀ p ∈ P, g p.1 ↔ g (p.1 + infraUnit L p.2))
    (h₁ : ∃ p ∈ P, g p.1) (h₂ : ∃ p ∈ P, ¬ g p.1) :
    torusHtGraphWeight (P.image (torusHtBond L)) = 0 := by
  classical
  have hunion : P.image (torusHtBond L) =
      (P.filter fun p ↦ g p.1).image (torusHtBond L) ∪
        (P.filter fun p ↦ ¬ g p.1).image (torusHtBond L) := by
    rw [← Finset.image_union, Finset.filter_union_filter_not_eq]
  rw [hunion]
  refine torusHtGraphWeight_union_eq_zero _ _ ?_ ?_ ?_
  · intro e₁ he₁ e₂ he₂ v hv₁ hv₂
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.1 he₁
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.1 he₂
    rw [Finset.mem_filter] at hp₁ hp₂
    have hv₁' : g v := by
      rcases Sym2.mem_iff.1 hv₁ with rfl | rfl
      · exact hp₁.2
      · exact (hg p₁ hp₁.1).1 hp₁.2
    have hv₂' : ¬ g v := by
      rcases Sym2.mem_iff.1 hv₂ with rfl | rfl
      · exact hp₂.2
      · exact fun h ↦ hp₂.2 ((hg p₂ hp₂.1).2 h)
    exact hv₂' hv₁'
  · obtain ⟨p, hp, hgp⟩ := h₁
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, hgp⟩)⟩
  · obtain ⟨p, hp, hgp⟩ := h₂
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hp, hgp⟩)⟩

/-- **One uncut site level.** If the edge set of `P` has nonzero cluster weight and `P` has
fewer than `L` bonds, then in every direction exactly one site level is not a cut level (the
top level of the cluster). -/
theorem torusHt_card_siteLevels_sdiff {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (P : Finset (InfraSite L × Fin 3))
    (hw : torusHtGraphWeight (P.image (torusHtBond L)) ≠ 0) (hP : P.card < L) (d : Fin 3) :
    (torusHtSiteLevels P d \ torusHtCutLevels P d).card = 1 := by
  have hL2 : 2 ≤ L := by omega
  have hcut : ∀ p ∈ P, p.2 = d → p.1 d ∈ torusHtCutLevels P d := fun p hp hd ↦
    Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, hd⟩, rfl⟩
  refine le_antisymm (Finset.card_le_one.2 fun c₁ hc₁ c₂ hc₂ ↦ ?_) (Finset.card_pos.2 ?_)
  · -- two uncut site levels would split the cluster
    by_contra hne
    rw [Finset.mem_sdiff] at hc₁ hc₂
    apply hw
    refine torusHtGraphWeight_eq_zero_of_split P
      (fun v ↦ (v d - c₁ - 1).val ≤ (c₂ - c₁ - 1).val) ?_ ?_ ?_
    · intro p hp
      by_cases hd : p.2 = d
      · have hT := hcut p hp hd
        have h1 : p.1 d ≠ c₁ := fun h ↦ hc₁.2 (h ▸ hT)
        have h2 : p.1 d ≠ c₂ := fun h ↦ hc₂.2 (h ▸ hT)
        have h3 : (p.1 d - c₁ - 1).val ≠ (c₂ - c₁ - 1).val := fun h ↦ h2 (by
          have h' := ZMod.val_injective L h
          linear_combination h')
        have h4 : (p.1 + infraUnit L p.2) d = p.1 d + 1 := by
          rw [Pi.add_apply, hd, infraUnit_apply_self]
        have h5 := torusHt_height_add_one hL2 h1
        simp only [h4]
        omega
      · have h4 : (p.1 + infraUnit L p.2) d = p.1 d := by
          rw [Pi.add_apply, infraUnit_apply_ne L (Ne.symm hd), add_zero]
        simp only [h4]
    · rcases Finset.mem_union.1 hc₂.1 with h | h
      · obtain ⟨p, hp, hpc⟩ := Finset.mem_image.1 h
        have hpc' : p.1 d = c₂ := hpc
        exact ⟨p, hp, by simp only [hpc', le_refl]⟩
      · obtain ⟨p, hp, hpc⟩ := Finset.mem_image.1 h
        rw [Finset.mem_filter] at hp
        have hpc' : p.1 d + 1 = c₂ := hpc
        have h1 : p.1 d ≠ c₁ := fun h ↦ hc₁.2 (h ▸ hcut p hp.1 hp.2)
        have h5 := torusHt_height_add_one hL2 h1
        rw [hpc'] at h5
        refine ⟨p, hp.1, ?_⟩
        show (p.1 d - c₁ - 1).val ≤ (c₂ - c₁ - 1).val
        omega
    · have htop := torusHt_height_lt hL2 (Ne.symm hne : c₂ ≠ c₁)
      rcases Finset.mem_union.1 hc₁.1 with h | h
      · obtain ⟨p, hp, hpc⟩ := Finset.mem_image.1 h
        have hpc' : p.1 d = c₁ := hpc
        refine ⟨p, hp, ?_⟩
        show ¬ (p.1 d - c₁ - 1).val ≤ (c₂ - c₁ - 1).val
        rw [hpc']
        omega
      · obtain ⟨p, hp, hpc⟩ := Finset.mem_image.1 h
        rw [Finset.mem_filter] at hp
        have hpc' : p.1 d + 1 = c₁ := hpc
        have hT := hcut p hp.1 hp.2
        have h1 : p.1 d ≠ c₁ := fun h ↦ hc₁.2 (h ▸ hT)
        have h2 : p.1 d ≠ c₂ := fun h ↦ hc₂.2 (h ▸ hT)
        have h3 : (p.1 d - c₁ - 1).val ≠ (c₂ - c₁ - 1).val := fun h ↦ h2 (by
          have h' := ZMod.val_injective L h
          linear_combination h')
        have h5 := torusHt_height_add_one hL2 h1
        rw [hpc'] at h5
        refine ⟨p, hp.1, ?_⟩
        show ¬ (p.1 d - c₁ - 1).val ≤ (c₂ - c₁ - 1).val
        omega
  · -- if every site level were a cut level, the cut levels would exhaust `ZMod L`
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hPne : P.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      rintro rfl
      exact hw (by rw [Finset.image_empty, torusHtGraphWeight_empty])
    obtain ⟨p₀, hp₀⟩ := hPne
    have ht₀ : p₀.1 d ∈ torusHtCutLevels P d :=
      hemp (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp₀))
    have hstep : ∀ t ∈ torusHtCutLevels P d, t + 1 ∈ torusHtCutLevels P d := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      exact hemp (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun p : InfraSite L × Fin 3 ↦ p.1 d + 1) hp))
    have hall : ∀ n : ℕ, p₀.1 d + (n : ZMod L) ∈ torusHtCutLevels P d := by
      intro n
      induction n with
      | zero => simpa using ht₀
      | succ n ih =>
        have h := hstep _ ih
        rwa [add_assoc, ← Nat.cast_succ] at h
    have huniv : torusHtCutLevels P d = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro x
      have h := hall (x - p₀.1 d).val
      rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h
    have hcard : (torusHtCutLevels P d).card ≤ P.card :=
      Finset.card_image_le.trans (Finset.card_filter_le _ _)
    rw [huniv, Finset.card_univ, ZMod.card] at hcard
    omega

/-- In every direction, the windows of length `L` that contain a connected cluster with fewer
than `L` bonds are one more than the windows of length `L - 1` that contain it. -/
theorem torusHt_card_fits {L : ℕ} [NeZero L] (hL : 3 ≤ L) (P : Finset (InfraSite L × Fin 3))
    (hw : torusHtGraphWeight (P.image (torusHtBond L)) ≠ 0) (hP : P.card < L) (d : Fin 3) :
    (Finset.univ.filter (torusHtFits P d L)).card =
      (Finset.univ.filter (torusHtFits P d (L - 1))).card + 1 := by
  have hL2 : 2 ≤ L := by omega
  have hsub : Finset.univ.filter (torusHtFits P d (L - 1)) ⊆
      Finset.univ.filter (torusHtFits P d L) := by
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, fun p hp ↦ lt_of_lt_of_le (hc.2 p hp) (Nat.sub_le L 1)⟩
  have hsd : Finset.univ.filter (torusHtFits P d L) \
      Finset.univ.filter (torusHtFits P d (L - 1)) =
        (torusHtSiteLevels P d \ torusHtCutLevels P d).image (· + 1) := by
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    rw [torusHtFits_self_iff hL2, torusHtFits_pred_iff hL2, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨c - 1, ⟨h2, h1⟩, sub_add_cancel c 1⟩
    · rintro ⟨l, ⟨h2, h1⟩, rfl⟩
      rw [add_sub_cancel_right]
      exact ⟨h1, h2⟩
  rw [← Finset.card_sdiff_add_card_eq_card hsub, hsd,
    Finset.card_image_of_injective _ (add_left_injective 1),
    torusHt_card_siteLevels_sdiff hL P hw hP d, add_comm]

/-- **The signed number of boxes containing a cluster is one.** If the edge set `K` of `P` has
nonzero cluster weight and fewer than `L` bonds, then
`Σ_ε (-1)^{|ε|} #{a | K ⊆ box of sides L - ε_d embedded at a} = 1`. -/
theorem torusHt_mult_eq_one {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (P : Finset (InfraSite L × Fin 3))
    (hw : torusHtGraphWeight (P.image (torusHtBond L)) ≠ 0) (hP : P.card < L) :
    ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
      ∑ a : InfraSite L, (if P.image (torusHtBond L) ⊆
        torusHtBoxEdges L a (fun d ↦ L - (ε d : ℕ)) then (1 : ℚ) else 0) = 1 := by
  have h1 : ∀ (ε : Fin 3 → Fin 2) (a : InfraSite L),
      (if P.image (torusHtBond L) ⊆ torusHtBoxEdges L a (fun d ↦ L - (ε d : ℕ))
        then (1 : ℚ) else 0) =
        ∏ d, (if torusHtFits P d (L - (ε d : ℕ)) (a d) then (1 : ℚ) else 0) := by
    intro ε a
    have hiff : P.image (torusHtBond L) ⊆ torusHtBoxEdges L a (fun d ↦ L - (ε d : ℕ)) ↔
        ∀ d, torusHtFits P d (L - (ε d : ℕ)) (a d) :=
      torusHt_image_subset_boxEdges hL a (fun d ↦ Nat.sub_le L _) P
    rw [Fintype.prod_boole]
    split_ifs with h h' h'
    · rfl
    · exact absurd (hiff.1 h) h'
    · exact absurd (hiff.2 h') h
    · rfl
  have h2 : ∀ ε : Fin 3 → Fin 2,
      ∑ a : InfraSite L, ∏ d, (if torusHtFits P d (L - (ε d : ℕ)) (a d) then (1 : ℚ) else 0) =
        ∏ d, ((Finset.univ.filter (torusHtFits P d (L - (ε d : ℕ)))).card : ℚ) := by
    intro ε
    rw [← Fintype.prod_sum
      (fun d (c : ZMod L) ↦ if torusHtFits P d (L - (ε d : ℕ)) c then (1 : ℚ) else 0)]
    exact Finset.prod_congr rfl fun d _ ↦ Finset.sum_boole _ _
  simp only [h1, h2]
  simp_rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun d (j : Fin 2) ↦
    (-1 : ℚ) ^ (j : ℕ) * ((Finset.univ.filter (torusHtFits P d (L - (j : ℕ)))).card : ℚ)]
  refine Finset.prod_eq_one fun d _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul, Nat.sub_zero]
  rw [torusHt_card_fits hL P hw hP d]
  push_cast
  ring

end Ising3D
