import Ising.Shared.Lattice.PeriodicBoxes.GraphTorusBox

/-!
# Counting the embedded boxes that contain a cluster of a periodic box

Let `P` be a set of oriented bonds `(x, i)` of the periodic box with sides `n d ≥ 3` and `K` the
corresponding edge set. In direction `d`:

* `combR_gtor_fits P d m c`: every bond of `P` lies in the window of length `m` starting at `c`,
  i.e. `(x_d - c) mod n_d + [i = d] < m`;
* `combR_gtor_cutLevels P d`: the levels `x_d` of the bonds of `P` in direction `d`;
* `combR_gtor_siteLevels P d`: the `d`-coordinates of the ends of the bonds of `P`.

A window of length `n_d` starting at `c` contains `P` iff `c - 1` is not a cut level, and a
window of length `n_d - 1` iff `c - 1` is not a site level. If `K` has nonzero cluster weight
(hence is connected) and fewer than `n_d` bonds, exactly one site level is not a cut level
(`combR_gtor_card_siteLevels_sdiff`). Hence the signed number of embedded boxes with sides
`n_d - ε_d` that contain `K` is `1` (`combR_gtor_mult_eq_one`). This is the argument of
`TorusHtCount` for the cubic torus, run direction by direction with the side `n_d`.
-/

namespace Ising3D

/-- In direction `d`, every oriented bond `(x, i)` of `P` lies in the window of length `m`
starting at `c`: `(x_d - c) mod n_d + [i = d] < m`. -/
def combR_gtor_fits {n : Fin 3 → ℕ} (P : Finset (combR_gtor_Site n × Fin 3)) (d : Fin 3)
    (m : ℕ) (c : ZMod (n d)) : Prop :=
  ∀ p ∈ P, (p.1 d - c).val + (if p.2 = d then 1 else 0) < m

/-- Fitting in a window is decidable. -/
instance combR_gtor_fitsDecidable {n : Fin 3 → ℕ} (P : Finset (combR_gtor_Site n × Fin 3))
    (d : Fin 3) (m : ℕ) (c : ZMod (n d)) : Decidable (combR_gtor_fits P d m c) :=
  Finset.decidableDforallFinset

/-- The levels `x_d` of the bonds `(x, d)` of `P` in direction `d`. -/
def combR_gtor_cutLevels {n : Fin 3 → ℕ} (P : Finset (combR_gtor_Site n × Fin 3)) (d : Fin 3) :
    Finset (ZMod (n d)) :=
  (P.filter fun p ↦ p.2 = d).image fun p ↦ p.1 d

/-- The `d`-coordinates of the ends of the bonds of `P`. -/
def combR_gtor_siteLevels {n : Fin 3 → ℕ} (P : Finset (combR_gtor_Site n × Fin 3))
    (d : Fin 3) : Finset (ZMod (n d)) :=
  P.image (fun p ↦ p.1 d) ∪ (P.filter fun p ↦ p.2 = d).image fun p ↦ p.1 d + 1

/-- The edge set of `P` lies in the box of sides `m d ≤ n d` embedded at `a` iff `P` fits, in
every direction `d`, in the window of length `m d` starting at `a d`. -/
theorem combR_gtor_image_subset_boxEdges {n : Fin 3 → ℕ} [∀ i, NeZero (n i)]
    (hn : ∀ i, 3 ≤ n i) (a : combR_gtor_Site n) {m : Fin 3 → ℕ} (hm : ∀ d, m d ≤ n d)
    (P : Finset (combR_gtor_Site n × Fin 3)) :
    P.image (combR_gtor_bond n) ⊆ combR_gtor_boxEdges n a m ↔
      ∀ d, combR_gtor_fits P d (m d) (a d) := by
  rw [Finset.image_subset_iff]
  constructor
  · intro h d p hp
    exact (combR_gtor_bond_mem_boxEdges hn a hm p).1 (h p hp) d
  · intro h p hp
    exact (combR_gtor_bond_mem_boxEdges hn a hm p).2 fun d ↦ h d p hp

/-- `P` fits in the window of length `n_d` starting at `c` iff `c - 1` is not a cut level. -/
theorem combR_gtor_fits_self_iff {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] (d : Fin 3)
    (hL : 2 ≤ n d) (P : Finset (combR_gtor_Site n × Fin 3)) (c : ZMod (n d)) :
    combR_gtor_fits P d (n d) c ↔ c - 1 ∉ combR_gtor_cutLevels P d := by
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

/-- `P` fits in the window of length `n_d - 1` starting at `c` iff no end of a bond of `P` is
at level `c - 1`. -/
theorem combR_gtor_fits_pred_iff {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] (d : Fin 3)
    (hL : 2 ≤ n d) (P : Finset (combR_gtor_Site n × Fin 3)) (c : ZMod (n d)) :
    combR_gtor_fits P d (n d - 1) c ↔ c - 1 ∉ combR_gtor_siteLevels P d := by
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
        have h2 : (p.1 d - c).val + 1 < n d := by omega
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

/-- If a property `g` of the sites takes the same value at the two ends of every bond of `P`
but is not constant on `P`, then the edge set of `P` splits into two nonempty vertex-disjoint
parts and its cluster weight vanishes. -/
theorem combR_gtor_graphWeight_eq_zero_of_split {n : Fin 3 → ℕ}
    (P : Finset (combR_gtor_Site n × Fin 3)) (g : combR_gtor_Site n → Prop)
    (hg : ∀ p ∈ P, g p.1 ↔ g (p.1 + Pi.single p.2 1))
    (h₁ : ∃ p ∈ P, g p.1) (h₂ : ∃ p ∈ P, ¬ g p.1) :
    torusHtGraphWeight (P.image (combR_gtor_bond n)) = 0 := by
  classical
  have hunion : P.image (combR_gtor_bond n) =
      (P.filter fun p ↦ g p.1).image (combR_gtor_bond n) ∪
        (P.filter fun p ↦ ¬ g p.1).image (combR_gtor_bond n) := by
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
fewer than `n_d` bonds, then in direction `d` exactly one site level is not a cut level. -/
theorem combR_gtor_card_siteLevels_sdiff {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] (d : Fin 3)
    (hL : 3 ≤ n d) (P : Finset (combR_gtor_Site n × Fin 3))
    (hw : torusHtGraphWeight (P.image (combR_gtor_bond n)) ≠ 0) (hP : P.card < n d) :
    (combR_gtor_siteLevels P d \ combR_gtor_cutLevels P d).card = 1 := by
  have hL2 : 2 ≤ n d := by omega
  have hcut : ∀ p ∈ P, p.2 = d → p.1 d ∈ combR_gtor_cutLevels P d := fun p hp hd ↦
    Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, hd⟩, rfl⟩
  have hstep : ∀ p : combR_gtor_Site n × Fin 3, p.2 = d →
      (p.1 + (Pi.single p.2 1 : combR_gtor_Site n)) d = p.1 d + 1 := by
    intro p hd
    rw [combR_gtor_add_single_apply]
    simp only [hd, ↓reduceIte]
  have hflat : ∀ p : combR_gtor_Site n × Fin 3, p.2 ≠ d →
      (p.1 + (Pi.single p.2 1 : combR_gtor_Site n)) d = p.1 d := by
    intro p hd
    rw [combR_gtor_add_single_apply]
    simp only [hd, ↓reduceIte, add_zero]
  refine le_antisymm (Finset.card_le_one.2 fun c₁ hc₁ c₂ hc₂ ↦ ?_) (Finset.card_pos.2 ?_)
  · -- two uncut site levels would split the cluster
    by_contra hne
    rw [Finset.mem_sdiff] at hc₁ hc₂
    apply hw
    refine combR_gtor_graphWeight_eq_zero_of_split P
      (fun v ↦ (v d - c₁ - 1).val ≤ (c₂ - c₁ - 1).val) ?_ ?_ ?_
    · intro p hp
      by_cases hd : p.2 = d
      · have hT := hcut p hp hd
        have h1 : p.1 d ≠ c₁ := fun h ↦ hc₁.2 (h ▸ hT)
        have h2 : p.1 d ≠ c₂ := fun h ↦ hc₂.2 (h ▸ hT)
        have h3 : (p.1 d - c₁ - 1).val ≠ (c₂ - c₁ - 1).val := fun h ↦ h2 (by
          have h' := ZMod.val_injective (n d) h
          linear_combination h')
        have h5 := torusHt_height_add_one hL2 h1
        simp only [hstep p hd]
        omega
      · simp only [hflat p hd]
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
          have h' := ZMod.val_injective (n d) h
          linear_combination h')
        have h5 := torusHt_height_add_one hL2 h1
        rw [hpc'] at h5
        refine ⟨p, hp.1, ?_⟩
        show ¬ (p.1 d - c₁ - 1).val ≤ (c₂ - c₁ - 1).val
        omega
  · -- if every site level were a cut level, the cut levels would exhaust `ZMod (n d)`
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hPne : P.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      rintro rfl
      exact hw (by rw [Finset.image_empty, torusHtGraphWeight_empty])
    obtain ⟨p₀, hp₀⟩ := hPne
    have ht₀ : p₀.1 d ∈ combR_gtor_cutLevels P d :=
      hemp (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp₀))
    have hstep' : ∀ t ∈ combR_gtor_cutLevels P d, t + 1 ∈ combR_gtor_cutLevels P d := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ht
      exact hemp (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun p : combR_gtor_Site n × Fin 3 ↦ p.1 d + 1) hp))
    have hall : ∀ k : ℕ, p₀.1 d + (k : ZMod (n d)) ∈ combR_gtor_cutLevels P d := by
      intro k
      induction k with
      | zero => simpa using ht₀
      | succ k ih =>
        have h := hstep' _ ih
        rwa [add_assoc, ← Nat.cast_succ] at h
    have huniv : combR_gtor_cutLevels P d = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro x
      have h := hall (x - p₀.1 d).val
      rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h
    have hcard : (combR_gtor_cutLevels P d).card ≤ P.card :=
      Finset.card_image_le.trans (Finset.card_filter_le _ _)
    rw [huniv, Finset.card_univ, ZMod.card] at hcard
    omega

/-- In direction `d`, the windows of length `n_d` that contain a connected cluster with fewer
than `n_d` bonds are one more than the windows of length `n_d - 1` that contain it. -/
theorem combR_gtor_card_fits {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] (d : Fin 3) (hL : 3 ≤ n d)
    (P : Finset (combR_gtor_Site n × Fin 3))
    (hw : torusHtGraphWeight (P.image (combR_gtor_bond n)) ≠ 0) (hP : P.card < n d) :
    (Finset.univ.filter (combR_gtor_fits P d (n d))).card =
      (Finset.univ.filter (combR_gtor_fits P d (n d - 1))).card + 1 := by
  have hL2 : 2 ≤ n d := by omega
  have hsub : Finset.univ.filter (combR_gtor_fits P d (n d - 1)) ⊆
      Finset.univ.filter (combR_gtor_fits P d (n d)) := by
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, fun p hp ↦ lt_of_lt_of_le (hc.2 p hp) (Nat.sub_le (n d) 1)⟩
  have hsd : Finset.univ.filter (combR_gtor_fits P d (n d)) \
      Finset.univ.filter (combR_gtor_fits P d (n d - 1)) =
        (combR_gtor_siteLevels P d \ combR_gtor_cutLevels P d).image (· + 1) := by
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    rw [combR_gtor_fits_self_iff d hL2, combR_gtor_fits_pred_iff d hL2, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨c - 1, ⟨h2, h1⟩, sub_add_cancel c 1⟩
    · rintro ⟨l, ⟨h2, h1⟩, rfl⟩
      rw [add_sub_cancel_right]
      exact ⟨h1, h2⟩
  rw [← Finset.card_sdiff_add_card_eq_card hsub, hsd,
    Finset.card_image_of_injective _ (add_left_injective 1),
    combR_gtor_card_siteLevels_sdiff d hL P hw hP, add_comm]

/-- **The signed number of boxes containing a cluster is one.** If the edge set `K` of `P` has
nonzero cluster weight and fewer than `min n_d` bonds, then
`Σ_ε (-1)^{|ε|} #{a | K ⊆ box of sides n_d - ε_d embedded at a} = 1`. -/
theorem combR_gtor_mult_eq_one {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] (hn : ∀ i, 3 ≤ n i)
    (P : Finset (combR_gtor_Site n × Fin 3))
    (hw : torusHtGraphWeight (P.image (combR_gtor_bond n)) ≠ 0) (hP : ∀ d, P.card < n d) :
    ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
      ∑ a : combR_gtor_Site n, (if P.image (combR_gtor_bond n) ⊆
        combR_gtor_boxEdges n a (fun d ↦ n d - (ε d : ℕ)) then (1 : ℚ) else 0) = 1 := by
  have h1 : ∀ (ε : Fin 3 → Fin 2) (a : combR_gtor_Site n),
      (if P.image (combR_gtor_bond n) ⊆ combR_gtor_boxEdges n a (fun d ↦ n d - (ε d : ℕ))
        then (1 : ℚ) else 0) =
        ∏ d, (if combR_gtor_fits P d (n d - (ε d : ℕ)) (a d) then (1 : ℚ) else 0) := by
    intro ε a
    have hiff : P.image (combR_gtor_bond n) ⊆
        combR_gtor_boxEdges n a (fun d ↦ n d - (ε d : ℕ)) ↔
        ∀ d, combR_gtor_fits P d (n d - (ε d : ℕ)) (a d) :=
      combR_gtor_image_subset_boxEdges hn a (fun d ↦ Nat.sub_le (n d) _) P
    rw [Fintype.prod_boole]
    split_ifs with h h' h'
    · rfl
    · exact absurd (hiff.1 h) h'
    · exact absurd (hiff.2 h') h
    · rfl
  have h2 : ∀ ε : Fin 3 → Fin 2,
      ∑ a : combR_gtor_Site n,
        ∏ d, (if combR_gtor_fits P d (n d - (ε d : ℕ)) (a d) then (1 : ℚ) else 0) =
        ∏ d, ((Finset.univ.filter (combR_gtor_fits P d (n d - (ε d : ℕ)))).card : ℚ) := by
    intro ε
    rw [← Fintype.prod_sum (fun d (c : ZMod (n d)) ↦
      if combR_gtor_fits P d (n d - (ε d : ℕ)) c then (1 : ℚ) else 0)]
    exact Finset.prod_congr rfl fun d _ ↦ Finset.sum_boole _ _
  simp only [h1, h2]
  simp_rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun d (j : Fin 2) ↦
    (-1 : ℚ) ^ (j : ℕ) *
      ((Finset.univ.filter (combR_gtor_fits P d (n d - (j : ℕ)))).card : ℚ)]
  refine Finset.prod_eq_one fun d _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul, Nat.sub_zero]
  rw [combR_gtor_card_fits d (hn d) P hw (hP d)]
  push_cast
  ring

end Ising3D
