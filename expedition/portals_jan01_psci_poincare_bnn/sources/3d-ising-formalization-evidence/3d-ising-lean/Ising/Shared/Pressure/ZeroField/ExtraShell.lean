import Ising.Shared.Pressure.ZeroField.ExtraSecond

/-!
# Zero-field reductions, complements to stage Z5: exterior geometry and incidence of the
second-stage factors (RG-SECOND-v1)

For a code site `x ∈ C` of a torus with `12 ∣ L`, the factor `W_{K,x}` of the second elimination
(`zeroFieldExtra_second_elimination`) depends on the spins of the exterior sites
`x + d + d'`, `d' ≠ -d`: six axial sites `x ± 2e_i` and twelve face-diagonal sites
`x ± e_i ± e_j`.

* `zeroFieldExtra_dir L k = d_k`, the `k`-th direction; `zeroFieldExtra_shellIdx`, the 18
  canonical index pairs `(k, k')`, `k ≤ k'`, `k' ≠ opp k`; `zeroFieldExtra_shell L x`, the set of
  exterior sites of the block at `x`.
* `zeroFieldExtra_shell_card`: **the exterior sites are 18 distinct sites**;
  `zeroFieldExtra_shell_subset`: they belong to `R` (none is in `C`);
  `zeroFieldExtra_field_congr`: `W_{K,x}` only depends on the spins on the shell.
* `zeroFieldExtra_field_axial_diag`: `H_d = a_d + Σ_{e ⊥ d} b_{de}` with `a_d = τ_{x+2d}`,
  `b_{de} = τ_{x+d+e} = b_{ed}` (`zeroFieldExtra_nb_comm`); `zeroFieldExtra_field_mem`: every
  field is a sum of five spins, `H ∈ {-5, -3, -1, 1, 3, 5}`; `zeroFieldExtra_field_incidence`:
  each `a` variable enters exactly one field and each `b` variable exactly two.
* `zeroFieldExtra_incidence`: **the incidence pattern**: a site `v` of residue `φ(v) = r`
  belongs to the shells of exactly `4, 3, 4, 3, 4` factors for `r = 2, 4, 6, 8, 10`
  (`zeroFieldExtra_mult`), and of none for the other residues.
* `zeroFieldExtra_incidence_weighted`: counted with the multiplicity of common odd neighbours,
  every remaining site meets six block factors.

The finite checks are done in `(ℤ/12)³`, onto which every torus with `12 ∣ L` projects
(`zeroFieldExtra_red`).
-/

open Filter Topology MeasureTheory
open scoped Polynomial

namespace Ising3D

noncomputable section

open Classical

/-! ### Directions -/

/-- The `k`-th direction `d_k` (`+e₀, -e₀, +e₁, -e₁, +e₂, -e₂`) as a site of the torus. -/
def zeroFieldExtra_dir (L : ℕ) (k : Fin 6) : InfraSite L := zeroFieldExtra_nb L 0 k

/-- The `k`-th neighbour of `x` is `x + d_k`. -/
theorem zeroFieldExtra_nb_eq_add (L : ℕ) (x : InfraSite L) (k : Fin 6) :
    zeroFieldExtra_nb L x k = x + zeroFieldExtra_dir L k := by
  unfold zeroFieldExtra_dir zeroFieldExtra_nb
  split_ifs
  · rw [zero_add]
  · rw [zero_sub, sub_eq_add_neg]

/-- A second neighbour is `x + d_k + d_{k'}`. -/
theorem zeroFieldExtra_nb_nb (L : ℕ) (x : InfraSite L) (k k' : Fin 6) :
    zeroFieldExtra_nb L (zeroFieldExtra_nb L x k) k' =
      x + (zeroFieldExtra_dir L k + zeroFieldExtra_dir L k') := by
  rw [zeroFieldExtra_nb_eq_add, zeroFieldExtra_nb_eq_add, add_assoc]

/-- `b_{de} = b_{ed}`: second neighbours do not depend on the order of the two steps. -/
theorem zeroFieldExtra_nb_comm (L : ℕ) (x : InfraSite L) (k k' : Fin 6) :
    zeroFieldExtra_nb L (zeroFieldExtra_nb L x k) k' =
      zeroFieldExtra_nb L (zeroFieldExtra_nb L x k') k := by
  rw [zeroFieldExtra_nb_nb, zeroFieldExtra_nb_nb, add_comm (zeroFieldExtra_dir L k)]

/-- The code increments `φ(d_k)`: the six odd residues `1, 11, 3, 9, 5, 7` modulo `12`. -/
def zeroFieldExtra_inc (k : Fin 6) : ZMod 12 := ![1, 11, 3, 9, 5, 7] k

/-- The code of a neighbour: `φ(x + d_k) = φ(x) + φ(d_k)`. -/
theorem zeroFieldExtra_phi_nb (L : ℕ) (h : 12 ∣ L) (x : InfraSite L) (k : Fin 6) :
    zeroField_phi L h (zeroFieldExtra_nb L x k) = zeroField_phi L h x + zeroFieldExtra_inc k := by
  have hneg : ∀ i : Fin 3, zeroField_phi L h (x - infraUnit L i) =
      zeroField_phi L h x + -(![1, 3, 5] : Fin 3 → ZMod 12) i := fun i ↦ by
    rw [zeroField_sec_phi_sub, zeroField_sec_phi_unit, sub_eq_add_neg]
  have hpos : ∀ i : Fin 3, zeroField_phi L h (x + infraUnit L i) =
      zeroField_phi L h x + (![1, 3, 5] : Fin 3 → ZMod 12) i := fun i ↦ by
    rw [zeroField_sec_phi_add, zeroField_sec_phi_unit]
  fin_cases k
  · exact hpos 0
  · exact hneg 0
  · exact hpos 1
  · exact hneg 1
  · exact hpos 2
  · exact hneg 2

/-- The code of a second neighbour. -/
theorem zeroFieldExtra_phi_nb_nb (L : ℕ) (h : 12 ∣ L) (x : InfraSite L) (k k' : Fin 6) :
    zeroField_phi L h (zeroFieldExtra_nb L (zeroFieldExtra_nb L x k) k') =
      zeroField_phi L h x + (zeroFieldExtra_inc k + zeroFieldExtra_inc k') := by
  rw [zeroFieldExtra_phi_nb, zeroFieldExtra_phi_nb, add_assoc]

/-! ### Reduction modulo 12 -/

/-- The projection `(ℤ/L)³ → (ℤ/12)³` of a torus with `12 ∣ L`. -/
def zeroFieldExtra_red (L : ℕ) (h : 12 ∣ L) (x : InfraSite L) : InfraSite 12 :=
  fun i ↦ ZMod.castHom h (ZMod 12) (x i)

/-- The projection is additive. -/
theorem zeroFieldExtra_red_add (L : ℕ) (h : 12 ∣ L) (x y : InfraSite L) :
    zeroFieldExtra_red L h (x + y) = zeroFieldExtra_red L h x + zeroFieldExtra_red L h y := by
  funext i
  exact map_add (ZMod.castHom h (ZMod 12)) (x i) (y i)

/-- The projection maps unit vectors to unit vectors. -/
theorem zeroFieldExtra_red_unit (L : ℕ) (h : 12 ∣ L) (i : Fin 3) :
    zeroFieldExtra_red L h (infraUnit L i) = infraUnit 12 i := by
  funext j
  show ZMod.castHom h (ZMod 12) (infraUnit L i j) = infraUnit 12 i j
  by_cases hj : j = i
  · subst hj
    rw [infraUnit_apply_self, infraUnit_apply_self, map_one]
  · rw [infraUnit_apply_ne L hj, infraUnit_apply_ne 12 hj, map_zero]

/-- The projection maps the directions to the directions. -/
theorem zeroFieldExtra_red_dir (L : ℕ) (h : 12 ∣ L) (k : Fin 6) :
    zeroFieldExtra_red L h (zeroFieldExtra_dir L k) = zeroFieldExtra_dir 12 k := by
  have hneg : ∀ y : InfraSite L, zeroFieldExtra_red L h (-y) = -zeroFieldExtra_red L h y := by
    intro y
    funext i
    exact map_neg (ZMod.castHom h (ZMod 12)) (y i)
  unfold zeroFieldExtra_dir zeroFieldExtra_nb
  split_ifs
  · rw [zero_add, zero_add, zeroFieldExtra_red_unit]
  · rw [zero_sub, zero_sub, hneg, zeroFieldExtra_red_unit]

/-! ### The shell of a block -/

/-- The 18 canonical index pairs of the exterior sites: `(k, k')` with `k ≤ k'` and
`d_{k'} ≠ -d_k` (six axial pairs `k = k'`, twelve face-diagonal pairs). -/
def zeroFieldExtra_shellIdx : Finset (Fin 6 × Fin 6) :=
  Finset.univ.filter fun p ↦ p.1 ≤ p.2 ∧ p.2 ≠ zeroFieldExtra_opp p.1

/-- The exterior sites `x + d + d'`, `d' ≠ -d`, of the block at `x`. -/
def zeroFieldExtra_shell (L : ℕ) (x : InfraSite L) : Finset (InfraSite L) :=
  zeroFieldExtra_shellIdx.image fun p ↦ zeroFieldExtra_nb L (zeroFieldExtra_nb L x p.1) p.2

/-- There are 18 canonical index pairs. -/
theorem zeroFieldExtra_shellIdx_card : zeroFieldExtra_shellIdx.card = 18 := by
  decide

/-- Finite check in `(ℤ/12)³`: the 18 exterior offsets `d + d'` are pairwise distinct. -/
theorem zeroFieldExtra_shell_inj12 :
    ∀ p ∈ zeroFieldExtra_shellIdx, ∀ q ∈ zeroFieldExtra_shellIdx,
      zeroFieldExtra_dir 12 p.1 + zeroFieldExtra_dir 12 p.2 =
        zeroFieldExtra_dir 12 q.1 + zeroFieldExtra_dir 12 q.2 → p = q := by
  decide

/-- The 18 exterior offsets are pairwise distinct on every torus with `12 ∣ L`. -/
theorem zeroFieldExtra_shell_injOn (L : ℕ) (h : 12 ∣ L) :
    Set.InjOn (fun p : Fin 6 × Fin 6 ↦ zeroFieldExtra_dir L p.1 + zeroFieldExtra_dir L p.2)
      (zeroFieldExtra_shellIdx : Set (Fin 6 × Fin 6)) := by
  intro p hp q hq hpq
  have h1 := congrArg (zeroFieldExtra_red L h) hpq
  simp only [zeroFieldExtra_red_add, zeroFieldExtra_red_dir] at h1
  exact zeroFieldExtra_shell_inj12 p hp q hq h1

/-- **(exterior geometry)** the exterior sites of a block are 18 distinct sites, `12 ∣ L`. -/
theorem zeroFieldExtra_shell_card (L : ℕ) (h : 12 ∣ L) (x : InfraSite L) :
    (zeroFieldExtra_shell L x).card = 18 := by
  rw [zeroFieldExtra_shell, Finset.card_image_of_injOn, zeroFieldExtra_shellIdx_card]
  intro p hp q hq hpq
  simp only [zeroFieldExtra_nb_nb] at hpq
  exact zeroFieldExtra_shell_injOn L h hp hq (add_left_cancel hpq)

/-- Admissibility of a pair of directions is symmetric: `d' ≠ -d` iff `d ≠ -d'`. -/
theorem zeroFieldExtra_opp_symm :
    ∀ k k' : Fin 6, k' ≠ zeroFieldExtra_opp k → k ≠ zeroFieldExtra_opp k' := by
  decide

/-- Every second neighbour `x + d_k + d_{k'}` with `d_{k'} ≠ -d_k` is an exterior site. -/
theorem zeroFieldExtra_nb_nb_mem_shell (L : ℕ) (x : InfraSite L) {k k' : Fin 6}
    (hk : k' ≠ zeroFieldExtra_opp k) :
    zeroFieldExtra_nb L (zeroFieldExtra_nb L x k) k' ∈ zeroFieldExtra_shell L x := by
  rw [zeroFieldExtra_shell, Finset.mem_image]
  rcases le_total k k' with hle | hle
  · exact ⟨(k, k'), Finset.mem_filter.2 ⟨Finset.mem_univ _, hle, hk⟩, rfl⟩
  · exact ⟨(k', k), Finset.mem_filter.2 ⟨Finset.mem_univ _, hle, zeroFieldExtra_opp_symm k k' hk⟩,
      zeroFieldExtra_nb_comm L x k' k⟩

/-- **(18-site factors)** the fields of the block at `x`, hence the factor `W_{K,x}`, only
depend on the spins on the 18 exterior sites. -/
theorem zeroFieldExtra_field_congr (L : ℕ) [NeZero L] (x : InfraSite L)
    {τ τ' : Finset (InfraSite L)} (hτ : ∀ v ∈ zeroFieldExtra_shell L x, v ∈ τ ↔ v ∈ τ') :
    zeroFieldExtra_field L τ x = zeroFieldExtra_field L τ' x := by
  funext k
  unfold zeroFieldExtra_field
  refine Finset.sum_congr rfl fun k' hk' ↦ ?_
  have hm := hτ _ (zeroFieldExtra_nb_nb_mem_shell L x (Finset.ne_of_mem_erase hk'))
  simp only [spin, hm]

/-- The exterior sites of a block at a code site are remaining sites: the shell lies in `R`
(none of the 18 sites is in `C`). -/
theorem zeroFieldExtra_shell_subset (L : ℕ) [NeZero L] (h : 12 ∣ L) {x : InfraSite L}
    (hx : x ∈ zeroFieldExtra_codeSites L h) :
    zeroFieldExtra_shell L x ⊆ zeroFieldExtra_restSites L h := by
  intro v hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
  exact zeroFieldExtra_nb_nb_mem_rest L h hx (Finset.mem_filter.1 hp).2.2

/-! ### The fields -/

/-- A direction is not its own opposite. -/
theorem zeroFieldExtra_opp_ne : ∀ k : Fin 6, k ≠ zeroFieldExtra_opp k := by
  decide

/-- **(exterior geometry)** `H_d = a_d + Σ_{e ⊥ d} b_{de}`: the axial spin `a_d = τ_{x+2d}` plus
the four face-diagonal spins `b_{de} = τ_{x+d+e}`, `e ≠ ±d`. -/
theorem zeroFieldExtra_field_axial_diag (L : ℕ) [NeZero L] (τ : Finset (InfraSite L))
    (x : InfraSite L) (k : Fin 6) :
    zeroFieldExtra_field L τ x k =
      spin τ (zeroFieldExtra_nb L (zeroFieldExtra_nb L x k) k) +
        ∑ k' ∈ (Finset.univ.erase (zeroFieldExtra_opp k)).erase k,
          spin τ (zeroFieldExtra_nb L (zeroFieldExtra_nb L x k) k') :=
  (Finset.add_sum_erase _ _ (Finset.mem_erase.2
    ⟨zeroFieldExtra_opp_ne k, Finset.mem_univ k⟩)).symm

/-- Every field is a sum of five spins: `H = 5 - 2n` with `n ≤ 5` the number of minus spins,
i.e. `H ∈ {-5, -3, -1, 1, 3, 5}`. -/
theorem zeroFieldExtra_field_mem (L : ℕ) [NeZero L] (τ : Finset (InfraSite L))
    (x : InfraSite L) (k : Fin 6) :
    ∃ n : ℕ, n ≤ 5 ∧ zeroFieldExtra_field L τ x k = 5 - 2 * (n : ℝ) := by
  have hcard : (Finset.univ.erase (zeroFieldExtra_opp k)).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  refine ⟨((Finset.univ.erase (zeroFieldExtra_opp k)).filter fun k' ↦
    zeroFieldExtra_nb L (zeroFieldExtra_nb L x k) k' ∈ τ).card, ?_, ?_⟩
  · rw [← hcard]
    exact Finset.card_filter_le _ _
  · have hs : ∀ v : InfraSite L, spin τ v = 1 - 2 * (if v ∈ τ then (1 : ℝ) else 0) := by
      intro v
      unfold spin
      split_ifs <;> norm_num
    unfold zeroFieldExtra_field
    rw [Finset.sum_congr rfl fun k' _ ↦ hs _, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, hcard, Finset.sum_boole]
    norm_num

/-- Finite check in `(ℤ/12)³`: an exterior offset `d + d'`, `d' ≠ -d`, determines the unordered
pair `{d, d'}`. -/
theorem zeroFieldExtra_shell_pair12 :
    ∀ j j' k k' : Fin 6, j' ≠ zeroFieldExtra_opp j → k' ≠ zeroFieldExtra_opp k →
      zeroFieldExtra_dir 12 j + zeroFieldExtra_dir 12 j' =
        zeroFieldExtra_dir 12 k + zeroFieldExtra_dir 12 k' →
      (j = k ∧ j' = k') ∨ (j = k' ∧ j' = k) := by
  decide

/-- **(shared incidence inside a block)** the exterior site `x + d_k + d_{k'}` enters exactly
the fields `H_{d_k}` and `H_{d_{k'}}` of the block at `x`: an axial site (`k = k'`, an `a`
variable) contributes to exactly one field, a face-diagonal site (a `b` variable) to exactly
two. -/
theorem zeroFieldExtra_field_incidence (L : ℕ) (h : 12 ∣ L) (x : InfraSite L) {k k' : Fin 6}
    (hk : k' ≠ zeroFieldExtra_opp k) (j : Fin 6) :
    (∃ j' : Fin 6, j' ≠ zeroFieldExtra_opp j ∧
      zeroFieldExtra_nb L (zeroFieldExtra_nb L x j) j' =
        zeroFieldExtra_nb L (zeroFieldExtra_nb L x k) k') ↔ j = k ∨ j = k' := by
  constructor
  · rintro ⟨j', hj', heq⟩
    rw [zeroFieldExtra_nb_nb, zeroFieldExtra_nb_nb] at heq
    have h1 := congrArg (zeroFieldExtra_red L h) (add_left_cancel heq)
    simp only [zeroFieldExtra_red_add, zeroFieldExtra_red_dir] at h1
    rcases zeroFieldExtra_shell_pair12 j j' k k' hj' hk h1 with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact Or.inl h2
    · exact Or.inr h2
  · intro hj
    rcases hj with hj | hj
    · subst hj
      exact ⟨k', hk, rfl⟩
    · subst hj
      exact ⟨k, zeroFieldExtra_opp_symm k j hk, zeroFieldExtra_nb_comm L x j k⟩

/-! ### Incidence of the factors -/

/-- The shell-residue multiplicities: `4, 3, 4, 3, 4` for the residues `2, 4, 6, 8, 10`, and
`0` for the residue `0` and the odd residues. -/
def zeroFieldExtra_mult (r : ZMod 12) : ℕ :=
  if r = 2 ∨ r = 6 ∨ r = 10 then 4 else if r = 4 ∨ r = 8 then 3 else 0

/-- Finite check in `ℤ/12`: the number of exterior offsets of code residue `r` is the
multiplicity of `r` (axial offsets have residues `2, 10, 6, 6, 10, 2`, the three groups of
face-diagonal offsets `{4, 10, 2, 8}`, `{6, 8, 4, 6}`, `{8, 10, 2, 4}`). -/
theorem zeroFieldExtra_mult_count :
    ∀ r : ZMod 12, (zeroFieldExtra_shellIdx.filter fun p ↦
      zeroFieldExtra_inc p.1 + zeroFieldExtra_inc p.2 = r).card = zeroFieldExtra_mult r := by
  decide

/-- **(incidence pattern)** on a torus with `12 ∣ L`, the number of block factors `W_{K,x}`,
`x ∈ C`, whose shell contains a site `v` is the multiplicity of the residue `φ(v)`: `4, 3, 4, 3,
4` for `φ(v) = 2, 4, 6, 8, 10`. -/
theorem zeroFieldExtra_incidence (L : ℕ) [NeZero L] (h : 12 ∣ L) (v : InfraSite L) :
    ((zeroFieldExtra_codeSites L h).filter fun x ↦ v ∈ zeroFieldExtra_shell L x).card =
      zeroFieldExtra_mult (zeroField_phi L h v) := by
  have hset : (zeroFieldExtra_codeSites L h).filter (fun x ↦ v ∈ zeroFieldExtra_shell L x) =
      (zeroFieldExtra_shellIdx.filter fun p ↦
        zeroFieldExtra_inc p.1 + zeroFieldExtra_inc p.2 = zeroField_phi L h v).image
        fun p ↦ v - (zeroFieldExtra_dir L p.1 + zeroFieldExtra_dir L p.2) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, zeroFieldExtra_codeSites, Finset.mem_univ,
      true_and, zeroFieldExtra_shell]
    constructor
    · rintro ⟨hx, p, hp, hpv⟩
      refine ⟨p, ⟨hp, ?_⟩, ?_⟩
      · rw [← hpv, zeroFieldExtra_phi_nb_nb, hx, zero_add]
      · rw [← hpv, zeroFieldExtra_nb_nb, add_sub_cancel_right]
    · rintro ⟨p, ⟨hp, hpr⟩, rfl⟩
      refine ⟨?_, p, hp, ?_⟩
      · have h1 := zeroFieldExtra_phi_nb_nb L h
          (v - (zeroFieldExtra_dir L p.1 + zeroFieldExtra_dir L p.2)) p.1 p.2
        rw [zeroFieldExtra_nb_nb, sub_add_cancel, hpr] at h1
        exact (add_eq_right.1 h1.symm)
      · rw [zeroFieldExtra_nb_nb, sub_add_cancel]
  rw [hset, Finset.card_image_of_injOn, zeroFieldExtra_mult_count]
  intro p hp q hq hpq
  have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1
  have hq' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).1
  exact zeroFieldExtra_shell_injOn L h hp' hq' (sub_right_injective hpq)

/-- Finite check in `(ℤ/12)³`: the six directions are pairwise distinct. -/
theorem zeroFieldExtra_dir_inj12 :
    ∀ j j' : Fin 6, zeroFieldExtra_dir 12 j = zeroFieldExtra_dir 12 j' → j = j' := by
  decide

/-- The six neighbours of a site are pairwise distinct, `12 ∣ L`. -/
theorem zeroFieldExtra_nb_injective (L : ℕ) (h : 12 ∣ L) (v : InfraSite L) :
    Function.Injective (zeroFieldExtra_nb L v) := by
  intro j j' hjj
  rw [zeroFieldExtra_nb_eq_add, zeroFieldExtra_nb_eq_add] at hjj
  have h1 := congrArg (zeroFieldExtra_red L h) (add_left_cancel hjj)
  rw [zeroFieldExtra_red_dir, zeroFieldExtra_red_dir] at h1
  exact zeroFieldExtra_dir_inj12 j j' h1

/-- **(incidence, with multiplicity)** every even site `v` has six odd neighbours, and each of
them is the neighbour `x + d_k` of exactly one code site: there are exactly six pairs
`(x, k) ∈ C × D` such that `x + d_k` is adjacent to `v` (a face-diagonal offset `v - x` counts
twice, an axial offset once). -/
theorem zeroFieldExtra_incidence_weighted (L : ℕ) [NeZero L] (h : 12 ∣ L) (v : InfraSite L)
    (hv : v ∈ zeroField_evenSites L) :
    ((zeroFieldExtra_codeSites L h ×ˢ (Finset.univ : Finset (Fin 6))).filter fun p ↦
      ∃ j : Fin 6, zeroFieldExtra_nb L v j = zeroFieldExtra_nb L p.1 p.2).card = 6 := by
  obtain ⟨-, h2, h3⟩ := zeroFieldExtra_block_bijOn L h
  have hev := zeroFieldExtra_even_of_dvd h
  have hN : (Finset.univ.image (zeroFieldExtra_nb L v)).card = 6 := by
    rw [Finset.card_image_of_injective _ (zeroFieldExtra_nb_injective L h v), Finset.card_univ,
      Fintype.card_fin]
  refine Eq.trans ?_ hN
  refine Finset.card_nbij (fun p : InfraSite L × Fin 6 ↦ zeroFieldExtra_nb L p.1 p.2) ?_ ?_ ?_
  · intro p hp
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hp).2
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  · intro p hp q hq hpq
    exact h2 (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1)
      (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).1) hpq
  · intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    have hodd : zeroFieldExtra_nb L v j ∈ ((zeroField_evenSites L)ᶜ : Finset (InfraSite L)) := by
      rw [Finset.mem_compl, zeroFieldExtra_nb_mem_even L hev]
      exact not_not.2 hv
    obtain ⟨p, hp, hpy⟩ := h3 (Finset.mem_coe.2 hodd)
    exact ⟨p, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hp, j, hpy.symm⟩), hpy⟩

/-- The incidence pattern `4, 3, 4, 3, 4`, by residue. -/
theorem zeroFieldExtra_mult_values :
    zeroFieldExtra_mult 2 = 4 ∧ zeroFieldExtra_mult 4 = 3 ∧ zeroFieldExtra_mult 6 = 4 ∧
      zeroFieldExtra_mult 8 = 3 ∧ zeroFieldExtra_mult 10 = 4 ∧ zeroFieldExtra_mult 0 = 0 := by
  decide

end

end Ising3D
