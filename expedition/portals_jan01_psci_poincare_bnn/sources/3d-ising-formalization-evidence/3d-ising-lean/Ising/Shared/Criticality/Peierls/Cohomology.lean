import Ising.Shared.Criticality.Peierls.Cut

/-!
# Peierls argument, part 2: plaquette-even bond sets of a cube are edge boundaries

A bond set `F` is *plaquette-even* in `Λ` (`peierlsPlaqEven`) if every elementary square of `Λ`
has an even number of its four bonds in `F`. Edge boundaries are plaquette-even
(`peierlsPlaqEven_cut`); conversely, in a centred cube every plaquette-even bond set is an edge
boundary (`peierls_exists_cut_of_plaqEven`), i.e. `H¹(cube; ℤ/2) = 0`.

The set `A` is `{φ = 1}` for the potential `φ(y)`, the parity of the number of `F`-bonds on the
canonical path from the corner of the cube to `y` (first along the coordinate `0`, then `1`, then
`2`). That `φ` changes across a bond exactly when the bond is in `F` follows by telescoping the
plaquette parities along at most two ladders of plaquettes (`peierls_ladder`).
-/

namespace Ising3D

/-- The indicator of a bond set, modulo `2`. -/
def peierlsInd (F : Finset (Site × Fin 3)) (b : Site × Fin 3) : ZMod 2 := if b ∈ F then 1 else 0

/-- The indicator is `1` exactly on the bond set. -/
theorem peierlsInd_eq_one {F : Finset (Site × Fin 3)} {b : Site × Fin 3} :
    peierlsInd F b = 1 ↔ b ∈ F := by
  by_cases h : b ∈ F <;> simp [peierlsInd, h]

/-- The indicator vanishes off the bond set. -/
theorem peierlsInd_of_notMem {F : Finset (Site × Fin 3)} {b : Site × Fin 3} (h : b ∉ F) :
    peierlsInd F b = 0 := by
  simp [peierlsInd, h]

/-- A bond set is plaquette-even in `Λ` if every elementary square with its four corners in `Λ`
contains an even number of its bonds. -/
def peierlsPlaqEven (Λ : Finset Site) (F : Finset (Site × Fin 3)) : Prop :=
  ∀ (y : Site) (d d' : Fin 3), d ≠ d' → y ∈ Λ → y + unitVec d ∈ Λ → y + unitVec d' ∈ Λ →
    y + unitVec d + unitVec d' ∈ Λ →
    peierlsInd F (y, d) + peierlsInd F (y, d') + peierlsInd F (y + unitVec d', d) +
      peierlsInd F (y + unitVec d, d') = 0

/-- `2 = 0` in `ZMod 2`. -/
theorem peierls_two_eq_zero : (2 : ZMod 2) = 0 := rfl

/-- Edge boundaries are plaquette-even. -/
theorem peierlsPlaqEven_cut (Λ S : Finset Site) : peierlsPlaqEven Λ (peierlsCut Λ S) := by
  intro y d d' _ h0 h1 h2 h3
  have key : ∀ b ∈ bonds Λ, peierlsInd (peierlsCut Λ S) b =
      (if b.1 ∈ S then (1 : ZMod 2) else 0) + if b.1 + unitVec b.2 ∈ S then 1 else 0 := by
    intro b hb
    by_cases c1 : b.1 ∈ S <;> by_cases c2 : b.1 + unitVec b.2 ∈ S <;>
      simp [peierlsInd, mem_peierlsCut, hb, c1, c2, peierls_two_eq_zero, one_add_one_eq_two]
  have h3' : y + unitVec d' + unitVec d ∈ Λ := by rwa [add_right_comm]
  rw [key (y, d) (mem_bonds_iff.2 ⟨h0, h1⟩), key (y, d') (mem_bonds_iff.2 ⟨h0, h2⟩),
    key (y + unitVec d', d) (mem_bonds_iff.2 ⟨h2, h3'⟩),
    key (y + unitVec d, d') (mem_bonds_iff.2 ⟨h1, h3⟩)]
  simp only [add_right_comm y (unitVec d') (unitVec d)]
  linear_combination ((if y ∈ S then (1 : ZMod 2) else 0) +
    (if y + unitVec d ∈ S then (1 : ZMod 2) else 0) +
    (if y + unitVec d' ∈ S then (1 : ZMod 2) else 0) +
    (if y + unitVec d + unitVec d' ∈ S then (1 : ZMod 2) else 0)) * peierls_two_eq_zero

/-- **Ladder lemma.** Along a ladder of even plaquettes with rungs `g 0, …, g m` and rails
`f`, `f'`, the two rails have the same parity up to the first and the last rung. -/
theorem peierls_ladder (f f' g : ℕ → ZMod 2) (m : ℕ)
    (h : ∀ t < m, g t + f t + g (t + 1) + f' t = 0) :
    ∑ t ∈ Finset.range m, f t + ∑ t ∈ Finset.range m, f' t = g 0 + g m := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact (CharTwo.add_self_eq_zero (g 0)).symm
  | succ m ih =>
    have ih' := ih fun t ht ↦ h t (Nat.lt_succ_of_lt ht)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linear_combination ih' + h m (Nat.lt_succ_self m) - g (m + 1) * peierls_two_eq_zero

/-- The site of the centred cube of radius `n` with offsets `a, b, c` from the corner
`(-n, -n, -n)`. -/
def peierlsPt (n a b c : ℕ) : Site := ![(a : ℤ) - n, (b : ℤ) - n, (c : ℤ) - n]

/-- Membership of an offset site in the cube. -/
theorem peierlsPt_mem_cube {n a b c : ℕ} :
    peierlsPt n a b c ∈ cube n ↔ a ≤ 2 * n ∧ b ≤ 2 * n ∧ c ≤ 2 * n := by
  simp only [cube, Fintype.mem_piFinset, Fin.forall_fin_succ, peierlsPt, Finset.mem_Icc]
  simp
  omega

/-- A step in direction `0` raises the first offset. -/
theorem peierlsPt_add_unitVec_zero (n a b c : ℕ) :
    peierlsPt n a b c + unitVec 0 = peierlsPt n (a + 1) b c := by
  ext i
  fin_cases i <;> simp [peierlsPt, unitVec]
  ring

/-- A step in direction `1` raises the second offset. -/
theorem peierlsPt_add_unitVec_one (n a b c : ℕ) :
    peierlsPt n a b c + unitVec 1 = peierlsPt n a (b + 1) c := by
  ext i
  fin_cases i <;> simp [peierlsPt, unitVec]
  ring

/-- A step in direction `2` raises the third offset. -/
theorem peierlsPt_add_unitVec_two (n a b c : ℕ) :
    peierlsPt n a b c + unitVec 2 = peierlsPt n a b (c + 1) := by
  ext i
  fin_cases i <;> simp [peierlsPt, unitVec]
  ring

/-- Every site of the cube is an offset site. -/
theorem exists_eq_peierlsPt {n : ℕ} {y : Site} (hy : y ∈ cube n) :
    ∃ a b c : ℕ, y = peierlsPt n a b c := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hy
  refine ⟨(y 0 + n).toNat, (y 1 + n).toNat, (y 2 + n).toNat, ?_⟩
  ext i
  fin_cases i <;> simp [peierlsPt]
  · have := hy 0
    omega
  · have := hy 1
    omega
  · have := hy 2
    omega

/-- The potential of a bond set `F` at the offset site `(a, b, c)`: the parity of the number of
`F`-bonds on the canonical path from the corner, along the coordinates `0`, `1`, `2` in turn. -/
def peierlsPot (n : ℕ) (F : Finset (Site × Fin 3)) (a b c : ℕ) : ZMod 2 :=
  ∑ t ∈ Finset.range a, peierlsInd F (peierlsPt n t 0 0, 0) +
    ∑ t ∈ Finset.range b, peierlsInd F (peierlsPt n a t 0, 1) +
    ∑ t ∈ Finset.range c, peierlsInd F (peierlsPt n a b t, 2)

/-- The potential changes across a bond of direction `2` exactly when the bond is in `F`. -/
theorem peierlsPot_succ_two (n : ℕ) (F : Finset (Site × Fin 3)) (a b c : ℕ) :
    peierlsPot n F a b (c + 1) = peierlsPot n F a b c + peierlsInd F (peierlsPt n a b c, 2) := by
  simp only [peierlsPot, Finset.sum_range_succ]
  ring

/-- The potential changes across a bond of direction `1` exactly when the bond is in `F`. -/
theorem peierlsPot_succ_one {n : ℕ} {F : Finset (Site × Fin 3)}
    (hF : peierlsPlaqEven (cube n) F) {a b c : ℕ} (ha : a ≤ 2 * n) (hb : b + 1 ≤ 2 * n)
    (hc : c ≤ 2 * n) :
    peierlsPot n F a (b + 1) c = peierlsPot n F a b c + peierlsInd F (peierlsPt n a b c, 1) := by
  have hl := peierls_ladder (fun t ↦ peierlsInd F (peierlsPt n a b t, 2))
    (fun t ↦ peierlsInd F (peierlsPt n a (b + 1) t, 2))
    (fun t ↦ peierlsInd F (peierlsPt n a b t, 1)) c (fun t ht ↦ by
      have h := hF (peierlsPt n a b t) 1 2 (by decide)
        (peierlsPt_mem_cube.2 ⟨ha, by omega, by omega⟩)
        (by rw [peierlsPt_add_unitVec_one]; exact peierlsPt_mem_cube.2 ⟨ha, hb, by omega⟩)
        (by rw [peierlsPt_add_unitVec_two]; exact peierlsPt_mem_cube.2 ⟨ha, by omega, by omega⟩)
        (by
          rw [peierlsPt_add_unitVec_one, peierlsPt_add_unitVec_two]
          exact peierlsPt_mem_cube.2 ⟨ha, hb, by omega⟩)
      rw [peierlsPt_add_unitVec_one, peierlsPt_add_unitVec_two] at h
      exact h)
  simp only [peierlsPot, Finset.sum_range_succ]
  linear_combination hl + (peierlsInd F (peierlsPt n a b 0, 1) -
    ∑ t ∈ Finset.range c, peierlsInd F (peierlsPt n a b t, 2)) * peierls_two_eq_zero

/-- The potential changes across a bond of direction `0` exactly when the bond is in `F`. -/
theorem peierlsPot_succ_zero {n : ℕ} {F : Finset (Site × Fin 3)}
    (hF : peierlsPlaqEven (cube n) F) {a b c : ℕ} (ha : a + 1 ≤ 2 * n) (hb : b ≤ 2 * n)
    (hc : c ≤ 2 * n) :
    peierlsPot n F (a + 1) b c = peierlsPot n F a b c + peierlsInd F (peierlsPt n a b c, 0) := by
  have hl1 := peierls_ladder (fun t ↦ peierlsInd F (peierlsPt n a t 0, 1))
    (fun t ↦ peierlsInd F (peierlsPt n (a + 1) t 0, 1))
    (fun t ↦ peierlsInd F (peierlsPt n a t 0, 0)) b (fun t ht ↦ by
      have h := hF (peierlsPt n a t 0) 0 1 (by decide)
        (peierlsPt_mem_cube.2 ⟨by omega, by omega, by omega⟩)
        (by
          rw [peierlsPt_add_unitVec_zero]
          exact peierlsPt_mem_cube.2 ⟨ha, by omega, by omega⟩)
        (by
          rw [peierlsPt_add_unitVec_one]
          exact peierlsPt_mem_cube.2 ⟨by omega, by omega, by omega⟩)
        (by
          rw [peierlsPt_add_unitVec_zero, peierlsPt_add_unitVec_one]
          exact peierlsPt_mem_cube.2 ⟨ha, by omega, by omega⟩)
      rw [peierlsPt_add_unitVec_zero, peierlsPt_add_unitVec_one] at h
      exact h)
  have hl2 := peierls_ladder (fun t ↦ peierlsInd F (peierlsPt n a b t, 2))
    (fun t ↦ peierlsInd F (peierlsPt n (a + 1) b t, 2))
    (fun t ↦ peierlsInd F (peierlsPt n a b t, 0)) c (fun t ht ↦ by
      have h := hF (peierlsPt n a b t) 0 2 (by decide)
        (peierlsPt_mem_cube.2 ⟨by omega, hb, by omega⟩)
        (by
          rw [peierlsPt_add_unitVec_zero]
          exact peierlsPt_mem_cube.2 ⟨ha, hb, by omega⟩)
        (by
          rw [peierlsPt_add_unitVec_two]
          exact peierlsPt_mem_cube.2 ⟨by omega, hb, by omega⟩)
        (by
          rw [peierlsPt_add_unitVec_zero, peierlsPt_add_unitVec_two]
          exact peierlsPt_mem_cube.2 ⟨ha, hb, by omega⟩)
      rw [peierlsPt_add_unitVec_zero, peierlsPt_add_unitVec_two] at h
      exact h)
  simp only [peierlsPot, Finset.sum_range_succ]
  linear_combination hl1 + hl2 + (peierlsInd F (peierlsPt n a 0 0, 0) +
    peierlsInd F (peierlsPt n a b 0, 0) -
    ∑ t ∈ Finset.range b, peierlsInd F (peierlsPt n a t 0, 1) -
    ∑ t ∈ Finset.range c, peierlsInd F (peierlsPt n a b t, 2)) * peierls_two_eq_zero

/-- The potential changes across a bond of the cube exactly when the bond is in `F`. -/
theorem peierlsPot_step {n : ℕ} {F : Finset (Site × Fin 3)} (hF : peierlsPlaqEven (cube n) F)
    {a b c : ℕ} (d : Fin 3) (h1 : peierlsPt n a b c ∈ cube n)
    (h2 : peierlsPt n a b c + unitVec d ∈ cube n) :
    ∃ a' b' c' : ℕ, peierlsPt n a b c + unitVec d = peierlsPt n a' b' c' ∧
      peierlsPot n F a' b' c' = peierlsPot n F a b c + peierlsInd F (peierlsPt n a b c, d) := by
  obtain ⟨ha, hb, hc⟩ := peierlsPt_mem_cube.1 h1
  fin_cases d
  · rw [Fin.zero_eta, peierlsPt_add_unitVec_zero] at h2 ⊢
    exact ⟨a + 1, b, c, rfl, peierlsPot_succ_zero hF (peierlsPt_mem_cube.1 h2).1 hb hc⟩
  · rw [Fin.mk_one, peierlsPt_add_unitVec_one] at h2 ⊢
    exact ⟨a, b + 1, c, rfl, peierlsPot_succ_one hF ha (peierlsPt_mem_cube.1 h2).2.1 hc⟩
  · have e : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    rw [e, peierlsPt_add_unitVec_two] at h2 ⊢
    exact ⟨a, b, c + 1, rfl, peierlsPot_succ_two n F a b c⟩

/-- The offsets of an offset site. -/
theorem peierlsPt_toNat (n a b c : ℕ) :
    ((peierlsPt n a b c 0 + n).toNat, (peierlsPt n a b c 1 + n).toNat,
      (peierlsPt n a b c 2 + n).toNat) = (a, b, c) := by
  simp [peierlsPt]

/-- **`H¹(cube; ℤ/2) = 0`.** In a centred cube, every plaquette-even set of bonds is the edge
boundary of a set of sites. -/
theorem peierls_exists_cut_of_plaqEven (n : ℕ) (F : Finset (Site × Fin 3))
    (hF : F ⊆ bonds (cube n)) (heven : peierlsPlaqEven (cube n) F) :
    ∃ A ⊆ cube n, peierlsCut (cube n) A = F := by
  set φ : Site → ZMod 2 := fun y ↦
    peierlsPot n F (y 0 + n).toNat (y 1 + n).toNat (y 2 + n).toNat with hφ
  have hφP : ∀ a b c : ℕ, φ (peierlsPt n a b c) = peierlsPot n F a b c := by
    intro a b c
    have h := peierlsPt_toNat n a b c
    simp only [Prod.mk.injEq] at h
    simp only [hφ, h.1, h.2.1, h.2.2]
  have hstep : ∀ b ∈ bonds (cube n), φ (b.1 + unitVec b.2) = φ b.1 + peierlsInd F b := by
    rintro ⟨y, d⟩ hb
    obtain ⟨hy, hyd⟩ := mem_bonds_iff.1 hb
    obtain ⟨a, b, c, rfl⟩ := exists_eq_peierlsPt hy
    obtain ⟨a', b', c', he, hpot⟩ := peierlsPot_step heven d hy hyd
    simp only
    rw [he, hφP, hφP, hpot]
  have hz : ∀ u i : ZMod 2, ¬ (u = 1 ↔ u + i = 1) ↔ i = 1 := by decide
  refine ⟨(cube n).filter fun y ↦ φ y = 1, Finset.filter_subset _ _, ?_⟩
  ext b
  rw [mem_peierlsCut]
  by_cases hb : b ∈ bonds (cube n)
  · obtain ⟨h1, h2⟩ := mem_bonds_iff.1 hb
    simp only [hb, true_and, Finset.mem_filter, h1, h2, hstep b hb, hz, peierlsInd_eq_one]
  · exact ⟨fun h ↦ absurd h.1 hb, fun h ↦ absurd (hF h) hb⟩

end Ising3D
