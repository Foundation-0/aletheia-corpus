import Ising.Shared.LowTemperature.Expansion.Definitions
import Ising.Shared.Criticality.MagnetizationGerm.Contour

/-!
# The low-temperature obstruction, analytic endpoint: the contour gas of `Λ_L = [0, L)³`
(`LT-DUAL-PLAQUETTES`, `LT-CONTOUR-FILLING`, `LT-CONTOUR-GAS`)

A bond `(v, i)` (the bond `{v, v + e_i}`) stands for its dual unit plaquette. Inside the ambient
cube `[-(L + 2), L + 2]³`, the bonds touching `Λ_L` form the region `lowTA_R L`. A *contour* of
`Λ_L` is a set of such bonds which is connected in the proximity graph `peierlsGraph` (two
distinct bonds are adjacent when their base points differ by at most `1` in every coordinate, so
in particular plaquettes sharing a dual vertex are adjacent) and *plaquette-even*: every
elementary square contains an even number of its bonds, i.e. an even number of its dual
plaquettes meet at every dual edge.

* `lowTA_fill_exists` (filling): a plaquette-even set `F` of bonds touching `Λ_L` is the edge
  boundary of a set `T ⊆ Λ_L` of sites; `T` is obtained by integrating the parity of `F` along
  the rays in direction `0` from the plus spins outside (`lowTA_ray`).
* `lowTA_cut_injective`: a set `T ⊆ Λ_L` is determined by its edge boundary.
* `lowTA_cXi_eq` (contour gas): with arbitrary bond weights `φ`, the partition function of the
  gas of pairwise separated contours of `Λ_L` with activities `∏_{b ∈ γ} φ b` is
  `Σ_{T ⊆ Λ_L} ∏_{b ∈ ∂T} φ b`. The bijection sends `T` to the connected components of `∂T`;
  nested contours and self-intersections are covered since no shape condition is imposed.
-/

open Finset

namespace Ising3D

/-- The bonds touching the cube `Λ_L = [0, L)³`, as bonds of the ambient cube
`[-(L + 2), L + 2]³`. -/
def lowTA_R (L : ℕ) : Finset (Site × Fin 3) :=
  (bonds (cube (L + 2))).filter fun b ↦ b.1 ∈ lowT_cube L ∨ b.1 + unitVec b.2 ∈ lowT_cube L

open Classical in
/-- The activity of the contour gas of `Λ_L` with bond weights `φ`: the product of the weights
of the bonds of `γ` if `γ` is a plaquette-even set of bonds touching `Λ_L`, and `0` otherwise
(connectedness is imposed through `ottPolymer_trunc`). -/
noncomputable def lowTA_act (L : ℕ) (φ : Site × Fin 3 → ℂ) (γ : Finset (Site × Fin 3)) : ℂ :=
  if γ ⊆ lowTA_R L ∧ peierlsPlaqEven (cube (L + 2)) γ then ∏ b ∈ γ, φ b else 0

/-- The partition function of the contour gas of `Λ_L`: the sum over the families of pairwise
separated connected contours of the products of their activities. -/
noncomputable def lowTA_cXi (L : ℕ) (φ : Site × Fin 3 → ℂ) : ℂ :=
  ottPolymer_Xi peierlsGraph (ottPolymer_trunc peierlsGraph (lowTA_act L φ)) (lowTA_R L)

/-! ### Coordinates -/

/-- The coordinates of `v + e_d`. -/
theorem lowTA_add_unitVec_apply (v : Site) (d i : Fin 3) :
    (v + unitVec d) i = v i + if i = d then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

/-- Membership in `Λ_L = [0, L)³`. -/
theorem lowTA_mem_cube {L : ℕ} {v : Site} : v ∈ lowT_cube L ↔ ∀ i, 0 ≤ v i ∧ v i < L := by
  simp [lowT_cube, box, Fintype.mem_piFinset, Finset.mem_Ico]

/-- Membership in the centred cube `[-n, n]³`. -/
theorem lowTA_mem_centred {n : ℕ} {v : Site} : v ∈ cube n ↔ ∀ i, -(n : ℤ) ≤ v i ∧ v i ≤ n := by
  simp [cube, Fintype.mem_piFinset, Finset.mem_Icc]

/-- A bond with one end in `Λ_L` has its base point in `[-1, L)³`. -/
theorem lowTA_coord_of_touch {L : ℕ} {b : Site × Fin 3}
    (h : b.1 ∈ lowT_cube L ∨ b.1 + unitVec b.2 ∈ lowT_cube L) (i : Fin 3) :
    -1 ≤ b.1 i ∧ b.1 i < L := by
  rcases h with h | h
  · have := lowTA_mem_cube.1 h i
    omega
  · have := lowTA_mem_cube.1 h i
    rw [lowTA_add_unitVec_apply] at this
    split_ifs at this <;> omega

/-- Membership in `lowTA_R L`: the bonds with one end in `Λ_L`. -/
theorem lowTA_mem_R {L : ℕ} {b : Site × Fin 3} :
    b ∈ lowTA_R L ↔ b.1 ∈ lowT_cube L ∨ b.1 + unitVec b.2 ∈ lowT_cube L := by
  simp only [lowTA_R, Finset.mem_filter, mem_bonds_iff, and_iff_right_iff_imp]
  intro h
  have hc := lowTA_coord_of_touch h
  refine ⟨lowTA_mem_centred.2 fun i ↦ ?_, lowTA_mem_centred.2 fun i ↦ ?_⟩
  · have := hc i
    push_cast
    omega
  · have := hc i
    rw [lowTA_add_unitVec_apply]
    push_cast
    split_ifs <;> omega

/-- The bonds touching `Λ_L` are bonds of the ambient cube. -/
theorem lowTA_R_subset_bonds (L : ℕ) : lowTA_R L ⊆ bonds (cube (L + 2)) :=
  Finset.filter_subset _ _

/-- The edge boundary of `T ⊆ Λ_L` in the ambient cube consists of bonds touching `Λ_L`. -/
theorem lowTA_cut_subset_R {L : ℕ} {T : Finset Site} (hT : T ⊆ lowT_cube L) :
    peierlsCut (cube (L + 2)) T ⊆ lowTA_R L := by
  intro b hb
  obtain ⟨-, h⟩ := mem_peierlsCut.1 hb
  refine lowTA_mem_R.2 ?_
  by_cases hb1 : b.1 ∈ T
  · exact Or.inl (hT hb1)
  · exact Or.inr (hT (by tauto))

/-! ### Integration of the parity along rays -/

/-- `ZMod 2` bookkeeping for a plaquette. -/
theorem lowTA_zmod_four : ∀ a b c d : ZMod 2, a + b + c + d = 0 → d = a + b + c := by
  decide

/-- `ZMod 2` bookkeeping for a broken bond. -/
theorem lowTA_zmod_ne : ∀ a c : ZMod 2, (¬(a = 1 ↔ c = 1)) ↔ a + c = 1 := by
  decide

/-- `ZMod 2` bookkeeping: `a + c = d` gives `a = d + c`. -/
theorem lowTA_zmod_swap : ∀ a c d : ZMod 2, c + a = d → a = d + c := by
  decide

/-- An `if` with a false condition. -/
theorem lowTA_ite_neg {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := by
  simp [h]

/-- An `if` with a true condition. -/
theorem lowTA_ite_pos {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

/-- The parity of the number of bonds of `F` of direction `0` strictly before `v` on the line
through `v` in direction `0`. -/
noncomputable def lowTA_ray (F : Finset (Site × Fin 3)) (v : Site) : ZMod 2 :=
  ∑ b ∈ F, if b.2 = 0 ∧ b.1 1 = v 1 ∧ b.1 2 = v 2 ∧ b.1 0 < v 0 then 1 else 0

/-- A step in direction `0` adds the indicator of the crossed bond. -/
theorem lowTA_ray_add_zero (F : Finset (Site × Fin 3)) (v : Site) :
    lowTA_ray F (v + unitVec 0) = lowTA_ray F v + peierlsInd F (v, 0) := by
  have h0 : (v + unitVec 0) 0 = v 0 + 1 := by simp [unitVec]
  have h1 : (v + unitVec 0) 1 = v 1 := by simp [unitVec]
  have h2 : (v + unitVec 0) 2 = v 2 := by simp [unitVec]
  have hpt : ∀ b : Site × Fin 3,
      (if b.2 = 0 ∧ b.1 1 = v 1 ∧ b.1 2 = v 2 ∧ b.1 0 < v 0 + 1 then (1 : ZMod 2) else 0) =
        (if b.2 = 0 ∧ b.1 1 = v 1 ∧ b.1 2 = v 2 ∧ b.1 0 < v 0 then 1 else 0) +
          if b = (v, 0) then 1 else 0 := by
    rintro ⟨w, i⟩
    have hiff : (w, i) = (v, 0) ↔ i = 0 ∧ w 1 = v 1 ∧ w 2 = v 2 ∧ w 0 = v 0 := by
      constructor
      · intro h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp
      · rintro ⟨hi, hw1, hw2, hw0⟩
        refine Prod.ext (funext fun k ↦ ?_) hi
        fin_cases k
        · exact hw0
        · exact hw1
        · exact hw2
    simp only [hiff]
    by_cases h : i = 0 ∧ w 1 = v 1 ∧ w 2 = v 2
    · obtain ⟨hi, hw1, hw2⟩ := h
      simp only [hi, hw1, hw2, true_and]
      rcases lt_trichotomy (w 0) (v 0) with h | h | h
      · rw [lowTA_ite_pos (by omega), lowTA_ite_pos h, lowTA_ite_neg (by omega), add_zero]
      · rw [lowTA_ite_pos (by omega), lowTA_ite_neg (by omega), lowTA_ite_pos h, zero_add]
      · rw [lowTA_ite_neg (by omega), lowTA_ite_neg (by omega), lowTA_ite_neg (by omega), add_zero]
    · rw [lowTA_ite_neg fun h' ↦ h ⟨h'.1, h'.2.1, h'.2.2.1⟩,
        lowTA_ite_neg fun h' ↦ h ⟨h'.1, h'.2.1, h'.2.2.1⟩,
        lowTA_ite_neg fun h' ↦ h ⟨h'.1, h'.2.1, h'.2.2.1⟩, add_zero]
  rw [lowTA_ray, lowTA_ray, h0, h1, h2]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', peierlsInd]

/-- The bonds of the plaquette `(v; 0, j)` give the step rule in a transverse direction `j`:
`ray (v + e_j) + ray v = 1_F (v, j)`, provided every plaquette `(y; 0, j)` is even. -/
theorem lowTA_ray_add_transverse (F : Finset (Site × Fin 3)) {j : Fin 3} (hj : j ≠ 0)
    (hsq : ∀ y : Site, peierlsInd F (y, 0) + peierlsInd F (y, j) +
      peierlsInd F (y + unitVec j, 0) + peierlsInd F (y + unitVec 0, j) = 0) (v : Site) :
    lowTA_ray F (v + unitVec j) + lowTA_ray F v = peierlsInd F (v, j) := by
  set m : ℤ := -1 - ∑ b ∈ F, |b.1 0| with hm_def
  have hm : ∀ b ∈ F, m < b.1 0 := by
    intro b hb
    have h1 : |b.1 0| ≤ ∑ b ∈ F, |b.1 0| :=
      Finset.single_le_sum (f := fun b : Site × Fin 3 ↦ |b.1 0|) (fun _ _ ↦ abs_nonneg _) hb
    have h2 := neg_abs_le (b.1 0)
    omega
  have hj0 : ∀ w : Site, (w + unitVec j) 0 = w 0 := fun w ↦ by
    rw [lowTA_add_unitVec_apply]
    simp [Ne.symm hj]
  have hray0 : ∀ w : Site, w 0 ≤ m → lowTA_ray F w = 0 := by
    intro w hw
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have := hm b hb
    rw [lowTA_ite_neg]
    omega
  have base : ∀ w : Site, w 0 ≤ m →
      lowTA_ray F (w + unitVec j) + lowTA_ray F w = peierlsInd F (w, j) := by
    intro w hw
    rw [hray0 w hw, hray0 _ (by rw [hj0]; exact hw), peierlsInd_of_notMem fun h ↦ ?_]
    · simp
    · have := hm _ h
      simp only at this
      omega
  have step : ∀ n : ℕ, ∀ w : Site, w 0 = m + n →
      lowTA_ray F (w + unitVec j) + lowTA_ray F w = peierlsInd F (w, j) := by
    intro n
    induction n with
    | zero => exact fun w hw ↦ base w (by omega)
    | succ n ih =>
      intro w hw
      set w' := w - unitVec 0 with hw'
      have hw'0 : w' 0 = m + n := by
        rw [hw', Pi.sub_apply]
        simp [unitVec]
        push_cast at hw
        omega
      have e1 : w = w' + unitVec 0 := by rw [hw', sub_add_cancel]
      have e2 : w + unitVec j = (w' + unitVec j) + unitVec 0 := by rw [e1]; abel
      rw [e2, lowTA_ray_add_zero, e1, lowTA_ray_add_zero]
      have := ih w' hw'0
      have hs := lowTA_zmod_four _ _ _ _ (hsq w')
      rw [hs]
      linear_combination this
  by_cases hv : v 0 ≤ m
  · exact base v hv
  · exact step (v 0 - m).toNat v (by omega)

open Classical in
/-- The plaquettes `(y; 0, j)` of a plaquette-even set of bonds touching `Λ_L` are even, also
those not inside the ambient cube (they contain no bond touching `Λ_L`). -/
theorem lowTA_sq_of_plaqEven {L : ℕ} {F : Finset (Site × Fin 3)} (hF : F ⊆ lowTA_R L)
    (heven : peierlsPlaqEven (cube (L + 2)) F) {j : Fin 3} (hj : j ≠ 0) (y : Site) :
    peierlsInd F (y, 0) + peierlsInd F (y, j) + peierlsInd F (y + unitVec j, 0) +
      peierlsInd F (y + unitVec 0, j) = 0 := by
  by_cases hin : (y, 0) ∈ F ∨ (y, j) ∈ F ∨ (y + unitVec j, 0) ∈ F ∨ (y + unitVec 0, j) ∈ F
  · have hy : ∀ i, -2 ≤ y i ∧ y i < L := by
      intro i
      rcases hin with h | h | h | h
      · have := lowTA_coord_of_touch (lowTA_mem_R.1 (hF h)) i
        simp only at this
        omega
      · have := lowTA_coord_of_touch (lowTA_mem_R.1 (hF h)) i
        simp only at this
        omega
      · have := lowTA_coord_of_touch (lowTA_mem_R.1 (hF h)) i
        simp only [lowTA_add_unitVec_apply] at this
        split_ifs at this <;> omega
      · have := lowTA_coord_of_touch (lowTA_mem_R.1 (hF h)) i
        simp only [lowTA_add_unitVec_apply] at this
        split_ifs at this <;> omega
    have hc : ∀ (a b : ℤ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → y + (a • unitVec 0 + b • unitVec j) ∈
        cube (L + 2) := by
      intro a b ha1 ha2 hb1 hb2
      refine lowTA_mem_centred.2 fun i ↦ ?_
      have := hy i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitVec, Pi.single_apply]
      push_cast
      split_ifs <;> constructor <;> nlinarith
    have h00 := hc 0 0 le_rfl zero_le_one le_rfl zero_le_one
    have h10 := hc 1 0 zero_le_one le_rfl le_rfl zero_le_one
    have h01 := hc 0 1 le_rfl zero_le_one zero_le_one le_rfl
    have h11 := hc 1 1 zero_le_one le_rfl zero_le_one le_rfl
    simp only [zero_smul, one_smul, add_zero, zero_add] at h00 h10 h01 h11
    rw [← add_assoc] at h11
    exact heven y 0 j (Ne.symm hj) h00 h10 h01 h11
  · push Not at hin
    rw [peierlsInd_of_notMem hin.1, peierlsInd_of_notMem hin.2.1, peierlsInd_of_notMem hin.2.2.1,
      peierlsInd_of_notMem hin.2.2.2]
    simp

/-- Outside `Λ_L` the ray parity of a plaquette-even set of bonds touching `Λ_L` vanishes: the
rays outside the slab meet no bond, and beyond the cube the parity is constant along the
direction `1` until it leaves the slab. -/
theorem lowTA_ray_out {L : ℕ} {F : Finset (Site × Fin 3)} (hF : F ⊆ lowTA_R L)
    (heven : peierlsPlaqEven (cube (L + 2)) F) (v : Site) (hv : v ∉ lowT_cube L) :
    lowTA_ray F v = 0 := by
  -- rays outside the slab `0 ≤ y, z < L`
  have hslab : ∀ w : Site, ¬((0 ≤ w 1 ∧ w 1 < L) ∧ (0 ≤ w 2 ∧ w 2 < L)) →
      lowTA_ray F w = 0 := by
    intro w hw
    refine Finset.sum_eq_zero fun b hb ↦ lowTA_ite_neg ?_
    rintro ⟨hb0, hb1, hb2, -⟩
    have h1 := lowTA_coord_of_touch (lowTA_mem_R.1 (hF hb)) 1
    have h2 := lowTA_coord_of_touch (lowTA_mem_R.1 (hF hb)) 2
    rcases lowTA_mem_R.1 (hF hb) with h | h
    · have c1 := lowTA_mem_cube.1 h 1
      have c2 := lowTA_mem_cube.1 h 2
      exact hw ⟨by rw [← hb1]; exact c1, by rw [← hb2]; exact c2⟩
    · have c1 := lowTA_mem_cube.1 h 1
      have c2 := lowTA_mem_cube.1 h 2
      rw [hb0, lowTA_add_unitVec_apply] at c1 c2
      simp only [Fin.isValue, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        ↓reduceIte, add_zero] at c1 c2
      exact hw ⟨by rw [← hb1]; exact c1, by rw [← hb2]; exact c2⟩
  -- rays starting below the cube
  have hbelow : ∀ w : Site, w 0 < 0 → lowTA_ray F w = 0 := by
    intro w hw
    refine Finset.sum_eq_zero fun b hb ↦ lowTA_ite_neg ?_
    rintro ⟨hb0, -, -, hlt⟩
    rcases lowTA_mem_R.1 (hF hb) with h | h
    · have := lowTA_mem_cube.1 h 0
      omega
    · have := lowTA_mem_cube.1 h 0
      rw [hb0, lowTA_add_unitVec_apply] at this
      simp only [↓reduceIte] at this
      omega
  -- beyond the cube, move in direction `1`
  have hsq := lowTA_sq_of_plaqEven hF heven (j := 1) (by decide)
  have hbeyond : ∀ n : ℕ, ∀ w : Site, (L : ℤ) ≤ w 0 → ((L : ℤ) - w 1).toNat = n →
      lowTA_ray F w = 0 := by
    intro n
    induction n with
    | zero =>
      intro w hw0 hn
      exact hslab w fun h ↦ by omega
    | succ n ih =>
      intro w hw0 hn
      have hstep := lowTA_ray_add_transverse F (j := 1) (by decide) hsq w
      have hind : peierlsInd F (w, 1) = 0 := by
        refine peierlsInd_of_notMem fun h ↦ ?_
        rcases lowTA_mem_R.1 (hF h) with h' | h'
        · have := lowTA_mem_cube.1 h' 0
          simp only at this
          omega
        · have := lowTA_mem_cube.1 h' 0
          rw [lowTA_add_unitVec_apply] at this
          simp only [Fin.isValue, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte, add_zero] at this
          omega
      have h1 : (w + unitVec 1) 0 = w 0 := by
        rw [lowTA_add_unitVec_apply]
        simp
      have h2 : (w + unitVec 1) 1 = w 1 + 1 := by
        rw [lowTA_add_unitVec_apply]
        simp
      have hnext : lowTA_ray F (w + unitVec 1) = 0 := ih _ (by rw [h1]; exact hw0)
        (by rw [h2]; omega)
      rw [hnext, hind, zero_add] at hstep
      exact hstep
  by_cases hs : (0 ≤ v 1 ∧ v 1 < L) ∧ (0 ≤ v 2 ∧ v 2 < L)
  · have h0 : v 0 < 0 ∨ (L : ℤ) ≤ v 0 := by
      by_contra hc
      push Not at hc
      refine hv (lowTA_mem_cube.2 fun i ↦ ?_)
      fin_cases i
      · exact ⟨hc.1, hc.2⟩
      · exact hs.1
      · exact hs.2
    rcases h0 with h0 | h0
    · exact hbelow v h0
    · exact hbeyond _ v h0 rfl
  · exact hslab v hs

/-- The filling of a set of bonds: the sites of `Λ_L` with odd ray parity. -/
noncomputable def lowTA_fill (L : ℕ) (F : Finset (Site × Fin 3)) : Finset Site :=
  (lowT_cube L).filter fun v ↦ lowTA_ray F v = 1

/-- **Filling.** The edge boundary of the filling of a plaquette-even set of bonds touching
`Λ_L` is that set. -/
theorem lowTA_cut_fill {L : ℕ} {F : Finset (Site × Fin 3)} (hF : F ⊆ lowTA_R L)
    (heven : peierlsPlaqEven (cube (L + 2)) F) :
    peierlsCut (cube (L + 2)) (lowTA_fill L F) = F := by
  have hmem : ∀ v : Site, v ∈ lowTA_fill L F ↔ lowTA_ray F v = 1 := by
    intro v
    simp only [lowTA_fill, Finset.mem_filter, and_iff_right_iff_imp]
    intro h
    by_contra hv
    rw [lowTA_ray_out hF heven v hv] at h
    exact zero_ne_one h
  have hkey : ∀ (v : Site) (i : Fin 3), lowTA_ray F (v + unitVec i) + lowTA_ray F v =
      peierlsInd F (v, i) := by
    intro v i
    by_cases hi : i = 0
    · subst hi
      rw [lowTA_ray_add_zero]
      generalize lowTA_ray F v = a
      generalize peierlsInd F (v, 0) = c
      revert a c
      decide
    · exact lowTA_ray_add_transverse F hi (lowTA_sq_of_plaqEven hF heven hi) v
  ext ⟨v, i⟩
  have hk : lowTA_ray F v + lowTA_ray F (v + unitVec i) = peierlsInd F (v, i) := by
    rw [add_comm]
    exact hkey v i
  rw [mem_peierlsCut, hmem, hmem, lowTA_zmod_ne]
  simp only
  rw [hk, peierlsInd_eq_one]
  constructor
  · exact fun h ↦ h.2
  · exact fun h ↦ ⟨lowTA_R_subset_bonds L (hF h), h⟩

/-- **Filling.** A plaquette-even set of bonds touching `Λ_L` is the edge boundary of a set of
sites of `Λ_L`. -/
theorem lowTA_fill_exists (L : ℕ) (F : Finset (Site × Fin 3)) (hF : F ⊆ lowTA_R L)
    (heven : peierlsPlaqEven (cube (L + 2)) F) :
    ∃ T ⊆ lowT_cube L, peierlsCut (cube (L + 2)) T = F :=
  ⟨lowTA_fill L F, Finset.filter_subset _ _, lowTA_cut_fill hF heven⟩

/-- **Uniqueness of the filling.** A set of sites of `Λ_L` is determined by its edge
boundary. -/
theorem lowTA_cut_injective {L : ℕ} {T T' : Finset Site} (hT : T ⊆ lowT_cube L)
    (hT' : T' ⊆ lowT_cube L)
    (h : peierlsCut (cube (L + 2)) T = peierlsCut (cube (L + 2)) T') : T = T' := by
  have hempty : peierlsCut (cube (L + 2)) (symmDiff T T') = ∅ := by
    rw [peierlsCut_symmDiff, h, symmDiff_self, Finset.bot_eq_empty]
  have hD : symmDiff T T' = ∅ := by
    by_contra hne
    obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (symmDiff T T') (fun w ↦ w 0)
      (Finset.ne_empty_iff_nonempty.1 hne)
    have hvL : v ∈ lowT_cube L := by
      rcases Finset.mem_symmDiff.1 hv with h' | h'
      · exact hT h'.1
      · exact hT' h'.1
    have hnot : v + unitVec 0 ∉ symmDiff T T' := by
      intro h'
      have := hmax _ h'
      rw [lowTA_add_unitVec_apply] at this
      simp at this
    have hb : (v, (0 : Fin 3)) ∈ peierlsCut (cube (L + 2)) (symmDiff T T') := by
      refine mem_peierlsCut.2 ⟨lowTA_R_subset_bonds L (lowTA_mem_R.2 (Or.inl hvL)), ?_⟩
      simp only
      tauto
    rw [hempty] at hb
    exact Finset.notMem_empty _ hb
  rw [← Finset.bot_eq_empty, symmDiff_eq_bot] at hD
  exact hD

/-! ### The contour gas -/

/-- **Every contour family comes from a configuration.** A family of pairwise separated,
connected, plaquette-even sets of bonds touching `Λ_L` is the family of the connected
components of the edge boundary of some `T ⊆ Λ_L`. -/
theorem lowTA_exists_config {L : ℕ} {F : Finset (Finset (Site × Fin 3))}
    (hF : F ∈ ottPolymer_fam peierlsGraph (lowTA_R L))
    (hconn : ∀ γ ∈ F, (peierlsGraph.induce (γ : Set (Site × Fin 3))).Connected)
    (heven : ∀ γ ∈ F, peierlsPlaqEven (cube (L + 2)) γ) :
    ∃ T ⊆ lowT_cube L, magGermComps peierlsGraph (peierlsCut (cube (L + 2)) T) = F := by
  obtain ⟨hF1, hF2⟩ := ottPolymer_mem_fam.1 hF
  have hsubR : (F.biUnion fun γ ↦ γ) ⊆ lowTA_R L :=
    Finset.biUnion_subset.2 fun γ hγ ↦ (hF1 γ hγ).1
  obtain ⟨T, hT, hcut⟩ := lowTA_fill_exists L _ hsubR (magGerm_plaqEven_biUnion heven hF2)
  exact ⟨T, hT, by rw [hcut, magGermComps_biUnion_of_sep hconn hF2]⟩

/-- The weight of the contour family of a configuration is the product of the bond weights
over the broken bonds. -/
theorem lowTA_prod_comps_cut (L : ℕ) (φ : Site × Fin 3 → ℂ) {T : Finset Site}
    (hT : T ⊆ lowT_cube L) :
    ∏ γ ∈ magGermComps peierlsGraph (peierlsCut (cube (L + 2)) T),
        ottPolymer_trunc peierlsGraph (lowTA_act L φ) γ =
      ∏ b ∈ peierlsCut (cube (L + 2)) T, φ b := by
  rw [← magGermComps_prod peierlsGraph (peierlsCut (cube (L + 2)) T) φ]
  refine Finset.prod_congr rfl fun γ hγ ↦ ?_
  obtain ⟨hsub, hconn, hclosed⟩ := magGerm_mem_comps.1 hγ
  have hcond : γ ⊆ lowTA_R L ∧ peierlsPlaqEven (cube (L + 2)) γ :=
    ⟨hsub.trans (lowTA_cut_subset_R hT),
      peierlsPlaqEven_of_closed (peierlsPlaqEven_cut _ T) hsub hclosed⟩
  rw [ottPolymer_trunc_of_connected hconn, lowTA_act]
  simp only [hcond, and_self, ↓reduceIte]

/-- **Contour representation.** The partition function of the contour gas of `Λ_L` with bond
weights `φ` is the sum over the sets `T ⊆ Λ_L` of minus spins of the products of the weights of
the broken bonds. -/
theorem lowTA_cXi_eq (L : ℕ) (φ : Site × Fin 3 → ℂ) :
    lowTA_cXi L φ = ∑ T ∈ (lowT_cube L).powerset, ∏ b ∈ peierlsCut (cube (L + 2)) T, φ b := by
  rw [lowTA_cXi, ottPolymer_Xi]
  symm
  refine Finset.sum_bij_ne_zero
    (fun T _ _ ↦ magGermComps peierlsGraph (peierlsCut (cube (L + 2)) T)) ?_ ?_ ?_ ?_
  · intro T hT _
    exact magGermComps_mem_fam (lowTA_cut_subset_R (Finset.mem_powerset.1 hT))
  · intro T hT _ T' hT' _ h
    have h' := congrArg (fun F : Finset (Finset (Site × Fin 3)) ↦ F.biUnion fun γ ↦ γ) h
    simp only [magGermComps_biUnion] at h'
    exact lowTA_cut_injective (Finset.mem_powerset.1 hT) (Finset.mem_powerset.1 hT') h'
  · intro F hF hne
    have hγ : ∀ γ ∈ F, ottPolymer_trunc peierlsGraph (lowTA_act L φ) γ ≠ 0 :=
      fun γ hγ h ↦ hne (Finset.prod_eq_zero hγ h)
    have hconn : ∀ γ ∈ F, (peierlsGraph.induce (γ : Set (Site × Fin 3))).Connected :=
      fun γ hγF ↦ by_contra fun hc ↦ hγ γ hγF (ottPolymer_trunc_of_not_connected hc)
    have heven : ∀ γ ∈ F, peierlsPlaqEven (cube (L + 2)) γ := by
      intro γ hγF
      by_contra hc
      refine hγ γ hγF ?_
      rw [ottPolymer_trunc_of_connected (hconn γ hγF), lowTA_act]
      simp only [hc, and_false, ↓reduceIte]
    obtain ⟨T, hT, hTF⟩ := lowTA_exists_config hF hconn heven
    refine ⟨T, Finset.mem_powerset.2 hT, ?_, hTF⟩
    rw [← lowTA_prod_comps_cut L φ hT, hTF]
    exact hne
  · intro T hT _
    exact (lowTA_prod_comps_cut L φ (Finset.mem_powerset.1 hT)).symm

end Ising3D
