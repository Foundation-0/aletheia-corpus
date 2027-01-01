import Ising.Shared.Strips.LeadingCoefficients.Eval

/-!
# One hop of the hop operator as a hard-core move, and the expansion over hard-core paths

Let `P` be a finite subset of `ℤ²` and `Ω = P.map hopLead_lift` the corresponding planar set of
sites, with all its bonds.

* `hopLead_moveBond m`: the bond along which the move `m = (p, d)` goes.
* `hopLead_sum_hop`: a sum over the pairs (`2r`-subset `S` of `Ω`, bond `b` of `Ω` with ends
  `S Δ T`), `T` the lift of a `2r`-subset `A` of `P`, is a sum over the allowed moves from `A`
  whose target lies in `P`; this is one application of the hop operator `bondHop`.
* `hopLead_dirEval_bondLeadVec`: the specialisation of `(H^n A)_T` is the sum over the
  hard-core paths of length `n` from `A` that stay inside `P`, of `t^{#vertical moves}` times
  the tree amplitudes of the final state.
* `hopLead_bondDirLead_eq_sum_paths` (step B1): `bondDirLead Ω r z n (4r - 2 + n) K` is the sum
  over the `2r`-subsets `A` of `P` and the hard-core paths `ms` of length `n` from `A` inside
  `P` of the coefficient of `t^K` in `hopLead_pathPoly z A ms`.
-/

open Finset

namespace Ising3D

/-! ### Moves and bonds -/

/-- The lift of the `east` vector is the unit vector of direction `1`. -/
theorem hopLead_lift_east : hopLead_lift (hopDirVec .east) = unitVec 1 := by
  ext i
  fin_cases i <;> rfl

/-- The lift of the `north` vector is the unit vector of direction `2`. -/
theorem hopLead_lift_north : hopLead_lift (hopDirVec .north) = unitVec 2 := by
  ext i
  fin_cases i <;> rfl

/-- The lift of the `west` vector is minus the unit vector of direction `1`. -/
theorem hopLead_lift_west : hopLead_lift (hopDirVec .west) + unitVec 1 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- The lift of the `south` vector is minus the unit vector of direction `2`. -/
theorem hopLead_lift_south : hopLead_lift (hopDirVec .south) + unitVec 2 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- The lift of the `east` neighbour. -/
theorem hopLead_lift_add_east (p : ℤ × ℤ) :
    hopLead_lift p + unitVec 1 = hopLead_lift (p + hopDirVec .east) := by
  rw [hopLead_lift_add, hopLead_lift_east]

/-- The lift of the `north` neighbour. -/
theorem hopLead_lift_add_north (p : ℤ × ℤ) :
    hopLead_lift p + unitVec 2 = hopLead_lift (p + hopDirVec .north) := by
  rw [hopLead_lift_add, hopLead_lift_north]

/-- The `east` neighbour of the `west` neighbour. -/
theorem hopLead_lift_west_add (p : ℤ × ℤ) :
    hopLead_lift (p + hopDirVec .west) + unitVec 1 = hopLead_lift p := by
  rw [hopLead_lift_add, add_assoc, hopLead_lift_west, add_zero]

/-- The `north` neighbour of the `south` neighbour. -/
theorem hopLead_lift_south_add (p : ℤ × ℤ) :
    hopLead_lift (p + hopDirVec .south) + unitVec 2 = hopLead_lift p := by
  rw [hopLead_lift_add, add_assoc, hopLead_lift_south, add_zero]

/-- The four hop vectors are distinct. -/
theorem hopLead_dirVec_injective : Function.Injective hopDirVec := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The bond along which the move `m = (p, d)` goes: its ends are the lifts of `p` and of
`p + hopDirVec d`; `east`/`west` moves go along bonds of direction `1`, `north`/`south` moves
along bonds of direction `2`. -/
def hopLead_moveBond (m : (ℤ × ℤ) × HopDir) : Bond :=
  match m.2 with
  | .east => (hopLead_lift m.1, 1)
  | .west => (hopLead_lift (m.1 + hopDirVec .west), 1)
  | .north => (hopLead_lift m.1, 2)
  | .south => (hopLead_lift (m.1 + hopDirVec .south), 2)

/-- The ends of the bond of a move. -/
theorem hopLead_oddSites_moveBond (m : (ℤ × ℤ) × HopDir) :
    oddSites {hopLead_moveBond m} =
      {hopLead_lift m.1, hopLead_lift (m.1 + hopDirVec m.2)} := by
  obtain ⟨p, d⟩ := m
  rw [oddSites_singleton_eq]
  cases d
  · show ({hopLead_lift p, hopLead_lift p + unitVec 1} : Finset Site) = _
    rw [hopLead_lift_add_east]
  · show ({hopLead_lift (p + hopDirVec .west),
      hopLead_lift (p + hopDirVec .west) + unitVec 1} : Finset Site) = _
    rw [hopLead_lift_west_add, Finset.pair_comm]
  · show ({hopLead_lift p, hopLead_lift p + unitVec 2} : Finset Site) = _
    rw [hopLead_lift_add_north]
  · show ({hopLead_lift (p + hopDirVec .south),
      hopLead_lift (p + hopDirVec .south) + unitVec 2} : Finset Site) = _
    rw [hopLead_lift_south_add, Finset.pair_comm]

/-- The bond of a move has direction `2` iff the move is vertical. -/
theorem hopLead_moveBond_snd_eq_two (m : (ℤ × ℤ) × HopDir) :
    (hopLead_moveBond m).2 = 2 ↔ hopDirVert m.2 = true := by
  obtain ⟨p, d⟩ := m
  cases d <;> simp [hopLead_moveBond, hopDirVert]

/-- Lifting commutes with symmetric differences. -/
theorem hopLead_map_symmDiff (X Y : Finset (ℤ × ℤ)) :
    symmDiff (X.map hopLead_lift) (Y.map hopLead_lift) = (symmDiff X Y).map hopLead_lift := by
  rw [Finset.map_eq_image, Finset.map_eq_image, Finset.map_eq_image,
    Finset.image_symmDiff _ _ hopLead_lift.injective]

/-- An allowed move changes the state by the two ends of its bond. -/
theorem hopLead_step_symmDiff {A : Finset (ℤ × ℤ)} {m : (ℤ × ℤ) × HopDir} (hp : m.1 ∈ A)
    (hq : m.1 + hopDirVec m.2 ∉ A) :
    symmDiff (hopHardStep A m) A = {m.1, m.1 + hopDirVec m.2} := by
  have hne : m.1 + hopDirVec m.2 ≠ m.1 := fun h ↦ hq (by rw [h]; exact hp)
  ext x
  simp only [hopHardStep, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase,
    Finset.mem_singleton]
  by_cases hx : x = m.1
  · subst hx
    simp [hp, hne.symm]
  · by_cases hx' : x = m.1 + hopDirVec m.2
    · subst hx'
      simp [hq]
    · simp [hx, hx']

/-- The lifted state after an allowed move differs from the lifted state before it by the ends
of the bond of the move. -/
theorem hopLead_map_step_symmDiff {A : Finset (ℤ × ℤ)} {m : (ℤ × ℤ) × HopDir} (hp : m.1 ∈ A)
    (hq : m.1 + hopDirVec m.2 ∉ A) :
    symmDiff ((hopHardStep A m).map hopLead_lift) (A.map hopLead_lift) =
      oddSites {hopLead_moveBond m} := by
  rw [hopLead_map_symmDiff, hopLead_step_symmDiff hp hq, hopLead_oddSites_moveBond,
    Finset.map_insert, Finset.map_singleton]

/-- The state after an allowed move with target in `P` is a subset of `P` of the same size. -/
theorem hopLead_step_mem_powersetCard {P A : Finset (ℤ × ℤ)} {k : ℕ}
    (hA : A ∈ P.powersetCard k) {m : (ℤ × ℤ) × HopDir} (hm : m ∈ hopHardMoves A)
    (hP : m.1 + hopDirVec m.2 ∈ P) : hopHardStep A m ∈ P.powersetCard k := by
  obtain ⟨hAP, hcard⟩ := Finset.mem_powersetCard.mp hA
  obtain ⟨hp, hq⟩ := hopLead_mem_moves.mp hm
  refine Finset.mem_powersetCard.mpr ⟨?_, (hopLead_card_step hp hq).trans hcard⟩
  exact Finset.insert_subset hP ((Finset.erase_subset _ _).trans hAP)

/-- A bond of the planar set `P.map hopLead_lift` with exactly one end in the lift of `A`
is the bond of an allowed move from `A` with target in `P`. -/
theorem hopLead_exists_move {P A : Finset (ℤ × ℤ)} {b : Bond}
    (hb : b ∈ bonds (P.map hopLead_lift))
    (h : (b.1 ∈ A.map hopLead_lift ∧ b.1 + unitVec b.2 ∉ A.map hopLead_lift) ∨
      (b.1 ∉ A.map hopLead_lift ∧ b.1 + unitVec b.2 ∈ A.map hopLead_lift)) :
    ∃ m ∈ hopHardMoves A, m.1 + hopDirVec m.2 ∈ P ∧ hopLead_moveBond m = b := by
  obtain ⟨x, d⟩ := b
  obtain ⟨hx, hy⟩ := mem_bonds_iff.mp hb
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h0 := hopLead_plane_of_mem_map hy
    simp [unitVec, hopLead_lift_zero] at h0
  have key : ∀ (e e' : HopDir), hopLead_lift p + unitVec d = hopLead_lift (p + hopDirVec e) →
      hopLead_moveBond (p, e) = (hopLead_lift p, d) →
      (∀ q : ℤ × ℤ, hopLead_lift (q + hopDirVec e') + unitVec d = hopLead_lift q) →
      (∀ q : ℤ × ℤ, hopLead_moveBond (q, e') = (hopLead_lift (q + hopDirVec e'), d)) →
      ∃ m ∈ hopHardMoves A, m.1 + hopDirVec m.2 ∈ P ∧
        hopLead_moveBond m = (hopLead_lift p, d) := by
    intro e e' he hbe he' hbe'
    simp only [he] at h hy
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Finset.mem_map' hopLead_lift] at h1 h2 hy
      exact ⟨(p, e), hopLead_mem_moves.mpr ⟨h1, h2⟩, hy, hbe⟩
    · rw [Finset.mem_map' hopLead_lift] at h1 h2
      have hq : p + hopDirVec e + hopDirVec e' = p :=
        hopLead_lift.injective (add_right_cancel ((he' (p + hopDirVec e)).trans he.symm))
      refine ⟨(p + hopDirVec e, e'), hopLead_mem_moves.mpr ⟨h2, ?_⟩, ?_, ?_⟩
      · show p + hopDirVec e + hopDirVec e' ∉ A
        rw [hq]
        exact h1
      · show p + hopDirVec e + hopDirVec e' ∈ P
        rw [hq]
        exact hp
      · rw [hbe', hq]
  have hd : d = 1 ∨ d = 2 := by
    fin_cases d
    · exact absurd rfl hd0
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hd with rfl | rfl
  · exact key .east .west (hopLead_lift_add_east p) rfl hopLead_lift_west_add fun _ ↦ rfl
  · exact key .north .south (hopLead_lift_add_north p) rfl hopLead_lift_south_add fun _ ↦ rfl

/-- **One hop.** For a `2r`-subset `A` of `P`: the pairs (`2r`-subset `S` of the lift of `P`,
bond `b` between sites of the lift of `P` with ends `S Δ (lift of A)`) correspond to the allowed
moves from `A` with target in `P`; `S` is the lift of the state after the move and `b` the bond
of the move. -/
theorem hopLead_sum_hop {M : Type*} [AddCommMonoid M] {P A : Finset (ℤ × ℤ)} {k : ℕ}
    (hA : A ∈ P.powersetCard k) (F : Finset Site → Bond → M) :
    ∑ S ∈ (P.map hopLead_lift).powersetCard k,
        ∑ b ∈ (bonds (P.map hopLead_lift)).filter
          (fun b ↦ oddSites {b} = symmDiff S (A.map hopLead_lift)), F S b =
      ∑ m ∈ (hopHardMoves A).filter (fun m ↦ m.1 + hopDirVec m.2 ∈ P),
        F ((hopHardStep A m).map hopLead_lift) (hopLead_moveBond m) := by
  classical
  obtain ⟨hAP, hcard⟩ := Finset.mem_powersetCard.mp hA
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij
    (fun m _ ↦ (⟨(hopHardStep A m).map hopLead_lift, hopLead_moveBond m⟩ :
      (_ : Finset Site) × Bond)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · -- the image of a move is an admissible pair
    intro m hm
    obtain ⟨hm, hP⟩ := Finset.mem_filter.mp hm
    obtain ⟨hp, hq⟩ := hopLead_mem_moves.mp hm
    have hS := hopLead_step_mem_powersetCard hA hm hP
    have hodd := hopLead_oddSites_moveBond m
    rw [oddSites_singleton_eq] at hodd
    have hpΩ : hopLead_lift m.1 ∈ P.map hopLead_lift :=
      Finset.mem_map_of_mem _ (hAP hp)
    have hqΩ : hopLead_lift (m.1 + hopDirVec m.2) ∈ P.map hopLead_lift :=
      Finset.mem_map_of_mem _ hP
    have hends : ∀ y ∈ ({(hopLead_moveBond m).1,
        (hopLead_moveBond m).1 + unitVec (hopLead_moveBond m).2} : Finset Site),
        y ∈ P.map hopLead_lift := by
      intro y hy
      rw [hodd, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hpΩ
      · exact hqΩ
    refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_filter.mpr ⟨mem_bonds_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · rw [Finset.powersetCard_map]
      exact Finset.mem_map_of_mem _ hS
    · exact hends _ (Finset.mem_insert_self _ _)
    · exact hends _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · exact (hopLead_map_step_symmDiff hp hq).symm
  · -- a move is determined by its bond
    intro m₁ hm₁ m₂ hm₂ h
    obtain ⟨hm₁, -⟩ := Finset.mem_filter.mp hm₁
    obtain ⟨hm₂, -⟩ := Finset.mem_filter.mp hm₂
    obtain ⟨hp₁, hq₁⟩ := hopLead_mem_moves.mp hm₁
    obtain ⟨hp₂, hq₂⟩ := hopLead_mem_moves.mp hm₂
    have hb : hopLead_moveBond m₁ = hopLead_moveBond m₂ := by
      simpa using (Sigma.mk.inj_iff.mp h).2
    have hodd : ({hopLead_lift m₁.1, hopLead_lift (m₁.1 + hopDirVec m₁.2)} : Finset Site) =
        {hopLead_lift m₂.1, hopLead_lift (m₂.1 + hopDirVec m₂.2)} := by
      rw [← hopLead_oddSites_moveBond, ← hopLead_oddSites_moveBond, hb]
    have h1 : m₁.1 = m₂.1 := by
      have hmem : hopLead_lift m₁.1 ∈ ({hopLead_lift m₂.1,
          hopLead_lift (m₂.1 + hopDirVec m₂.2)} : Finset Site) :=
        hodd ▸ Finset.mem_insert_self _ _
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact hopLead_lift.injective h
      · exact absurd (hopLead_lift.injective h ▸ hp₁) hq₂
    have h2 : m₁.1 + hopDirVec m₁.2 = m₂.1 + hopDirVec m₂.2 := by
      have hmem : hopLead_lift (m₁.1 + hopDirVec m₁.2) ∈ ({hopLead_lift m₂.1,
          hopLead_lift (m₂.1 + hopDirVec m₂.2)} : Finset Site) :=
        hodd ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact absurd (hopLead_lift.injective h ▸ hp₂) hq₁
      · exact hopLead_lift.injective h
    rw [h1] at h2
    exact Prod.ext h1 (hopLead_dirVec_injective (add_left_cancel h2))
  · -- every admissible pair comes from a move
    rintro ⟨S, b⟩ hSb
    have hS : S ∈ (P.map hopLead_lift).powersetCard k := (Finset.mem_sigma.mp hSb).1
    have hb : b ∈ (bonds (P.map hopLead_lift)).filter
        (fun b ↦ oddSites {b} = symmDiff S (A.map hopLead_lift)) := (Finset.mem_sigma.mp hSb).2
    obtain ⟨hbΩ, hodd⟩ := Finset.mem_filter.mp hb
    obtain ⟨hSΩ, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hSeq : S = symmDiff (oddSites {b}) (A.map hopLead_lift) := by
      rw [hodd, symmDiff_symmDiff_cancel_right]
    have hTcard : (A.map hopLead_lift).card = k := by rw [Finset.card_map, hcard]
    have hmemS : ∀ y, y ∈ S ↔ (y ∈ ({b.1, b.1 + unitVec b.2} : Finset Site) ∧
        y ∉ A.map hopLead_lift) ∨ (y ∈ A.map hopLead_lift ∧
          y ∉ ({b.1, b.1 + unitVec b.2} : Finset Site)) := by
      intro y
      rw [hSeq, oddSites_singleton_eq, Finset.mem_symmDiff]
    have hne := bond_fst_ne_snd b
    have hone : (b.1 ∈ A.map hopLead_lift ∧ b.1 + unitVec b.2 ∉ A.map hopLead_lift) ∨
        (b.1 ∉ A.map hopLead_lift ∧ b.1 + unitVec b.2 ∈ A.map hopLead_lift) := by
      by_cases h1 : b.1 ∈ A.map hopLead_lift <;>
        by_cases h2 : b.1 + unitVec b.2 ∈ A.map hopLead_lift
      · -- both ends in `T`: `S ⊂ T`
        exfalso
        have hsub : S ⊂ A.map hopLead_lift := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
          · rcases (hmemS y).mp hy with ⟨hy1, hy2⟩ | ⟨hy1, -⟩
            · rw [Finset.mem_insert, Finset.mem_singleton] at hy1
              rcases hy1 with rfl | rfl
              · exact absurd h1 hy2
              · exact absurd h2 hy2
            · exact hy1
          · have : b.1 ∈ S := heq ▸ h1
            rcases (hmemS _).mp this with ⟨-, hy2⟩ | ⟨-, hy2⟩
            · exact hy2 h1
            · exact hy2 (Finset.mem_insert_self _ _)
        have := Finset.card_lt_card hsub
        omega
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · -- no end in `T`: `T ⊂ S`
        exfalso
        have hsub : A.map hopLead_lift ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩
          · refine (hmemS y).mpr (Or.inr ⟨hy, fun hy1 ↦ ?_⟩)
            rw [Finset.mem_insert, Finset.mem_singleton] at hy1
            rcases hy1 with rfl | rfl
            · exact h1 hy
            · exact h2 hy
          · have : b.1 ∈ S := (hmemS _).mpr (Or.inl ⟨Finset.mem_insert_self _ _, h1⟩)
            exact h1 (heq ▸ this)
        have := Finset.card_lt_card hsub
        omega
    obtain ⟨m, hm, hP, rfl⟩ := hopLead_exists_move hbΩ hone
    obtain ⟨hp, hq⟩ := hopLead_mem_moves.mp hm
    refine ⟨m, Finset.mem_filter.mpr ⟨hm, hP⟩, ?_⟩
    have : (hopHardStep A m).map hopLead_lift = S := by
      apply symmDiff_left_injective (A.map hopLead_lift)
      show symmDiff _ _ = symmDiff _ _
      rw [hopLead_map_step_symmDiff hp hq, hodd]
    rw [this]

/-! ### The expansion over hard-core paths -/

/-- The weight of the first move: `t` for a vertical move, `1` for a horizontal one. -/
theorem hopLead_X_pow_hopVNum_cons (m : (ℤ × ℤ) × HopDir) (ms : List ((ℤ × ℤ) × HopDir)) :
    (Polynomial.X : Polynomial ℂ) ^ hopVNum ((m :: ms).map Prod.snd) =
      (if (hopLead_moveBond m).2 = 2 then Polynomial.X else 1) *
        Polynomial.X ^ hopVNum (ms.map Prod.snd) := by
  obtain ⟨p, d⟩ := m
  cases d <;> simp [hopLead_moveBond, hopVNum, hopDirVert, List.countP_cons, pow_succ, mul_comm]

/-- **The leading vector as a sum over hard-core paths.** For a `2r`-subset `A` of `P`, the
specialisation of `(H^n A)_T`, `T` the lift of `A`, for the planar set `P.map hopLead_lift`
with all its bonds: the sum over the hard-core paths `ms` of length `n` from `A` that stay
inside `P` of `t^{#vertical moves}` times the tree amplitudes of the final state. -/
theorem hopLead_dirEval_bondLeadVec (P : Finset (ℤ × ℤ)) (r : ℕ) (z : ℂ) (n : ℕ) :
    ∀ A ∈ P.powersetCard (2 * r),
      hopLead_dirEval (bondLeadVec (P.map hopLead_lift) (bonds (P.map hopLead_lift)) r z n
        (A.map hopLead_lift)) =
        ∑ ms ∈ (hopHardPaths n A).filter (fun ms ↦ hopLead_visited A ms ⊆ P),
          Polynomial.X ^ hopVNum (ms.map Prod.snd) * hopLead_treePoly z (hopHardEnd A ms) := by
  induction n with
  | zero =>
    intro A hA
    obtain ⟨hAP, -⟩ := Finset.mem_powersetCard.mp hA
    rw [bondLeadVec_zero, hopLead_dirEval_treeResidue (Finset.map_subset_map.mpr hAP),
      show hopHardPaths 0 A = {[]} from rfl, Finset.filter_singleton]
    simp [hopLead_visited, hAP, hopVNum, hopHardEnd]
  | succ n ih =>
    intro A hA
    obtain ⟨hAP, -⟩ := Finset.mem_powersetCard.mp hA
    rw [bondLeadVec_succ, bondHop, map_sum]
    simp only [map_mul, hopLead_dirEval_bondHopWt, Finset.sum_mul]
    rw [hopLead_sum_hop hA (fun S b ↦ (if b.2 = 2 then (Polynomial.X : Polynomial ℂ) else 1) *
      hopLead_dirEval (bondLeadVec (P.map hopLead_lift) (bonds (P.map hopLead_lift)) r z n S)),
      Finset.sum_filter, Finset.sum_filter, hopLead_sum_paths_succ]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have htgt : m.1 + hopDirVec m.2 ∈ hopHardStep A m := Finset.mem_insert_self _ _
    by_cases hP : m.1 + hopDirVec m.2 ∈ P
    · simp only [hP, ↓reduceIte]
      rw [ih _ (hopLead_step_mem_powersetCard hA hm hP), Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ms _ ↦ ?_
      have hiff : hopLead_visited A (m :: ms) ⊆ P ↔
          hopLead_visited (hopHardStep A m) ms ⊆ P :=
        ⟨fun h ↦ Finset.subset_union_right.trans h, fun h ↦ Finset.union_subset hAP h⟩
      by_cases hc : hopLead_visited (hopHardStep A m) ms ⊆ P
      · simp only [hc, hiff.mpr hc, ↓reduceIte]
        rw [hopLead_X_pow_hopVNum_cons, hopLead_end_cons, mul_assoc]
      · simp only [hc, mt hiff.mp hc, ↓reduceIte]
    · simp only [hP, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun ms _ ↦ ?_
      have hnot : ¬ hopLead_visited A (m :: ms) ⊆ P := fun h ↦
        hP (h (Finset.mem_union_right _ (hopLead_subset_visited _ _ htgt)))
      simp only [hnot, ↓reduceIte]

/-- **Step B1: the box sum as a sum over hard-core paths inside the box.** For the planar set
`P.map hopLead_lift` and `N = 4r - 2 + n`: `bondDirLead` is the sum over the `2r`-subsets `A`
of `P` and the hard-core paths `ms` of length `n` from `A` that stay inside `P` of the
coefficient of `t^K` in the path weight `hopLead_pathPoly z A ms`. -/
theorem hopLead_bondDirLead_eq_sum_paths (P : Finset (ℤ × ℤ)) (r : ℕ) (z : ℂ) {n N : ℕ}
    (hN : N + 2 = 4 * r + n) (K : ℕ) :
    bondDirLead (P.map hopLead_lift) r z n N K =
      ∑ A ∈ P.powersetCard (2 * r),
        ∑ ms ∈ (hopHardPaths n A).filter (fun ms ↦ hopLead_visited A ms ⊆ P),
          (hopLead_pathPoly z A ms).coeff K := by
  rw [hopLead_bondDirLead_eq_coeff _ r z hN K, bondLeadPair, map_sum, Finset.powersetCard_map,
    Finset.sum_map, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  obtain ⟨hAP, -⟩ := Finset.mem_powersetCard.mp hA
  rw [map_mul, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
    hopLead_dirEval_treeResidue (Finset.map_subset_map.mpr hAP),
    hopLead_dirEval_bondLeadVec P r z n A hA, Finset.mul_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun ms _ ↦ ?_
  rw [hopLead_pathPoly, mul_assoc]

end Ising3D
