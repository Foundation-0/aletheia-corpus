import Ising.Shared.Pressure.Convergence.AnisoGasDefs
import Ising.Shared.Lattice.Currents.SourceRecursion

/-!
# Eulerian circuits of connected even bond sets
-/

namespace Ising3D

/-- A walk that uses no bond twice never reverses a step. -/
theorem isChain_of_nodup_walkBonds (x : Site) (l : List (Fin 3 × Bool))
    (h : (walkBonds x l).Nodup) : l.IsChain fun s s' ↦ ¬ (s.1 = s'.1 ∧ s.2 ≠ s'.2) := by
  induction l generalizing x with
  | nil => exact .nil
  | cons s l ih =>
    cases l with
    | nil => exact .singleton s
    | cons s' l =>
      rw [walkBonds, List.nodup_cons] at h
      refine .cons_cons ?_ (ih _ h.2)
      rintro ⟨hd, hb⟩
      apply h.1
      rw [walkBonds]
      refine List.mem_cons.mpr (Or.inl ?_)
      obtain ⟨d, _ | _⟩ := s <;> obtain ⟨d', _ | _⟩ := s' <;> simp only at hd hb <;> subst hd <;>
        first | exact absurd rfl hb | simp [stepBond, stepVec, sub_eq_add_neg]

/-- The bonds of a concatenated walk. -/
theorem walkBonds_append (y : Site) (l₁ l₂ : List (Fin 3 × Bool)) :
    walkBonds y (l₁ ++ l₂) = walkBonds y l₁ ++ walkBonds (y + (l₁.map stepVec).sum) l₂ := by
  induction l₁ generalizing y with
  | nil => simp [walkBonds]
  | cons s l₁ ih => simp [walkBonds, ih, add_assoc]

/-- A walk traverses one bond per step. -/
theorem length_walkBonds (y : Site) (l : List (Fin 3 × Bool)) :
    (walkBonds y l).length = l.length := by
  induction l generalizing y with
  | nil => rfl
  | cons s l ih => simp [walkBonds, ih]

/-- The endpoints of the bond traversed by a step are its start and its end. -/
theorem stepBond_endpoint_iff (y u : Site) (s : Fin 3 × Bool) :
    ((stepBond y s).1 = u ∨ (stepBond y s).1 + unitVec (stepBond y s).2 = u) ↔
      (u = y ∨ u = y + stepVec s) := by
  obtain ⟨d, _ | _⟩ := s
  · simp [stepBond, stepVec, sub_eq_add_neg, eq_comm, or_comm]
  · simp [stepBond, stepVec, eq_comm]

/-- Every bond can be traversed by a step from either of its endpoints. -/
theorem exists_stepBond_eq (b : Bond) (u : Site) (h : b.1 = u ∨ b.1 + unitVec b.2 = u) :
    ∃ s : Fin 3 × Bool, stepBond u s = b := by
  rcases h with h | h
  · exact ⟨(b.2, true), by simp [stepBond, ← h]⟩
  · exact ⟨(b.2, false), by simp [stepBond, ← h]⟩

/-- A bond of a walk is traversed by one of its steps. -/
theorem exists_split_of_mem_walkBonds (y : Site) (l : List (Fin 3 × Bool)) (b : Bond)
    (hb : b ∈ walkBonds y l) :
    ∃ l₁ s l₂, l = l₁ ++ s :: l₂ ∧ b = stepBond (y + (l₁.map stepVec).sum) s := by
  induction l generalizing y with
  | nil => simp [walkBonds] at hb
  | cons s l ih =>
    rw [walkBonds, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨[], s, l, rfl, by simp⟩
    · obtain ⟨l₁, s', l₂, rfl, rfl⟩ := ih _ hb
      exact ⟨s :: l₁, s', l₂, rfl, by simp [add_assoc]⟩

/-- An endpoint of a bond of a walk is visited by the walk. -/
theorem exists_split_of_endpoint (y u : Site) (l : List (Fin 3 × Bool)) (b : Bond)
    (hb : b ∈ walkBonds y l) (hu : b.1 = u ∨ b.1 + unitVec b.2 = u) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ u = y + (l₁.map stepVec).sum := by
  obtain ⟨l₁, s, l₂, rfl, rfl⟩ := exists_split_of_mem_walkBonds y l b hb
  rcases (stepBond_endpoint_iff _ u s).mp hu with h | h
  · exact ⟨l₁, s :: l₂, rfl, h⟩
  · exact ⟨l₁ ++ [s], l₂, by simp, by simp [h, add_assoc]⟩

/-- Along a walk without repeated bonds from `y`, the sites of odd degree in the set of traversed
bonds are its two ends, unless the walk is closed. -/
theorem odd_bondDegree_walkBonds (y u : Site) (l : List (Fin 3 × Bool))
    (h : (walkBonds y l).Nodup) :
    Odd (bondDegree (walkBonds y l).toFinset u) ↔
      (u = y ∨ u = y + (l.map stepVec).sum) ∧ y ≠ y + (l.map stepVec).sum := by
  induction l generalizing y with
  | nil => simp [walkBonds, bondDegree]
  | cons s l ih =>
    rw [walkBonds, List.nodup_cons] at h
    have hdeg := bondDegree_erase (insert (stepBond y s) (walkBonds (y + stepVec s) l).toFinset)
      (stepBond y s) (Finset.mem_insert_self _ _) u
    rw [Finset.erase_insert (by simpa using h.1)] at hdeg
    have hc : (u = (stepBond y s).1 ∨ u = (stepBond y s).1 + unitVec (stepBond y s).2) ↔
        (u = y ∨ u = y + stepVec s) := by
      rw [eq_comm, @eq_comm _ u]
      exact stepBond_endpoint_iff y u s
    have hne : y ≠ y + stepVec s := by
      intro h
      have h' := congrFun (left_eq_add.mp h) s.1
      obtain ⟨d, _ | _⟩ := s <;> simp [stepVec, unitVec] at h'
    rw [walkBonds, List.toFinset_cons, hdeg, List.map_cons, List.sum_cons, ← add_assoc,
      Nat.odd_add, ih _ h.2]
    generalize y + stepVec s + (l.map stepVec).sum = z at *
    generalize y + stepVec s = y' at *
    split_ifs with hcond
    · rcases hc.mp hcond with rfl | rfl
      · by_cases hz : u = z
        · subst hz
          simp [hne, hne.symm]
        · simp [hz, hne]
      · by_cases hz : u = z
        · subst hz
          simp [hne, hne.symm]
        · simp [hz, hne.symm]
    · rw [hc, not_or] at hcond
      simp only [hcond.1, hcond.2, false_or]
      by_cases hz : u = z
      · subst hz
        simp [Ne.symm hcond.1, Ne.symm hcond.2]
      · simp [hz]

/-- Rotating a closed walk to start at one of its visited sites permutes its bonds. -/
theorem walkBonds_rotate_perm (y : Site) (l₁ l₂ : List (Fin 3 × Bool))
    (h : ((l₁ ++ l₂).map stepVec).sum = 0) :
    (walkBonds (y + (l₁.map stepVec).sum) (l₂ ++ l₁)).Perm (walkBonds y (l₁ ++ l₂)) := by
  rw [walkBonds_append, walkBonds_append]
  have hy : y + (l₁.map stepVec).sum + (l₂.map stepVec).sum = y := by
    rw [List.map_append, List.sum_append] at h
    rw [add_assoc, h, add_zero]
  rw [hy]
  exact List.perm_append_comm

/-- **Eulerian circuit.** A connected even bond set through `x` is the bond set of a closed
walk from `x` that uses each of its bonds exactly once. -/
theorem exists_euler_circuit (γ : Finset Bond) (x : Site) (hγ : IsEvenSet γ)
    (hx : x ∈ sitesOf γ) (hconn : ∀ y ∈ sitesOf γ, (bondGraph γ).Reachable x y) :
    ∃ l : List (Fin 3 × Bool), (walkBonds x l).Nodup ∧ (walkBonds x l).toFinset = γ ∧
      (l.map stepVec).sum = 0 := by
  classical
  -- trails of `γ` (walks using distinct bonds of `γ`) have at most `γ.card` steps
  have hbound : ∀ (y : Site) (l : List (Fin 3 × Bool)), (walkBonds y l).Nodup →
      (∀ b ∈ walkBonds y l, b ∈ γ) → l.length ≤ γ.card := by
    intro y l h1 h2
    rw [← length_walkBonds y l, ← List.toFinset_card_of_nodup h1]
    exact Finset.card_le_card fun b hb ↦ h2 b (List.mem_toFinset.mp hb)
  -- a trail of `γ` of maximal length, from any starting site
  obtain ⟨y, l, hnd, hsub, hlen⟩ := Nat.findGreatest_spec (m := 0) (n := γ.card)
    (P := fun n ↦ ∃ (y : Site) (l : List (Fin 3 × Bool)),
      (walkBonds y l).Nodup ∧ (∀ b ∈ walkBonds y l, b ∈ γ) ∧ l.length = n)
    (Nat.zero_le _) ⟨x, [], by simp [walkBonds], by simp [walkBonds], rfl⟩
  have hmax : ∀ (y' : Site) (l' : List (Fin 3 × Bool)), (walkBonds y' l').Nodup →
      (∀ b ∈ walkBonds y' l', b ∈ γ) → l'.length ≤ l.length := fun y' l' h1 h2 ↦ by
    rw [hlen]
    exact Nat.le_findGreatest (hbound y' l' h1 h2) ⟨y', l', h1, h2, rfl⟩
  -- a trail of maximal length uses every bond of `γ` at its end
  have hext : ∀ (y' : Site) (l' : List (Fin 3 × Bool)), (walkBonds y' l').Nodup →
      (∀ b ∈ walkBonds y' l', b ∈ γ) → l'.length = l.length → ∀ b ∈ γ,
        (b.1 = y' + (l'.map stepVec).sum ∨ b.1 + unitVec b.2 = y' + (l'.map stepVec).sum) →
          b ∈ walkBonds y' l' := by
    intro y' l' h1 h2 hl b hb hend
    by_contra hbn
    obtain ⟨s, hs⟩ := exists_stepBond_eq b _ hend
    have hw : walkBonds y' (l' ++ [s]) = walkBonds y' l' ++ [b] := by
      rw [walkBonds_append, walkBonds, walkBonds, hs]
    have := hmax y' (l' ++ [s])
      (by rw [hw, List.nodup_append_comm]; exact List.nodup_cons.mpr ⟨hbn, h1⟩)
      (by
        rw [hw]
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact h2 c hc
        · rw [List.mem_singleton.mp hc]
          exact hb)
    simp at this
    omega
  -- the maximal trail is closed
  have hclosed : (l.map stepVec).sum = 0 := by
    by_contra hne
    have hne' : y ≠ y + (l.map stepVec).sum := fun h ↦ hne (left_eq_add.mp h)
    have hodd := (odd_bondDegree_walkBonds y (y + (l.map stepVec).sum) l hnd).mpr
      ⟨Or.inr rfl, hne'⟩
    have heq : bondDegree (walkBonds y l).toFinset (y + (l.map stepVec).sum) =
        bondDegree γ (y + (l.map stepVec).sum) := by
      unfold bondDegree
      congr 1
      ext b
      simp only [Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun h ↦ ⟨hsub b h.1, h.2⟩, fun h ↦ ⟨hext y l hnd hsub rfl b h.1 h.2, h.2⟩⟩
    rw [heq] at hodd
    exact Nat.not_even_iff_odd.mpr hodd (hγ _)
  -- every bond of `γ` at a site visited by the maximal trail is used (rotate, then extend)
  have hfull : ∀ l₁ l₂ : List (Fin 3 × Bool), l = l₁ ++ l₂ → ∀ b ∈ γ,
      (b.1 = y + (l₁.map stepVec).sum ∨ b.1 + unitVec b.2 = y + (l₁.map stepVec).sum) →
        b ∈ walkBonds y l := by
    intro l₁ l₂ hl b hb hend
    subst hl
    have hperm := walkBonds_rotate_perm y l₁ l₂ hclosed
    have hend' : y + (l₁.map stepVec).sum + ((l₂ ++ l₁).map stepVec).sum =
        y + (l₁.map stepVec).sum := by
      rw [List.map_append, List.sum_append, add_comm (l₂.map stepVec).sum, ← List.sum_append,
        ← List.map_append, hclosed, add_zero]
    rw [← hend'] at hend
    exact hperm.subset (hext _ _ (hperm.nodup_iff.mpr hnd)
      (fun b' hb' ↦ hsub b' (hperm.subset hb')) (by simp [add_comm]) b hb hend)
  -- the sites visited by the maximal trail are closed under adjacency in `bondGraph γ`
  have hstep : ∀ u v : Site, (∃ l₁ l₂, l = l₁ ++ l₂ ∧ u = y + (l₁.map stepVec).sum) →
      (bondGraph γ).Adj u v → ∃ l₁ l₂, l = l₁ ++ l₂ ∧ v = y + (l₁.map stepVec).sum := by
    rintro u v ⟨l₁, l₂, hl, rfl⟩ hadj
    rw [bondGraph, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨-, ⟨b, hb, h1, h2⟩ | ⟨b, hb, h1, h2⟩⟩ := hadj
    · exact exists_split_of_endpoint y v l b (hfull l₁ l₂ hl b hb (Or.inl h1)) (Or.inr h2)
    · exact exists_split_of_endpoint y v l b (hfull l₁ l₂ hl b hb (Or.inr h2)) (Or.inl h1)
  have hreach : ∀ u v : Site, (∃ l₁ l₂, l = l₁ ++ l₂ ∧ u = y + (l₁.map stepVec).sum) →
      (bondGraph γ).Reachable u v → ∃ l₁ l₂, l = l₁ ++ l₂ ∧ v = y + (l₁.map stepVec).sum := by
    rintro u v hu ⟨p⟩
    induction p with
    | nil => exact hu
    | cons hadj _ ih => exact ih (hstep _ _ hu hadj)
  -- the maximal trail is nonempty, so its start is a site of `γ`
  obtain ⟨b₀, hb₀⟩ : γ.Nonempty := by
    rcases Finset.mem_union.mp hx with h | h <;> obtain ⟨b, hb, -⟩ := Finset.mem_image.mp h <;>
      exact ⟨b, hb⟩
  have hlpos : 0 < l.length := by
    have := hmax b₀.1 [(b₀.2, true)] (by simp [walkBonds]) (by simp [walkBonds, stepBond, hb₀])
    simp at this
    omega
  obtain ⟨s, l', hl'⟩ := List.exists_cons_of_length_pos hlpos
  have hy : y ∈ sitesOf γ := by
    have hmem : stepBond y s ∈ γ := hsub _ (by rw [hl', walkBonds]; exact List.mem_cons_self ..)
    rcases (stepBond_endpoint_iff y y s).mpr (Or.inl rfl) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hmem, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hmem, h⟩)
  have hxV := hreach y x ⟨[], l, rfl, by simp⟩ (hconn y hy).symm
  -- the maximal trail uses every bond of `γ`
  have hcover : (walkBonds y l).toFinset = γ := by
    ext b
    rw [List.mem_toFinset]
    refine ⟨hsub b, fun hb ↦ ?_⟩
    obtain ⟨l₁, l₂, hl, hu⟩ := hreach x b.1 hxV
      (hconn b.1 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)))
    exact hfull l₁ l₂ hl b hb (Or.inl hu)
  -- rotate the maximal trail to start at `x`
  obtain ⟨l₁, l₂, rfl, rfl⟩ := hxV
  have hperm := walkBonds_rotate_perm y l₁ l₂ hclosed
  refine ⟨l₂ ++ l₁, hperm.nodup_iff.mpr hnd, ?_, ?_⟩
  · rw [List.toFinset_eq_of_perm _ _ hperm, hcover]
  · rw [List.map_append, List.sum_append, add_comm, ← List.sum_append, ← List.map_append, hclosed]

end Ising3D
