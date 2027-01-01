import Erdos1183.TreeHit
import Erdos1183.TreeTelescope

/-! The charge of one rank on a fixed path, over all selected tiles
and clean indices. The bound is deterministic for each grid origin. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {wt : α → ℕ} {p : ℕ → Finset α} {t z A n R B i : ℕ}
    {G : Finset Tile} {level index : Tile → ℕ} {D : ℕ → ℕ} {T U : Tile}

def Tile.Separated (T U : Tile) : Prop := T.c < U.b ∨ U.c < T.b

/-- All the clean tiles retained over the R possible choices of clean index.
Additional omissions are allowed. -/
structure Schedule (α : Type*) [PartialOrder α] [Fintype α] (D : ℕ → ℕ) (n R : ℕ)
    (G : Finset Tile) (level index : Tile → ℕ) : Prop where
  levels : ∀ T ∈ G, level T < n
  indices : ∀ T ∈ G, index T < R
  scale : ∀ T ∈ G, T.D = D (level T)
  whole : ∀ T ∈ G, T.Whole α
  clean : ∀ T ∈ G, T.Clean α
  byLevel : ∀ T ∈ G, ∀ U ∈ G, level T = level U → T ≠ U → T.Separated U
  byIndex : ∀ T ∈ G, ∀ U ∈ G, index T = index U → T ≠ U → T.Separated U

noncomputable def selected (G : Finset Tile) (index : Tile → ℕ) (j : ℕ) :=
  G.filter (fun T => index T = j)

noncomputable def extra (G : Finset Tile) (wt : α → ℕ) (p : ℕ → Finset α) (z t : ℕ) :=
  G.filter fun T => T.Pays wt p z ∧ ¬ T.Contains t

noncomputable def through (G : Finset Tile) (wt : α → ℕ) (p : ℕ → Finset α) (z t : ℕ) :=
  G.filter fun T => T.Pays wt p z ∧ T.Contains t

def side (t A : ℕ) (T : Tile) : ℕ :=
  if T.c < t then 0 else if t+2*A+1 < T.b then 1 else 2

theorem side_inj (h : T.Separated U) (hs : T.D = U.D) (hA : 2*A+1 ≤ T.D)
    (ht : ¬ T.Contains t) (hu : ¬ U.Contains t)
    (he : t < T.c + T.D ∧ T.b < t+2*A+1+T.D)
    (hf : t < U.c + U.D ∧ U.b < t+2*A+1+U.D) :
    side t A T ≠ side t A U := by
  have hT := T.width
  have hU := U.width
  unfold Tile.Contains at ht hu
  unfold Tile.Separated at h
  unfold side
  split_ifs <;> omega

theorem Schedule.through_card (h : Schedule α D n R G level index)
    (wt : α → ℕ) (p : ℕ → Finset α) (z t : ℕ) :
    (through G wt p z t).card ≤ R := by
  rw [← card_range R]
  apply card_le_card_of_injOn index
  · intro T hT
    exact mem_range.mpr (h.indices T (mem_filter.mp hT).1)
  · intro T hT U hU he
    obtain ⟨ht,_,h1,h2⟩ := mem_filter.mp hT
    obtain ⟨hu,_,h3,h4⟩ := mem_filter.mp hU
    by_contra hn
    rcases h.byIndex T ht U hu he hn with hf|hf <;> omega

namespace Schedule

variable (h : Schedule α D n R G level index)
include h

theorem side_unique (hh : Hit wt p z t) (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : 2*A+1 ≤ D i) :
    Set.InjOn (side t A) (selected (extra G wt p z t) level i : Set Tile) := by
  intro T hT U hU he
  obtain ⟨ht,ht'⟩ := mem_filter.mp hT
  obtain ⟨hu,hu'⟩ := mem_filter.mp hU
  obtain ⟨ht,hz,hm⟩ := mem_filter.mp ht
  obtain ⟨hu,hz',hm'⟩ := mem_filter.mp hu
  have hs := ht'.trans hu'.symm
  have h1 := (h.scale T ht).trans (congrArg D ht')
  have h2 := (h.scale U hu).trans (congrArg D hu')
  by_contra hn
  exact side_inj (h.byLevel T ht U hu hs hn) (h1.trans h2.symm) (h1.symm ▸ hD)
    hm hm' (Tile.near hh ha hwt (h.whole T ht) hz)
    (Tile.near hh ha hwt (h.whole U hu) hz') he

theorem extras (hh : Hit wt p z t) (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : 2*A+1 ≤ D i) {d : ℕ}
    (far : ∀ T ∈ G, level T = i → T.Far t A d) :
    (selected (extra G wt p z t) level i).card ≤ 2 := by
  rw [← card_range 2]
  apply card_le_card_of_injOn (side t A)
  · intro T hT
    obtain ⟨ht,he⟩ := mem_filter.mp hT
    obtain ⟨ht,_,hm⟩ := mem_filter.mp ht
    have hf := far T ht he
    unfold Tile.Contains at hm
    unfold side
    apply mem_range.mpr
    have := hf.2
    split_ifs <;> omega
  · exact h.side_unique hh ha hwt hD

theorem extras_all (hh : Hit wt p z t) (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : 2*A+1 ≤ D i) :
    (selected (extra G wt p z t) level i).card ≤ 3 := by
  rw [← card_range 3]
  apply card_le_card_of_injOn (side t A)
  · intro T _
    apply mem_range.mpr
    unfold side
    split_ifs <;> omega
  · exact h.side_unique hh ha hwt hD


end Schedule

noncomputable def incident (wt : α → ℕ) (p : ℕ → Finset α) (z : ℕ) (T : Tile) : ℝ :=
  if T.Pays wt p z then mass (T.fixedPart α) else 0

noncomputable def fee (G : Finset Tile) (level : Tile → ℕ) (wt : α → ℕ)
    (p : ℕ → Finset α) (z t i : ℕ) : ℝ :=
  ∑ T ∈ selected (extra G wt p z t) level i, mass (T.fixedPart α)

def Safe (G : Finset Tile) (level : Tile → ℕ) (D : ℕ → ℕ) (t A B i : ℕ) : Prop :=
  ∀ T ∈ G, level T = i → T.Far t A (D (i+B))

noncomputable def bad (G : Finset Tile) (level : Tile → ℕ) (D : ℕ → ℕ)
    (t A B i : ℕ) : ℝ := if Safe G level D t A B i then 0 else 1

theorem sum_mass_le (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α]
    (G : Finset Tile) : (∑ T ∈ G, mass (T.fixedPart α)) ≤ G.card := calc
  _ ≤ ∑ _T ∈ G, (1 : ℝ) := sum_le_sum fun _ _ => mass_le_one _
  _ = G.card := by simp

namespace Schedule
variable (h : Schedule α D n R G level index)
include h

theorem incident_sum (wt : α → ℕ) (p : ℕ → Finset α) (z t : ℕ) :
    (∑ T ∈ G, incident wt p z T) ≤ R + ∑ i ∈ range n, fee G level wt p z t i := by
  have hs : (∑ T ∈ G, incident wt p z T) =
      (∑ T ∈ through G wt p z t, mass (T.fixedPart α)) +
      (∑ T ∈ extra G wt p z t, mass (T.fixedPart α)) := by
    rw [through,extra,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro T _
    by_cases hp : T.Pays wt p z <;> by_cases ht : T.Contains t <;> simp [incident,hp,ht]
  rw [hs]
  have hem : ∀ T ∈ extra G wt p z t, level T ∈ range n :=
    fun T ht => mem_range.mpr (h.levels T (mem_filter.mp ht).1)
  have he := sum_fiberwise_of_maps_to hem (fun T => mass (T.fixedPart α))
  exact add_le_add ((sum_mass_le α _).trans (Nat.cast_le.mpr
    (h.through_card wt p z t))) he.ge

theorem fee_all (hh : Hit wt p z t) (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : 2*A+1 ≤ D i) : fee G level wt p z t i ≤ 3 :=
  (sum_mass_le α _).trans (by exact_mod_cast h.extras_all hh ha hwt hD)

theorem fee_safe (hh : Hit wt p z t) (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : 2*A+1 ≤ D i) (hs : Safe G level D t A B i) :
    fee G level wt p z t i ≤ 2 * mass (active α t A (D i)) := by
  let E := selected (extra G wt p z t) level i
  have hE : E.card ≤ 2 := h.extras hh ha hwt hD hs
  calc
    _ ≤ ∑ _T ∈ E, mass (active α t A (D i)) := by
      apply sum_le_sum
      intro T ht
      obtain ⟨he,hi⟩ := mem_filter.mp ht
      obtain ⟨ht,hz,_⟩ := mem_filter.mp he
      have h1 := (h.scale T ht).trans (congrArg D hi)
      apply mass_anti
      rw [← h1]
      exact (h.clean T ht).contains_active hh ha hwt (h.whole T ht) hz (h1.symm ▸ hD)
    _ = E.card * mass (active α t A (D i)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hE) (mass_pos _).le

theorem fee_witness (hh : Hit wt p z t) (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : 2*A+1 ≤ D i) (hs : Safe G level D t A B i) (he : 0 < fee G level wt p z t i) :
    ∃ x ∈ active α t A (D (i+B)), Apart (active α t A (D i)) {x} := by
  have hne : (selected (extra G wt p z t) level i).Nonempty := by
    by_contra hn
    simp [fee, not_nonempty_iff_eq_empty.mp hn] at he
  obtain ⟨T,ht⟩ := hne
  obtain ⟨he,hi⟩ := mem_filter.mp ht
  obtain ⟨ht,hz,hm⟩ := mem_filter.mp he
  have h1 := (h.scale T ht).trans (congrArg D hi)
  have hw := (h.clean T ht).witness hh ha hwt (h.whole T ht) hz (h1.symm ▸ hD) hm (hs _ ht hi)
  rw [h1] at hw
  exact hw


/-- Deterministic bound for an arbitrary schedule, including grids exactly on a boundary. -/
theorem incident_all (hh : Hit wt p z t) (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hD : ∀ i < n, 2*A+1 ≤ D i) :
    (∑ T ∈ G, incident wt p z T) ≤ R + (n : ℝ) * 3 := by
  refine (h.incident_sum wt p z t).trans (add_le_add_right ?_ _)
  calc
    _ ≤ ∑ _i ∈ range n, (3 : ℝ) := sum_le_sum fun i hi =>
      h.fee_all hh ha hwt (hD _ (mem_range.mp hi))
    _ = _ := by simp

theorem incident_bound (hh : Hit wt p z t) (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hd : Antitone D) (hD : ∀ i < n, 2*A+1 ≤ D i) (B : ℕ) :
    (∑ T ∈ G, incident wt p z T) ≤
      R + (4*(B : ℝ) + 3 * ∑ i ∈ range n, bad G level D t A B i) := by
  let e i := if Safe G level D t A B i then fee G level wt p z t i else 0
  have hs : ∑ i ∈ range n, e i ≤ 4 * (B : ℝ) := by
    refine extra_fee _ (active_mono α t A hd) _ _ _ ?_ ?_
    · intro i hi
      by_cases hf : Safe G level D t A B i
      · rw [show e i = _ from ite_eq_left hf]
        exact h.fee_safe hh ha hwt (hD i hi) hf
      · dsimp [e]
        rw [ite_eq_right hf]
        exact mul_nonneg (by norm_num) (mass_pos _).le
    · intro i hi he _
      dsimp [e] at he
      split at he
      · rename_i hf
        exact h.fee_witness hh ha hwt (hD i hi) hf he
      · exact False.elim (lt_irrefl _ he)
  refine (h.incident_sum wt p z t).trans (add_le_add_right ?_ _)
  refine le_trans ?_ (add_le_add_left hs _)
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases hf : Safe G level D t A B i
  · simp [e,bad,hf]
  · simpa [e,bad,hf] using h.fee_all hh ha hwt (hD _ (mem_range.mp hi))

omit [DecidableEq α] in
theorem restrict (k : ℕ) :
    Schedule α D n 1 (selected G index k) level (fun _ => 0) := by
  refine ⟨fun T ht => h.levels T (mem_filter.mp ht).1,fun _ _ => by decide,
    fun T ht => h.scale T (mem_filter.mp ht).1,fun T ht => h.whole T (mem_filter.mp ht).1,
    fun T ht => h.clean T (mem_filter.mp ht).1,?_,?_⟩
  · exact fun T ht U hu => h.byLevel T (mem_filter.mp ht).1 U (mem_filter.mp hu).1
  · intro T ht U hu _
    exact h.byIndex T (mem_filter.mp ht).1 U (mem_filter.mp hu).1
      ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)

omit [DecidableEq α] in
theorem expect_selected (f : Tile → ℝ) :
    (𝔼 k ∈ range R, ∑ T ∈ selected G index k, f T) = (∑ T ∈ G, f T) / R := by
  rw [expect_eq_sum_div_card,card_range]
  congr 1
  exact sum_fiberwise_of_maps_to (fun T ht => mem_range.mpr (h.indices T ht)) f

theorem expect_incident (hh : Hit wt p z t) (ha : Cap α A) (hwt : ∀ x, 0 < wt x)
    (hd : Antitone D) (hD : ∀ i < n, 2*A+1 ≤ D i) (B : ℕ) :
    (𝔼 k ∈ range R, ∑ T ∈ selected G index k, incident wt p z T) ≤
      1 + (4*(B : ℝ) + 3 * ∑ i ∈ range n, bad G level D t A B i) / R := by
  rw [h.expect_selected]
  refine (div_le_div_of_nonneg_right (h.incident_bound hh ha hwt hd hD B)
    (Nat.cast_nonneg R)).trans ?_
  rw [add_div]
  exact add_le_add_left (div_self_le_one _) _

end Schedule
end Erdos1183.Tree

