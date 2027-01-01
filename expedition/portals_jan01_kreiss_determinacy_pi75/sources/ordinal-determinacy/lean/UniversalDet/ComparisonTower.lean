import UniversalDet.ComparisonStages

/-!
# From stagewise stationary-tower inputs to the one-side comparison rules

This file is conditional on the stage interfaces below. Indices of functions
run through the common union. Stage indices and cardinal cutoffs belong to a
common linearly ordered height (in the application the ordinals below Ω).
Seed tables are possible *finite* simultaneous evaluations. This avoids
assuming that an entire generic filter is a set of the ambient ground.

The external mathematical inputs on each side are the stationary-tower GH
test, the Berkeley manuscript (28 December 2026) 2.13 and its comparator
claim, 2.14 and 2.28, and preservation of supercompactness by small forcing.
In particular no comparison between two presentations is assumed.
-/

namespace UniversalDet.Comparison

open Set GHFun

universe u v w z

variable {X : Type u} {I : Type w} {T : Type z}

/-- Stage data. The interpretation of a cutoff is that each cardinal at
or above it is strictly above the size/rank in question. -/
structure TowerData (F : I → GHFun.{u,v} X) (T : Type z) [LinearOrder T] where
  clubs : ClubChain X T
  here : T → I → Prop
  canonical : T → I → Prop
  large : T → T → Prop
  cutoff : T → I → T
  forcingCutoff : T → T → T
  represented : T → T → I → Ordinal.{v} → Prop
  /-- Possible ranks on a finite family d. Entries outside d are unused. -/
  table : T → T → Set I → (I → Ordinal.{v}) → Prop

variable [LinearOrder T] {F : I → GHFun.{u,v} X}

def TowerData.valid (A : TowerData F T) (t k : T) (d : Set I) : Prop :=
  A.large t k ∧ d.Finite ∧ ∀ i ∈ d, A.here t i ∧ A.cutoff t i ≤ k

/-- The hypotheses for one side, packaged to distinguish ordinary model
inputs from the proved comparison. The last four fields concern *one*
small forcing extension at a time and one stage's least comparator. -/
structure Tower (F : I → GHFun.{u,v} X) (T : Type z) [LinearOrder T]
    extends TowerData F T where
  bounded : ∀ a : ℕ → T, ∃ b : T, ∀ n, a n ≤ b
  available : ∀ i : I, ∃ t, here t i
  inclusion : ∀ {t b : T} {i : I}, t ≤ b → here t i → here b i
  unbounded : ∀ t a : T, ∃ k, a ≤ k ∧ large t k
  oldWeak : ∀ {t : T} {i j : I}, here t i → here t j →
    clubs.old t ((F i).support ∪ (F j).support)
      (fun a => ¬ (F i).eval a ≤ (F j).eval a)
  oldStrict : ∀ {t : T} {i j : I}, here t i → here t j →
    clubs.old t ((F i).support ∪ (F j).support)
      (fun a => ¬ (F i).eval a < (F j).eval a)
  possible : ∀ {t k d}, toTowerData.valid t k d → ∃ r, table t k d r
  testWeak : ∀ {t k d} {i j : I}, toTowerData.valid t k d → i ∈ d → j ∈ d →
    (WeakUsing (clubs.ops t) (F i) (F j) ↔ ∀ r, table t k d r → r i ≤ r j)
  testStrict : ∀ {t k d} {i j : I}, toTowerData.valid t k d → i ∈ d → j ∈ d →
    (StrictUsing (clubs.ops t) (F i) (F j) ↔ ∀ r, table t k d r → r i < r j)
  testRepresented : ∀ {t k d} {i : I} {ξ : Ordinal.{v}},
    toTowerData.valid t k d → i ∈ d →
    (represented t k i ξ ↔ ∀ r, table t k d r → r i = ξ)
  testCanonical : ∀ {t k : T} {i : I}, large t k → here t i → cutoff t i ≤ k →
    (canonical t i ↔ ∃ ξ, represented t k i ξ)
  keepLarge : ∀ {t b k : T}, t ≤ b → forcingCutoff t b ≤ k → large t k → large b k
  keepRepresented : ∀ {t b k : T} {i : I} {ξ : Ordinal.{v}},
    t ≤ b → forcingCutoff t b ≤ k → large t k → here t i → cutoff t i ≤ k →
    represented t k i ξ → represented b k i ξ
  comparator : ∀ {t : T} {i : I}, here t i →
    ∃ j, here t j ∧ canonical t j ∧ WeakUsing (clubs.ops t) (F j) (F i) ∧
      ¬ StrictUsing (clubs.ops t) (F j) (F i)

namespace Tower

variable (A : Tower F T) {t b : T} {i j l : I}

def Can (i : I) : Prop := ∃ t, A.here t i ∧ A.canonical t i

abbrev Le (i j : I) := WeakUsing A.clubs.allOps (F i) (F j)
abbrev Lt (i j : I) := StrictUsing A.clubs.allOps (F i) (F j)

theorem weak_iff (hi : A.here t i) (hj : A.here t j) :
    WeakUsing (A.clubs.ops t) (F i) (F j) ↔ A.Le i j :=
  A.clubs.reflected (A.oldWeak hi hj)

theorem strict_iff (hi : A.here t i) (hj : A.here t j) :
    StrictUsing (A.clubs.ops t) (F i) (F j) ↔ A.Lt i j :=
  A.clubs.reflected (A.oldStrict hi hj)

theorem canonical_up (ht : t ≤ b) (hi : A.here t i) (hc : A.canonical t i) :
    A.canonical b i := by
  obtain ⟨k, hk, hl⟩ :=
    A.unbounded t (max (A.forcingCutoff t b) (max (A.cutoff t i) (A.cutoff b i)))
  obtain ⟨hp, hi', hb'⟩ := (max_le_iff.mp hk).imp_right max_le_iff.mp
  obtain ⟨ξ, hξ⟩ := (A.testCanonical hl hi hi').mp hc
  apply (A.testCanonical (A.keepLarge ht hp hl) (A.inclusion ht hi) hb').mpr
  exact ⟨ξ, A.keepRepresented ht hp hl hi hi' hξ⟩

theorem valid_pair (hi : A.here t i) (hj : A.here t j) :
    ∃ k, A.valid t k {i,j} := by
  obtain ⟨k, hk, hl⟩ := A.unbounded t (max (A.cutoff t i) (A.cutoff t j))
  refine ⟨k, hl, (Set.finite_singleton _).insert _, ?_⟩
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | he
  · exact ⟨hi, (max_le_iff.mp hk).1⟩
  · rw [Set.mem_singleton_iff.mp he]
    exact ⟨hj, (max_le_iff.mp hk).2⟩

theorem valid_triple (hi : A.here t i) (hj : A.here t j) (hl : A.here t l) :
    ∃ k, A.valid t k {i,j,l} := by
  obtain ⟨k, hk, hlg⟩ := A.unbounded t (max (A.cutoff t i) (max (A.cutoff t j) (A.cutoff t l)))
  obtain ⟨hb, hb', hb''⟩ := (max_le_iff.mp hk).imp_right max_le_iff.mp
  refine ⟨k, hlg, ((Set.finite_singleton _).insert _).insert _, ?_⟩
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | h
  · exact ⟨hi, hb⟩
  rcases Set.mem_insert_iff.mp h with rfl | he
  · exact ⟨hj, hb'⟩
  · rw [Set.mem_singleton_iff.mp he]
    exact ⟨hl, hb''⟩

theorem le_transitive (hij : A.Le i j) (hjl : A.Le j l) : A.Le i l := by
  obtain ⟨ti, hi⟩ := A.available i
  obtain ⟨tj, hj⟩ := A.available j
  obtain ⟨tl, hl⟩ := A.available l
  let t := max ti (max tj tl)
  have hi' : A.here t i := A.inclusion (le_max_left _ _) hi
  have hj' : A.here t j := A.inclusion ((le_max_left tj tl).trans (le_max_right ti _)) hj
  have hl' : A.here t l := A.inclusion ((le_max_right tj tl).trans (le_max_right ti _)) hl
  obtain ⟨k, hv⟩ := A.valid_triple hi' hj' hl'
  have mi : i ∈ ({i,j,l} : Set I) := by simp
  have mj : j ∈ ({i,j,l} : Set I) := by simp
  have ml : l ∈ ({i,j,l} : Set I) := by simp
  apply (A.weak_iff hi' hl').mp
  apply (A.testWeak hv mi ml).mpr
  intro r hr
  exact le_trans ((A.testWeak hv mi mj).mp ((A.weak_iff hi' hj').mpr hij) r hr)
    ((A.testWeak hv mj ml).mp ((A.weak_iff hj' hl').mpr hjl) r hr)

theorem canonical_of_equiv (hi : A.here t i) (hj : A.here t j)
    (ci : A.canonical t i) (hij : A.Le i j) (hji : A.Le j i) : A.canonical t j := by
  obtain ⟨k, hv⟩ := A.valid_pair hi hj
  have mi : i ∈ ({i,j} : Set I) := by simp
  have mj : j ∈ ({i,j} : Set I) := by simp
  obtain ⟨ξ, hξ⟩ := (A.testCanonical hv.1 hi (hv.2.2 i mi).2).mp ci
  apply (A.testCanonical hv.1 hj (hv.2.2 j mj).2).mpr
  refine ⟨ξ, (A.testRepresented hv mj).mpr ?_⟩
  intro r hr
  have hw := (A.testWeak hv mi mj).mp ((A.weak_iff hi hj).mpr hij) r hr
  have hw' := (A.testWeak hv mj mi).mp ((A.weak_iff hj hi).mpr hji) r hr
  exact (le_antisymm hw' hw).trans ((A.testRepresented hv mi).mp hξ r hr)

theorem canonical_compare (ci : A.Can i) (cj : A.Can j) : A.Lt i j ∨ A.Le j i := by
  obtain ⟨ti, hi, hi'⟩ := ci
  obtain ⟨tj, hj, hj'⟩ := cj
  have h₁ := le_max_left ti tj
  have h₂ := le_max_right ti tj
  have ei := A.inclusion h₁ hi
  have ej := A.inclusion h₂ hj
  obtain ⟨k, hv⟩ := A.valid_pair ei ej
  have mi : i ∈ ({i,j} : Set I) := by simp
  have mj : j ∈ ({i,j} : Set I) := by simp
  obtain ⟨x, hx⟩ := (A.testCanonical hv.1 ei (hv.2.2 i mi).2).mp (A.canonical_up h₁ hi hi')
  obtain ⟨y, hy⟩ := (A.testCanonical hv.1 ej (hv.2.2 j mj).2).mp (A.canonical_up h₂ hj hj')
  rcases lt_or_ge x y with h | h
  · left
    apply (A.strict_iff ei ej).mp
    apply (A.testStrict hv mi mj).mpr
    intro r hr
    rw [(A.testRepresented hv mi).mp hx r hr, (A.testRepresented hv mj).mp hy r hr]
    exact h
  · right
    apply (A.weak_iff ej ei).mp
    apply (A.testWeak hv mj mi).mpr
    intro r hr
    rw [(A.testRepresented hv mi).mp hx r hr, (A.testRepresented hv mj).mp hy r hr]
    exact h

/-- If i is noncanonical in a stage, its local comparator already prevents
its becoming canonical in any later stage. -/
theorem canonical_reflect (hi : A.here t i) (ci : A.Can i) : A.canonical t i := by
  obtain ⟨j, hj, cj, hle, hn⟩ := A.comparator hi
  have hji := (A.weak_iff hj hi).mp hle
  have hs : ¬ A.Lt j i := fun h => hn ((A.strict_iff hj hi).mpr h)
  have hij := (A.canonical_compare ⟨t, hj, cj⟩ ci).resolve_left hs
  exact A.canonical_of_equiv hj hi cj hji hij

/-- Common-stage, common-supercompact proof. The sequence need not be an
element of that stage. Only its individual entries are taken there. -/
theorem no_canonical_descent (z : ℕ → I) (hc : ∀ n, A.Can (z n))
    (hs : ∀ n, A.Lt (z (n+1)) (z n)) : False := by
  choose t ht ht' using hc
  obtain ⟨b, hb⟩ := A.bounded t
  have he (n : ℕ) : A.here b (z n) := A.inclusion (hb n) (ht n)
  have hc' (n : ℕ) : A.canonical b (z n) := A.canonical_up (hb n) (ht n) (ht' n)
  obtain ⟨a, ha⟩ := A.bounded (fun n => A.cutoff b (z n))
  obtain ⟨k, hk, hl⟩ := A.unbounded b a
  have bound (n : ℕ) : A.cutoff b (z n) ≤ k := (ha n).trans hk
  choose ξ hξ using (fun n => (A.testCanonical hl (he n) (bound n)).mp (hc' n))
  apply ordinal_no_descent ξ
  intro n
  let d : Set I := {z (n+1), z n}
  have hv : A.valid b k d := by
    refine ⟨hl, (Set.finite_singleton _).insert _, ?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with h | h
    · rw [h]
      exact ⟨he _, bound _⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact ⟨he _, bound _⟩
  have mn : z n ∈ d := by simp [d]
  have ms : z (n+1) ∈ d := by simp [d]
  obtain ⟨r, hr⟩ := A.possible hv
  have h := (A.testStrict hv ms mn).mp ((A.strict_iff (he _) (he _)).mpr (hs n)) r hr
  rw [(A.testRepresented hv ms).mp (hξ _) r hr,
    (A.testRepresented hv mn).mp (hξ _) r hr] at h
  exact h

end Tower

end UniversalDet.Comparison
