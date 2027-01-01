import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice

/-!
# Club calculations for countable-subset spaces

The supports in the Galvin–Hajnal relation can be different. A club test on
a support is witnessed by a countable set of outputs for each finite set of
inputs. Only outputs on the support matter. This formulation handles the
empty support and requires no ambient linear order on letters.

Projection means containment of a club in the projection. It does not
require the projection itself to be closed.
-/

namespace UniversalDet.Comparison

open Set

universe u

variable {X : Type u}

/-- Finite-input operations presented simultaneously by their countable outputs. -/
structure Ops (X : Type u) where
  val : Set X → Set X
  cnt : ∀ t : Set X, t.Finite → (val t).Countable

/-- Closure in the indicated support. -/
def Ops.Closed (o : Ops X) (s a : Set X) : Prop :=
  ∀ t : Set X, t.Finite → t ⊆ a → o.val t ∩ s ⊆ a

/-- Contains a club on the space of at most countable subsets of the support. -/
def OnClub (s : Set X) (p : Set X → Prop) : Prop :=
  ∃ o : Ops X, ∀ a : Set X, a ⊆ s → a.Countable → o.Closed s a → p a

namespace Ops

variable (o : Ops X) (s : Set X)

def expand (z : Set X) : Set X :=
  z ∪ ((⋃ t ∈ {t : Set X | t.Finite ∧ t ⊆ z}, o.val t) ∩ s)

theorem expand_countable {z : Set X} (hz : z.Countable) :
    (o.expand s z).Countable := by
  apply hz.union
  apply Set.Countable.mono Set.inter_subset_left
  exact (Set.countable_ofPred_finite_subset hz).biUnion fun t ht => o.cnt t ht.1

/-- The closure hull is written as an intersection for its universal property. -/
def hull (z : Set X) : Set X := ⋂₀ {a : Set X | z ⊆ a ∧ o.Closed s a}

theorem subset_hull (z : Set X) : z ⊆ o.hull s z :=
  fun _ hx => Set.mem_sInter.mpr fun _ ha => ha.1 hx

theorem hull_le {a z : Set X} (hz : z ⊆ a) (ha : o.Closed s a) :
    o.hull s z ⊆ a :=
  Set.sInter_subset_of_mem ⟨hz, ha⟩

theorem hull_closed (z : Set X) : o.Closed s (o.hull s z) := by
  intro t ht htz x hx
  apply Set.mem_sInter.mpr
  intro y hy
  have sub : o.hull s z ⊆ y := Set.sInter_subset_of_mem hy
  exact hy.2 t ht (htz.trans sub) hx

theorem hull_mono : Monotone (o.hull s) :=
  fun _ b hab => o.hull_le s (hab.trans (o.subset_hull s b)) (o.hull_closed s b)

theorem hull_subset {z : Set X} (hz : z ⊆ s) : o.hull s z ⊆ s :=
  o.hull_le s hz (fun _ _ _ => Set.inter_subset_right)

def iter (z : Set X) : ℕ → Set X
  | 0 => z
  | n + 1 => o.expand s (iter z n)

theorem iter_mono (z : Set X) : Monotone (o.iter s z) :=
  monotone_nat_of_le_succ (fun _ => Set.subset_union_left)

theorem iter_countable {z : Set X} (hz : z.Countable) (n : ℕ) :
    (o.iter s z n).Countable := by
  induction n with
  | zero => exact hz
  | succ _ ih => exact o.expand_countable s ih

theorem iter_closed (z : Set X) : o.Closed s (⋃₀ Set.range (o.iter s z)) := by
  intro t ht htz x hx
  have hd : DirectedOn (· ⊆ ·) (Set.range (o.iter s z)) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨_, Set.mem_range_self (max i j),
      o.iter_mono s z (le_max_left i j), o.iter_mono s z (le_max_right i j)⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    hd.exists_mem_subset_of_finite_of_subset_sUnion (Set.range_nonempty _) ht htz
  refine Set.mem_sUnion.mpr ⟨_, Set.mem_range_self (n+1), Or.inr ⟨?_, hx.2⟩⟩
  exact Set.mem_biUnion ⟨ht, hn⟩ hx.1

theorem hull_countable {z : Set X} (hz : z.Countable) :
    (o.hull s z).Countable := by
  have sub : z ⊆ ⋃₀ Set.range (o.iter s z) :=
    fun _ hx => Set.mem_sUnion.mpr ⟨_, Set.mem_range_self 0, hx⟩
  apply Set.Countable.mono (o.hull_le s sub (o.iter_closed s z))
  rw [Set.sUnion_range]
  exact Set.countable_iUnion (o.iter_countable s hz)

/-- Operations coding all the finite-input consequences of a closure system. -/
def consequences : Ops X where
  val := o.hull s
  cnt := fun _ ht => o.hull_countable s ht.countable

/-- Extend a trace closed under the projected consequences to a closed set.
The larger set is the directed union of the hulls of all finite subsets. -/
theorem extend_trace {r a : Set X} (hrs : r ⊆ s) (har : a ⊆ r)
    (hc : a.Countable) (h : (o.consequences s).Closed r a) :
    ∃ b : Set X, b ⊆ s ∧ b.Countable ∧ o.Closed s b ∧ b ∩ r = a := by
  let d := {t : Set X | t.Finite ∧ t ⊆ a}
  let e := o.hull s '' d
  have he : e.Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (show ∅ ∈ d from ⟨Set.finite_empty, Set.empty_subset _⟩)⟩
  have hd : DirectedOn (· ⊆ ·) e := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨v, hv, rfl⟩
    have huv : t ∪ v ∈ d := ⟨ht.1.union hv.1, Set.union_subset ht.2 hv.2⟩
    exact ⟨_, Set.mem_image_of_mem _ huv, o.hull_mono s Set.subset_union_left,
      o.hull_mono s Set.subset_union_right⟩
  refine ⟨⋃₀ e, ?_, ?_, ?_, ?_⟩
  · apply Set.sUnion_subset
    rintro _ ⟨t, ht, rfl⟩
    exact o.hull_subset s (ht.2.trans (har.trans hrs))
  · have hce : e.Countable := (Set.countable_ofPred_finite_subset hc).image _
    apply hce.sUnion_iff.mpr
    rintro _ ⟨t, ht, rfl⟩
    exact o.hull_countable s ht.1.countable
  · intro t ht htb x hx
    obtain ⟨_, ⟨v, hv, rfl⟩, htv⟩ :=
      hd.exists_mem_subset_of_finite_of_subset_sUnion he ht htb
    exact Set.mem_sUnion.mpr ⟨_, Set.mem_image_of_mem _ hv, o.hull_closed s v t ht htv hx⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨_, ⟨t, ht, rfl⟩, hxt⟩ := Set.mem_sUnion.mp hx.1
      exact h t ht.1 ht.2 ⟨hxt, hx.2⟩
    · intro hx
      have ht : {x} ∈ d := ⟨Set.finite_singleton _, Set.singleton_subset_iff.mpr hx⟩
      exact ⟨Set.mem_sUnion.mpr ⟨_, Set.mem_image_of_mem _ ht,
        o.subset_hull s {x} (Set.mem_singleton _)⟩, har hx⟩

end Ops

namespace OnClub

variable {s r : Set X} {p q : Set X → Prop}

theorem mono (h : OnClub s p)
    (hpq : ∀ a, a ⊆ s → a.Countable → p a → q a) : OnClub s q := by
  obtain ⟨o, ho⟩ := h
  exact ⟨o, fun a ha hc hc' => hpq a ha hc (ho a ha hc hc')⟩

theorem exists_subset (h : OnClub s p) :
    ∃ a : Set X, a ⊆ s ∧ a.Countable ∧ p a := by
  obtain ⟨o, ho⟩ := h
  have hs := o.hull_subset s (Set.empty_subset _)
  have hc := o.hull_countable s Set.countable_empty
  exact ⟨_, hs, hc, ho _ hs hc (o.hull_closed s _)⟩

theorem inter (hp : OnClub s p) (hq : OnClub s q) :
    OnClub s (fun a => p a ∧ q a) := by
  obtain ⟨o, ho⟩ := hp
  obtain ⟨v, hv⟩ := hq
  refine ⟨⟨fun t => o.val t ∪ v.val t,
    fun t ht => (o.cnt t ht).union (v.cnt t ht)⟩, ?_⟩
  intro a ha hc h
  exact ⟨ho a ha hc fun t ht sub _ hx => h t ht sub ⟨Or.inl hx.1, hx.2⟩,
    hv a ha hc fun t ht sub _ hx => h t ht sub ⟨Or.inr hx.1, hx.2⟩⟩

theorem all_nat {P : ℕ → Set X → Prop} (h : ∀ n, OnClub s (P n)) :
    OnClub s (fun a => ∀ n, P n a) := by
  choose o ho using h
  refine ⟨⟨fun t => ⋃ n, (o n).val t,
    fun t ht => Set.countable_iUnion (fun n => (o n).cnt t ht)⟩, ?_⟩
  intro a ha hc hclosed n
  exact ho n a ha hc fun t ht sub _ hx =>
    hclosed t ht sub ⟨Set.mem_iUnion.mpr ⟨n, hx.1⟩, hx.2⟩

/-- Pull a club up to a larger support. -/
theorem lift (hrs : r ⊆ s) (h : OnClub r p) :
    OnClub s (fun a => p (a ∩ r)) := by
  obtain ⟨o, ho⟩ := h
  refine ⟨o, ?_⟩
  intro a _ hc hclosed
  apply ho _ Set.inter_subset_right (hc.mono Set.inter_subset_left)
  intro t ht sub x hx
  exact ⟨hclosed t ht (sub.trans Set.inter_subset_left) ⟨hx.1, hrs hx.2⟩, hx.2⟩

/-- A club in the larger support projects to a set containing a club. -/
theorem project (hrs : r ⊆ s) (h : OnClub s (fun a => p (a ∩ r))) :
    OnClub r p := by
  obtain ⟨o, ho⟩ := h
  refine ⟨o.consequences s, ?_⟩
  intro a ha hc hclosed
  obtain ⟨b, hb, hbc, hbc', rfl⟩ := o.extend_trace s hrs ha hc hclosed
  exact ho b hb hbc hbc'

end OnClub

end UniversalDet.Comparison
