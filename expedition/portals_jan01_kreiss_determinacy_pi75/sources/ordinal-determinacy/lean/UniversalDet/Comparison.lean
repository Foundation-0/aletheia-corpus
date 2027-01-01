import UniversalDet.ComparisonTower

/-!
# Two-presentation comparison

The systems need only share the available functions and the union of
their club witnesses. There is no requirement that a single stage on one
side contain a whole stage on the other. After proving equality on
canonical functions we compare canonical ordinal subsets separately.
-/

namespace UniversalDet.Comparison

open Set GHFun

universe u v w z y

variable {X : Type u} {I : Type w} {T : Type z} {U : Type y}
  [LinearOrder T] [LinearOrder U] {F : I → GHFun.{u,v} X}

namespace Tower

variable (A : Tower F T) (B : Tower F U) {i j : I}

theorem weak_between (same : A.clubs.allOps = B.clubs.allOps) :
    A.Le i j ↔ B.Le i j := by
  unfold Le
  rw [same]

theorem strict_between (same : A.clubs.allOps = B.clubs.allOps) :
    A.Lt i j ↔ B.Lt i j := by
  unfold Lt
  rw [same]

/-- A function canonical only on the first side has a weak predecessor
canonical only on the second side. The weak decrease need not be strict. -/
theorem change_side (same : A.clubs.allOps = B.clubs.allOps)
    (ha : A.Can i) (hb : ¬ B.Can i) :
    ∃ j, B.Can j ∧ ¬ A.Can j ∧ A.Le j i ∧ ¬ A.Le i j := by
  obtain ⟨t, hi⟩ := B.available i
  obtain ⟨j, hj, cj, hw, hn⟩ := B.comparator hi
  have hji := (B.weak_iff hj hi).mp hw
  have hns : ¬ B.Lt j i := fun h => hn ((B.strict_iff hj hi).mpr h)
  have hrev : ¬ B.Le i j := by
    intro hij
    exact hb ⟨t, hi, B.canonical_of_equiv hj hi cj hji hij⟩
  refine ⟨j, ⟨t, hj, cj⟩, ?_, (A.weak_between B same).mpr hji,
    fun h => hrev ((A.weak_between B same).mp h)⟩
  intro hc
  rcases A.canonical_compare hc ha with hs | h
  · exact hns ((A.strict_between B same).mp hs)
  · exact hrev ((A.weak_between B same).mp h)

/-- Comparing only after the second step forces strict descent on one side. -/
theorem two_steps (same : A.clubs.allOps = B.clubs.allOps)
    (ha : A.Can i) (hb : ¬ B.Can i) :
    ∃ k, A.Can k ∧ ¬ B.Can k ∧ A.Lt k i := by
  obtain ⟨j, hj, hj', _, hij⟩ := A.change_side B same ha hb
  obtain ⟨k, hk, hk', hkj, _⟩ := B.change_side A same.symm hj hj'
  refine ⟨k, hk, hk', (A.canonical_compare hk ha).resolve_right ?_⟩
  intro hik
  exact hij (A.le_transitive hik ((A.weak_between B same).mpr hkj))

theorem transfer (same : A.clubs.allOps = B.clubs.allOps)
    (ha : A.Can i) : B.Can i := by
  by_contra hb
  let D := {k : I // A.Can k ∧ ¬ B.Can k}
  have lower (x : D) : ∃ y : D, A.Lt y.1 x.1 := by
    obtain ⟨j, hj, hj', h⟩ := A.two_steps B same x.2.1 x.2.2
    exact ⟨⟨j, hj, hj'⟩, h⟩
  choose next hnext using lower
  let x : ℕ → D := Nat.rec ⟨i, ha, hb⟩ (fun _ z => next z)
  exact A.no_canonical_descent (fun n => (x n).1) (fun n => (x n).2.1)
    (fun n => hnext (x n))

theorem canonical_between (same : A.clubs.allOps = B.clubs.allOps) :
    A.Can i ↔ B.Can i :=
  ⟨A.transfer B same, B.transfer A same.symm⟩

/-- Useful when the desired comparison is at two particular stages.
The forward and backward implications both include reflection in the
target presentation. -/
theorem canonical_at_stages (same : A.clubs.allOps = B.clubs.allOps)
    {t : T} {b : U} (hi : A.here t i) (hi' : B.here b i) :
    A.canonical t i ↔ B.canonical b i :=
  ⟨fun h => B.canonical_reflect hi' (A.transfer B same ⟨t, hi, h⟩),
   fun h => A.canonical_reflect hi (B.transfer A same.symm ⟨b, hi', h⟩)⟩

end Tower

/-- Either the preimage of S contains a club or its complement does. -/
def Decided (ops : Set (Ops X)) (S : Set Ordinal.{v}) (f : GHFun.{u,v} X) : Prop :=
  ∃ sign : Bool, OnClubUsing ops f.support (fun a => f.eval a ∈ S ↔ sign = true)

theorem decided_iff (ops : Set (Ops X)) (S : Set Ordinal.{v}) (f : GHFun.{u,v} X) :
    Decided ops S f ↔
      OnClubUsing ops f.support (fun a => f.eval a ∈ S) ∨
      OnClubUsing ops f.support (fun a => f.eval a ∉ S) := by
  constructor
  · rintro ⟨b, hb⟩
    cases b with
    | false => exact Or.inr (by simpa using hb)
    | true => exact Or.inl (by simpa using hb)
  · rintro (hp | hn)
    · exact ⟨true, by simpa using hp⟩
    · exact ⟨false, by simpa using hn⟩

/-- The canonical-set criterion of Berkeley 2.1 and 2.13–2.14 stated
using all canonical tests of that stage. Only sets present there qualify. -/
def CanonicalSet (A : Tower F T) (present : T → Set Ordinal.{v} → Prop)
    (t : T) (S : Set Ordinal.{v}) : Prop :=
  present t S ∧ ∀ i, A.here t i → A.canonical t i →
    Decided (A.clubs.ops t) S (F i)

/-- The one-side, small-forcing input is equality of *full* canonical
algebras, as in Berkeley 2.25. No equality across sides is required. -/
structure OrdinalAlgebra (A : Tower F T) where
  present : T → Set Ordinal.{v} → Prop
  oldPreimage : ∀ {t : T} {S : Set Ordinal.{v}} {i : I},
    present t S → A.here t i → ∀ sign : Bool,
    A.clubs.old t (F i).support (fun a => ¬ ((F i).eval a ∈ S ↔ sign = true))
  preserved : ∀ {t b k : T} {S : Set Ordinal.{v}},
    t ≤ b → A.forcingCutoff t b ≤ k → A.large t k →
    (CanonicalSet A present t S ↔ CanonicalSet A present b S)

namespace OrdinalAlgebra

variable {A : Tower F T} {B : Tower F U}
  (L : OrdinalAlgebra A) (R : OrdinalAlgebra B) {S : Set Ordinal.{v}}

theorem along {t b : T} (ht : t ≤ b) :
    CanonicalSet A L.present t S ↔ CanonicalSet A L.present b S := by
  obtain ⟨k, hk, hlarge⟩ := A.unbounded t (A.forcingCutoff t b)
  exact L.preserved ht hk hlarge

theorem between {t : T} {b : U} {i : I} (same : A.clubs.allOps = B.clubs.allOps)
    (hs : L.present t S) (hs' : R.present b S) (hi : A.here t i) (hi' : B.here b i) :
    Decided (A.clubs.ops t) S (F i) ↔ Decided (B.clubs.ops b) S (F i) := by
  apply exists_congr
  intro sign
  exact A.clubs.between B.clubs same
    (L.oldPreimage hs hi sign) (R.oldPreimage hs' hi' sign)

/-- A canonical ordinal set on the left is canonical at *any* right
stage containing it. Individual test functions may require different
left stages. -/
theorem transfer (same : A.clubs.allOps = B.clubs.allOps)
    {t : T} {b : U} (hs : CanonicalSet A L.present t S) (hs' : R.present b S) :
    CanonicalSet B R.present b S := by
  refine ⟨hs', ?_⟩
  intro i hi hc
  obtain ⟨a, ha⟩ := A.available i
  have hci := (A.canonical_at_stages B same ha hi).mpr hc
  have hle := (L.along (S := S) (le_max_left t a)).mp hs
  have hei := A.inclusion (le_max_right t a) ha
  have hcan := A.canonical_up (le_max_right t a) ha hci
  exact (L.between R same hle.1 hs' hei hi).mp (hle.2 i hei hcan)

/-- For any pair of stages the complete canonical algebras agree
whenever the two unions have the same ordinal subsets and witnesses. -/
theorem canonical_between (same : A.clubs.allOps = B.clubs.allOps)
    (common : ∀ s, (∃ t, L.present t s) ↔ ∃ b, R.present b s)
    (t : T) (b : U) :
    CanonicalSet A L.present t S ↔ CanonicalSet B R.present b S := by
  constructor
  · intro hs
    obtain ⟨a, ha⟩ := (common S).mp ⟨t, hs.1⟩
    have hc := L.transfer R same hs ha
    exact (R.along (le_max_left b a)).mpr ((R.along (le_max_right b a)).mp hc)
  · intro hs
    obtain ⟨a, ha⟩ := (common S).mpr ⟨b, hs.1⟩
    have hc := R.transfer L same.symm hs ha
    exact (L.along (le_max_left t a)).mpr ((L.along (le_max_right t a)).mp hc)

end OrdinalAlgebra

end UniversalDet.Comparison
