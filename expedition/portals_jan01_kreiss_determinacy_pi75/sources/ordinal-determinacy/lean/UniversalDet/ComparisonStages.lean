import UniversalDet.ComparisonGH

/-!
# Stage-relative club tests

An admitted operation represents a club witness available in a particular
stage. Its closure conditions are evaluated on actual countable subsets of
the support, so applying this representation to transitive models requires
agreement on those arguments. Quantification over witnesses stays relative
to the stage.

Here the only persistence input is the ordinary upward preservation of
stationarity on old sets. A positive test at the union is reflected to the
earliest relevant stage, even when the witness itself appeared later.
-/

namespace UniversalDet.Comparison

open Set

universe u v w

variable {X : Type u} {T : Type w}

def OnClubUsing (ops : Set (Ops X)) (s : Set X) (p : Set X → Prop) : Prop :=
  ∃ o ∈ ops, ∀ a : Set X, a ⊆ s → a.Countable → o.Closed s a → p a

def StationaryUsing (ops : Set (Ops X)) (s : Set X) (p : Set X → Prop) : Prop :=
  ∀ o ∈ ops, ∃ a : Set X, a ⊆ s ∧ a.Countable ∧ o.Closed s a ∧ p a

theorem OnClubUsing.external {ops : Set (Ops X)} {s : Set X} {p : Set X → Prop}
    (h : OnClubUsing ops s p) : OnClub s p := by
  obtain ⟨o, _, ho⟩ := h
  exact ⟨o, ho⟩

theorem OnClubUsing.enlarge {ops ops' : Set (Ops X)} {s : Set X} {p : Set X → Prop}
    (h : OnClubUsing ops s p) (hsub : ops ⊆ ops') : OnClubUsing ops' s p := by
  obtain ⟨o, h₁, h₂⟩ := h
  exact ⟨o, hsub h₁, h₂⟩

theorem not_onClubUsing {ops : Set (Ops X)} {s : Set X} {p : Set X → Prop} :
    ¬ OnClubUsing ops s p ↔ StationaryUsing ops s (fun a => ¬ p a) := by
  classical
  constructor
  · intro hn o ho
    by_contra he
    apply hn
    refine ⟨o, ho, fun a ha hc hcl => ?_⟩
    by_contra hp
    exact he ⟨a, ha, hc, hcl, hp⟩
  · rintro h ⟨o, ho, hw⟩
    obtain ⟨a, ha, hc, hcl, hp⟩ := h o ho
    exact hp (hw a ha hc hcl)

/-- Witnesses, old predicates and ordinary stationarity preservation.
The predicate argument to old is understood on countable subsets of s. -/
structure ClubChain (X : Type u) (T : Type w) [LinearOrder T] where
  ops : T → Set (Ops X)
  old : T → Set X → (Set X → Prop) → Prop
  growing : Monotone ops
  preserve : ∀ {t b : T} {s : Set X} {p : Set X → Prop}, t ≤ b →
    old t s p → StationaryUsing (ops t) s p → StationaryUsing (ops b) s p

namespace ClubChain

variable [LinearOrder T]

def allOps (C : ClubChain X T) : Set (Ops X) := ⋃ t, C.ops t

/-- Transfer from the whole presentation down to a stage. The common union
does not need an internal club filter, just its collection of witnesses. -/
theorem reflected (C : ClubChain X T) {t : T} {s : Set X} {p : Set X → Prop}
    (ho : C.old t s (fun a => ¬ p a)) :
    OnClubUsing (C.ops t) s p ↔ OnClubUsing C.allOps s p := by
  constructor
  · exact fun h => h.enlarge (Set.subset_iUnion C.ops t)
  · intro h
    by_contra hn
    obtain ⟨o, ho', hw⟩ := h
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp ho'
    have hs := C.preserve (le_max_left t b) ho (not_onClubUsing.mp hn)
    obtain ⟨a, ha, hc, hcl, hp⟩ := hs o (C.growing (le_max_right t b) hb)
    exact hp (hw a ha hc hcl)

/-- Transfer a test between arbitrary stages on the two presentations. -/
theorem between {U : Type*} [LinearOrder U] (C : ClubChain X T) (D : ClubChain X U)
    (same : C.allOps = D.allOps) {t : T} {u : U} {s : Set X} {p : Set X → Prop}
    (hc : C.old t s (fun a => ¬ p a)) (hd : D.old u s (fun a => ¬ p a)) :
    OnClubUsing (C.ops t) s p ↔ OnClubUsing (D.ops u) s p := by
  rw [C.reflected hc, D.reflected hd, same]

end ClubChain

namespace GHFun

def RelUsing (ops : Set (Ops X)) (R : Ordinal.{v} → Ordinal.{v} → Prop)
    (f g : GHFun.{u,v} X) : Prop :=
  OnClubUsing ops (f.support ∪ g.support) (fun a => R (f.eval a) (g.eval a))

abbrev WeakUsing (ops : Set (Ops X)) (f g : GHFun.{u,v} X) : Prop :=
  RelUsing ops (· ≤ ·) f g

abbrev StrictUsing (ops : Set (Ops X)) (f g : GHFun.{u,v} X) : Prop :=
  RelUsing ops (· < ·) f g

theorem strict_external {ops : Set (Ops X)} {f g : GHFun.{u,v} X}
    (h : StrictUsing ops f g) : Strict f g :=
  OnClubUsing.external h

/-- Alternative to the common-seed argument when all countable arguments
on the supports are shared with the exterior. -/
theorem no_descent_using (ops : Set (Ops X)) (z : ℕ → GHFun.{u,v} X)
    (h : ∀ n, StrictUsing ops (z (n+1)) (z n)) : False :=
  no_descent z fun n => strict_external (h n)

end GHFun

end UniversalDet.Comparison
