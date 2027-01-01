import UniversalDet.Comparison
import UniversalDet.World

/-!
# Bounded-name lemmas for the two presentations

Raw evaluation takes an arbitrary set of name/condition pairs with the
usual recursive reading of the first coordinate. Only the membership
equation is used for countable closure. For the comparison of unions we
use closure of a set forcing extension under ordinary evaluation with
parameters it contains. No simultaneous sequence of generic filters is
required to belong to either restoration.
-/

namespace UniversalDet.Comparison

open ZFSet
noncomputable section

universe u v w y

/-- The ordinary raw-name evaluation equation. -/
def Reads (eval : Z → Z → Z) : Prop :=
  ∀ G τ y : Z, y ∈ eval G τ ↔ ∃ σ : Z, ∃ p ∈ G, pair σ p ∈ τ ∧ eval G σ = y

/-- Presentation of an extension by all raw evaluations. -/
def Values (eval : Z → Z → Z) (D G M : Z) : Prop :=
  ∀ x : Z, x ∈ M ↔ ∃ τ ∈ D, eval G τ = x

/-- Closure of the transitive set under evaluation with its own parameters. -/
def ClosedEval (eval : Z → Z → Z) (M : Z) : Prop :=
  ∀ g ∈ M, ∀ n ∈ M, eval g n ∈ M

/-- Closure under actual countable ranges, with countability taken in the
ambient universe. -/
def CountableRanges (M : Z) : Prop :=
  ∀ f : ℕ → Z, (∀ n, f n ∈ M) → ZFSet.range f ∈ M

theorem range_subset_in {M : Z} (h : CountableRanges M) (he : (∅ : Z) ∈ M)
    {a : Set Z} (hc : a.Countable) (hs : a ⊆ (M : Set Z)) :
    ∃ z ∈ M, (z : Set Z) = a := by
  rcases a.eq_empty_or_nonempty with rfl | ha
  · exact ⟨∅, he, by simp⟩
  obtain ⟨g, rfl⟩ := hc.exists_eq_range ha
  exact ⟨_, h g (fun n => hs (Set.mem_range_self n)), ZFSet.coe_range g⟩

/-- Lift each member of a given list to a name, collecting these names
behind one guard. There is no uniform choice in the ground. -/
theorem ranges_of_values {eval : Z → Z → Z} {D G M : Z}
    (read : Reads eval) (hv : Values eval D G M) (pairs : ∀ x ∈ D, ∀ y ∈ D, pair x y ∈ D)
    (hp : ∃ p ∈ G, p ∈ D) (hc : CountableRanges D) : CountableRanges M := by
  intro f hf
  obtain ⟨p, pg, pd⟩ := hp
  choose n hn hval using (fun i => (hv _).mp (hf i))
  let a : ℕ → Z := fun i => pair (n i) p
  refine (hv _).mpr ⟨ZFSet.range a, hc a (fun i => pairs _ (hn i) _ pd), ?_⟩
  ext x
  rw [read, ZFSet.mem_range]
  constructor
  · rintro ⟨σ, q, _, h, e⟩
    obtain ⟨i, hi⟩ := ZFSet.mem_range.mp h
    have hs : n i = σ := (ZFSet.pair_inj.mp hi).1
    exact ⟨i, (hval i).symm.trans ((congrArg (eval G) hs).trans e)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨n i, p, pg, ZFSet.mem_range_self i, hval i⟩

/-- A bounded-name universe inherits countable ranges when each bounded
extension has them and the height has uncountable cofinality. -/
theorem ranges_of_union {T : Type w} [LinearOrder T] {A : T → Z} {W : Z}
    (hW : ∀ x, x ∈ W ↔ ∃ t, x ∈ A t)
    (bounded : ∀ f : ℕ → T, ∃ b, ∀ n, f n ≤ b)
    (hA : ∀ t b, t ≤ b → A t ⊆ A b)
    (hc : ∀ t, CountableRanges (A t)) : CountableRanges W := by
  intro f hf
  choose t ht using (fun n => (hW _).mp (hf n))
  obtain ⟨b, hb⟩ := bounded t
  exact (hW _).mpr ⟨b, hc b f (fun n => hA _ _ (hb n) (ht n))⟩

variable {T : Type w} {U : Type y}

/-- Ordinary bounded extension data for one side of a product. W is a
union of bounded evaluations from D. R is the chain resulting from adding
these same bounded filters over the opposite base V. -/
structure Direction (eval : Z → Z → Z) (D W V : Z) (G R : T → Z) : Prop where
  bounded : ∀ x ∈ W, ∃ t, ∃ τ ∈ D, eval (G t) τ = x
  old : D ⊆ V
  hasFilter : ∀ t, G t ∈ W
  contains : ∀ t, V ⊆ R t
  values : ∀ t, Values eval V (G t) (R t)
  closedEval : ∀ t, ClosedEval eval (R t)

variable {eval : Z → Z → Z} {D W V : Z} {G R : T → Z} {H L : U → Z}

/-- Any evaluation on the left can be read on the right. The chosen
stage only has to contain the name and the parameter filter. -/
theorem Direction.cross (A : Direction eval D W V G R)
    (B : Direction eval D V W H L) {b : U} {x : Z} (hx : x ∈ L b) :
    ∃ t, x ∈ R t := by
  obtain ⟨τ, hτ, rfl⟩ := (B.values b x).mp hx
  obtain ⟨t, σ, hσ, he⟩ := A.bounded τ hτ
  have hr : τ ∈ R t := (A.values t τ).mpr ⟨σ, A.old hσ, he⟩
  exact ⟨t, A.closedEval t _ (A.contains t (B.hasFilter b)) τ hr⟩

theorem common_union (A : Direction eval D W V G R) (B : Direction eval D V W H L)
    (x : Z) : (∃ b, x ∈ L b) ↔ ∃ t, x ∈ R t := by
  constructor
  · rintro ⟨_, h⟩
    exact A.cross B h
  · rintro ⟨_, h⟩
    exact B.cross A h

/-- Transport set-coded data through equality of unions. Decoding must
agree on common arguments, for example via shared countable subsets. -/
theorem common_codes {α : Type*} (same : ∀ x : Z, (∃ b, x ∈ L b) ↔ ∃ t, x ∈ R t)
    (decodes : Z → α → Prop) {left : U → α → Prop} {right : T → α → Prop}
    (hl : ∀ b y, left b y ↔ ∃ x ∈ L b, decodes x y)
    (hr : ∀ t y, right t y ↔ ∃ x ∈ R t, decodes x y)
    (y : α) : (∃ b, left b y) ↔ ∃ t, right t y := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨x, hx, hxy⟩ := (hl b y).mp hb
    obtain ⟨t, ht⟩ := (same x).mp ⟨b, hx⟩
    exact ⟨t, (hr t y).mpr ⟨x, ht, hxy⟩⟩
  · rintro ⟨t, ht⟩
    obtain ⟨x, hx, hxy⟩ := (hr t y).mp ht
    obtain ⟨b, hb⟩ := (same x).mpr ⟨t, hx⟩
    exact ⟨b, (hl b y).mpr ⟨x, hb, hxy⟩⟩

/-- Recover the common witness collection directly from the two
presentations. The operation code should carry its support. -/
theorem common_operations [LinearOrder T] [LinearOrder U] {X : Type u}
    {C : ClubChain X U} {E : ClubChain X T}
    (A : Direction eval D W V G R) (B : Direction eval D V W H L)
    (decode : Z → Ops X → Prop)
    (hl : ∀ b o, o ∈ C.ops b ↔ ∃ x ∈ L b, decode x o)
    (hr : ∀ t o, o ∈ E.ops t ↔ ∃ x ∈ R t, decode x o) :
    C.allOps = E.allOps := by
  ext o
  unfold ClubChain.allOps
  rw [Set.mem_iUnion, Set.mem_iUnion]
  exact common_codes (common_union A B) decode hl hr o

/-- Full ordinal-algebra comparison through bounded evaluations. The
single-side inputs and set-coding interface still have to be discharged
for any proposed restoration. -/
theorem compare_from_names [LinearOrder T] [LinearOrder U] {X : Type u}
    {I : Type*} {F : I → GHFun.{u,v} X} {C : Tower F U} {E : Tower F T}
    (A : Direction eval D W V G R) (B : Direction eval D V W H L)
    (P : OrdinalAlgebra C) (Q : OrdinalAlgebra E)
    (decodeOp : Z → Ops X → Prop) (decodeOrd : Z → Set Ordinal.{v} → Prop)
    (hl : ∀ b o, o ∈ C.clubs.ops b ↔ ∃ x ∈ L b, decodeOp x o)
    (hr : ∀ t o, o ∈ E.clubs.ops t ↔ ∃ x ∈ R t, decodeOp x o)
    (hl' : ∀ b s, P.present b s ↔ ∃ x ∈ L b, decodeOrd x s)
    (hr' : ∀ t s, Q.present t s ↔ ∃ x ∈ R t, decodeOrd x s)
    (b : U) (t : T) (s : Set Ordinal.{v}) :
    CanonicalSet C P.present b s ↔ CanonicalSet E Q.present t s :=
  P.canonical_between Q (common_operations A B decodeOp hl hr)
    (common_codes (common_union A B) decodeOrd hl' hr') b t

end
end UniversalDet.Comparison
