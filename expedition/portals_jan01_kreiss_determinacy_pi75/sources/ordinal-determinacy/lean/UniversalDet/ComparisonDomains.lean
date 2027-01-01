import UniversalDet.ComparisonNames

/-!
# Exhaustive function domain for the two presentations

Graphs are coded by actual ZFSet pairs. The common index type consists
of *all* decoded supported functions in the left union. The right union
is proved to supply exactly the same functions. The conclusion quantifies
over all functions in each individual stage without an indexing premise.
-/

namespace UniversalDet.Comparison.Domains

open ZFSet
noncomputable section

universe w y

abbrev Func := GHFun.{1,0} Z

def ordinalCode (x : Z) (s : Set Ordinal.{0}) : Prop :=
  (∀ z ∈ x, z.IsOrdinal) ∧ ∀ α : Ordinal.{0}, α ∈ s ↔ α.toZFSet ∈ x

/-- Countable inputs are actual subsets of the support, and values are
represented by von Neumann ordinals. -/
def functionCode (x : Z) (f : Func) : Prop :=
  ∃ S g : Z, x = pair S g ∧ (S : Set Z) = f.support ∧
    ∀ e : Z, e ∈ g ↔ ∃ a : Set Z, a ⊆ f.support ∧ a.Countable ∧
      e = pair (ZFSet.sep (· ∈ a) S) (f.eval a).toZFSet

/-- The operation is empty off the finite inputs of the coded support.
Its positive table contains exactly the input-output pairs. -/
def operationCode (x : Z) (o : Ops Z) : Prop :=
  ∃ S g : Z, x = pair S g ∧
    (∀ a : Set Z, ∀ v ∈ o.val a, a.Finite ∧ a ⊆ (S : Set Z) ∧ v ∈ S) ∧
    ∀ e : Z, e ∈ g ↔ ∃ a : Set Z, ∃ v ∈ o.val a, e = pair (ZFSet.sep (· ∈ a) S) v

def here (M : Z) (f : Func) : Prop := ∃ x ∈ M, functionCode x f

variable {T : Type w} {U : Type y}

/-- Every supported function coded at a stage is included. -/
def Index (L : U → Z) := {f : Func // ∃ b, here (L b) f}

def read (L : U → Z) (i : Index L) : Func := i.val

variable {eval : Z → Z → Z} {D W V : Z} {G R : T → Z} {H L : U → Z}

theorem common_functions (A : Direction eval D W V G R) (B : Direction eval D V W H L)
    (f : Func) : (∃ b, here (L b) f) ↔ ∃ t, here (R t) f :=
  common_codes (common_union A B) functionCode (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) f

variable [LinearOrder T] [LinearOrder U]

/-- Existing stage tables must be interpreted by these precise codes.
Can is the ambient description of the stage's canonical functions. -/
structure Interprets {I : Type*} {F : I → Func} {C : Tower F T}
    (P : OrdinalAlgebra C) (M : T → Z) (Can : T → Func → Prop) : Prop where
  operations : ∀ t o, o ∈ C.clubs.ops t ↔ ∃ x ∈ M t, operationCode x o
  ordinals : ∀ t s, P.present t s ↔ ∃ x ∈ M t, ordinalCode x s
  functions : ∀ t i, C.here t i ↔ here (M t) (F i)
  canon : ∀ t i, C.here t i → (C.canonical t i ↔ Can t (F i))

def allTests (M : Z) (Can : Func → Prop) (ops : Set (Ops Z))
    (s : Set Ordinal.{0}) : Prop :=
  (∃ x ∈ M, ordinalCode x s) ∧
    ∀ f : Func, here M f → Can f → Decided ops s f

omit [LinearOrder U] in
theorem tests_iff {M : T → Z} {Can : T → Func → Prop} {C : Tower (read L) T}
    {P : OrdinalAlgebra C} (h : Interprets P M Can)
    (cover : ∀ f, (∃ t, here (M t) f) → ∃ b, here (L b) f)
    (t : T) (s : Set Ordinal.{0}) :
    CanonicalSet C P.present t s ↔ allTests (M t) (Can t) (C.clubs.ops t) s := by
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨(h.ordinals t s).mp hs, ?_⟩
    intro f hf hc
    let i : Index L := ⟨f, cover _ ⟨t, hf⟩⟩
    have hi := (h.functions t i).mpr hf
    exact ht i hi ((h.canon t i hi).mpr hc)
  · rintro ⟨hs, ht⟩
    exact ⟨(h.ordinals t s).mpr hs, fun i hi hc =>
      ht _ ((h.functions t i).mp hi) ((h.canon t i hi).mp hc)⟩

/-- The only domain in the test quantifier is that of *all* actual
countable-subset functions coded by the respective stage. -/
theorem compare_all {C : Tower (read L) U} {E : Tower (read L) T}
    (A : Direction eval D W V G R) (B : Direction eval D V W H L)
    {P : OrdinalAlgebra C} {Q : OrdinalAlgebra E}
    {CanL : U → Func → Prop} {CanR : T → Func → Prop}
    (hL : Interprets P L CanL) (hR : Interprets Q R CanR)
    (b : U) (t : T) (s : Set Ordinal.{0}) :
    allTests (L b) (CanL b) (C.clubs.ops b) s ↔
      allTests (R t) (CanR t) (E.clubs.ops t) s := by
  rw [← tests_iff hL (fun _ h => h), ← tests_iff hR (fun f => (common_functions A B f).mpr)]
  exact compare_from_names A B P Q operationCode ordinalCode hL.operations hR.operations
    hL.ordinals hR.ordinals b t s

end
end UniversalDet.Comparison.Domains
