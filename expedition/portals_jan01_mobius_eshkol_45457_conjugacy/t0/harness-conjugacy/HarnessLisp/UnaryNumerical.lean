import HarnessLisp.UnaryTheorem30
import HarnessLisp.DataCircuit

/-! Natural-number interfaces for the unary reduction. Inputs and
    outputs of a recursive circuit use the fixed enumeration of binary
    trees. A computation succeeds on exactly its valid output records. -/
namespace HarnessLisp.Unary.Numerical
open DataFlow RichTree RichTree.X TreeOrder

abbrev Relation := Nat → Nat → Nat → Prop

def Partial (F : Relation) : Prop :=
  ∃ b, ∀ p x y, F p x y ↔ Flow.Executes b (enum p) (enum x) nil (enum y) nil

def Computable (f : Nat → Nat) : Prop :=
  ∃ b, ∀ x, Flow.Executes b (enum x) nil nil (enum (f x)) nil

def Godel (U : Relation) : Prop :=
  Partial U ∧ ∀ F, Partial F → ∃ c, Computable c ∧ ∀ p x y, U (c p) x y ↔ F p x y

/-- A permutation of natural numbers, given only in the forward direction. -/
def Theorem30 : Prop :=
  ∀ {U V : Relation}, Godel U → Godel V →
    ∃ f, Computable f ∧ Function.Injective f ∧ (∀ y, ∃ x, f x = y) ∧
      ∀ p x y, U p x y ↔ V (f p) (f x) (f y)

private noncomputable def number (x : X) := Classical.choose (covers x)

private theorem enum_number (x : X) : enum (number x) = x :=
  Classical.choose_spec (covers x)

private theorem number_enum (n : Nat) : number (enum n) = n :=
  TreeOrder.injective (enum_number (enum n))

/-- A binary graph on numbered trees is partial computable exactly
    when a data program computes it on pairs of trees. -/
theorem partial_iff (F : Relation) : Partial F ↔
    ∃ G, Program G ∧ ∀ p x y, F p x y ↔ G (cell (enum p) (enum x)) (enum y) := by
  constructor
  · rintro ⟨b, law⟩
    have prep := Total.pair .fst (.pair .snd (.lit nil))
    have read := Program.branch .copy (.base .stop)
      (.branch .snd (.total .fst) (.base .stop))
    have spec (z y : X) :
        (if z = nil then Flow.Step .stop .stop z y
          else if r z = nil then l z = y else Flow.Step .stop .stop z y) ↔ z = cell y nil := by
      cases z with
      | nil => simp only [if_true, reduceCtorEq]; constructor <;> intro a <;> cases a
      | cell x t =>
        cases t with
        | nil => simp only [reduceCtorEq, if_false, l, r, if_true, X.cell.injEq, and_true]
        | cell a c =>
          simp only [reduceCtorEq, if_false, r]
          constructor <;> intro h <;> cases h
    refine ⟨_, .comp (.comp (.total prep) (.base b)) read, fun p x y => ?_⟩
    simp only [law, Flow.Executes, spec, exists_eq_left', exists_eq_right]
    rfl
  · rintro ⟨G, hg, law⟩
    let R : Run := fun s p _ y t => G (cell p s) y ∧ nil = t
    have eff : DataFlow.Effective R := by
      have work := Program.comp (.total (.pair .fst (.comp .snd .fst))) hg
      refine ⟨_, .pair work (.total (.lit nil)), fun s p x y t => ?_⟩
      simp only [R, Action, l, r, X.cell.injEq, exists_eq_left', exists_eq_right, ← and_assoc]
    obtain ⟨b, e⟩ := DataInternal.computed_of_effective eff
    refine ⟨b, fun p x y => ?_⟩
    rw [← e]
    simp only [R, law, and_true]

private theorem computable_iff {f : Nat → Nat} {g : X → X}
    (e : ∀ n, enum (f n) = g (enum n)) : Computable f ↔ Total g := by
  constructor
  · rintro ⟨b, law⟩
    have full : Total (fun x => cell (g x) nil) := by
      apply Total.circuit b (.pair .copy (.lit (cell nil nil)))
      intro x
      obtain ⟨n, rfl⟩ := covers x
      rw [← e]
      exact law n
    exact full.comp .fst
  · intro h
    have pf : Partial (fun n _ y => g (enum n) = enum y) :=
      (partial_iff _).mpr ⟨_, .total (.comp .fst h), fun _ _ _ => Iff.rfl⟩
    obtain ⟨b, law⟩ := pf
    exact ⟨b, fun x => (law x 0 (f x)).mp (e x).symm⟩

theorem godel_iff {F : Relation} {U : Graph}
    (e : ∀ p x y, F p x y ↔ U (enum p) (enum x) (enum y)) : Godel F ↔ Unary.Godel U := by
  constructor
  · rintro ⟨eff, univ⟩
    obtain ⟨E, he, app⟩ := (partial_iff _).mp eff
    constructor
    · refine ⟨_, he, fun p x y => ?_⟩
      obtain ⟨a, rfl⟩ := covers p
      obtain ⟨b, rfl⟩ := covers x
      obtain ⟨c, rfl⟩ := covers y
      exact (e a b c).symm.trans (app ..)
    · intro G hg
      let H : Relation := fun p x y => G (cell (enum p) (enum x)) (enum y)
      obtain ⟨f, tf, law⟩ := univ H ((partial_iff _).mpr ⟨_, hg, fun _ _ _ => Iff.rfl⟩)
      let g := fun z => enum (f (number z))
      have maps (n : Nat) : enum (f n) = g (enum n) := by simp only [g, number_enum]
      refine ⟨_, (computable_iff maps).mp tf, fun p x y => ?_⟩
      obtain ⟨a, rfl⟩ := covers p
      obtain ⟨b, rfl⟩ := covers x
      obtain ⟨c, rfl⟩ := covers y
      rw [← maps, ← e, law]
  · rintro ⟨⟨_, he, app⟩, univ⟩
    refine ⟨(partial_iff _).mpr ⟨_, he, fun p x y => (e p x y).trans (app ..)⟩, ?_⟩
    intro H ph
    obtain ⟨G, hg, eval⟩ := (partial_iff _).mp ph
    obtain ⟨g, tg, law⟩ := univ G hg
    let f := fun n => number (g (enum n))
    have maps (n : Nat) : enum (f n) = g (enum n) := enum_number _
    refine ⟨_, (computable_iff maps).mpr tg, fun p x y => ?_⟩
    rw [e, maps, law, eval]

private def numbered (U : Graph) : Relation :=
  fun p x y => U (enum p) (enum x) (enum y)

private noncomputable def onTrees (F : Relation) : Graph :=
  fun p x y => F (number p) (number x) (number y)

/-- Transport the complete existence statement, including both
    Gödel hypotheses and the computability of the permutation. -/
theorem theorem30_iff : Theorem30 ↔ Unary.Theorem30 := by
  constructor
  · intro vs U V u v
    have numbered_godel (W : Graph) : Godel (numbered W) ↔ Unary.Godel W :=
      godel_iff (fun _ _ _ => Iff.rfl)
    obtain ⟨f, tf, inj, onto, law⟩ := vs ((numbered_godel U).mpr u) ((numbered_godel V).mpr v)
    let g := fun z => enum (f (number z))
    have maps (n : Nat) : enum (f n) = g (enum n) := by simp only [g, number_enum]
    refine ⟨_, (computable_iff maps).mp tf, ?_, ?_, ?_⟩
    · intro x y eq
      have same := congrArg enum (inj (TreeOrder.injective eq))
      simpa only [enum_number] using same
    · intro y
      obtain ⟨n, rfl⟩ := covers y
      obtain ⟨x, rfl⟩ := onto n
      exact ⟨_, (maps x).symm⟩
    · intro p x y
      obtain ⟨a, rfl⟩ := covers p
      obtain ⟨b, rfl⟩ := covers x
      obtain ⟨c, rfl⟩ := covers y
      rw [← maps, ← maps, ← maps]
      exact law a b c
  · intro vs F G u v
    have e (H : Relation) (p x y) : H p x y ↔ onTrees H (enum p) (enum x) (enum y) := by
      simp only [onTrees, number_enum]
    obtain ⟨g, tg, inj, onto, law⟩ := vs ((godel_iff (e F)).mp u) ((godel_iff (e G)).mp v)
    let f := fun n => number (g (enum n))
    have maps (n : Nat) : enum (f n) = g (enum n) := enum_number _
    refine ⟨_, (computable_iff maps).mpr tg, ?_, ?_, ?_⟩
    · intro x y eq
      have same := congrArg enum eq
      rw [maps, maps] at same
      exact TreeOrder.injective (inj same)
    · intro y
      obtain ⟨x, hit⟩ := onto (enum y)
      obtain ⟨n, rfl⟩ := covers x
      exact ⟨n, TreeOrder.injective ((maps n).trans hit)⟩
    · intro p x y
      rw [e F, e G, maps, maps, maps, law]

end HarnessLisp.Unary.Numerical
