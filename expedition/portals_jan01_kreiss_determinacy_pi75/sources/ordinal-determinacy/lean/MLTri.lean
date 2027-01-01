import Integration.Model

/-! Triangular permutations inside a transitive model of ZF.
    The strict past of each side is enough. A rule need only be definable
    over the model, and the set of parameters is a single set code.
    Binary words are subsets of their ordinal length. -/
namespace UniversalDet.MitchellChoice.Tri
noncomputable section
open ZFSet Forcing
abbrev Rule := Z → Z → Z → Z → Z → Prop
variable {T : Rule} {M t I K X X' Y Y' i j : Z}

def Coded (T : Rule) : Prop := ∀ {α : Type} (t i x y : α),
  Expressible (fun M v => T M (v t) (v i) (v x) (v y))

def Agree (I X Y : Z) := ∀ i ∈ I, i ∈ X ↔ i ∈ Y

def LocalRule (T : Rule) (M t K : Z) : Prop :=
  ∀ i ∈ K, ∀ X ∈ M, ∀ X' ∈ M, ∀ Y ∈ M, ∀ Y' ∈ M,
    Agree i X X' → Agree i Y Y' → (T M t i X Y ↔ T M t i X' Y')

def Rel (T : Rule) (M t I X Y : Z) :=
  ∀ i ∈ I, i ∈ Y ↔ (i ∈ X ↔ ¬ T M t i X Y)

def back (T : Rule) : Rule := fun M t i y x => T M t i x y

theorem coded_back (c : Coded T) : Coded (back T) := fun t i y x => c t i x y

theorem local_back (h : LocalRule T M t K) : LocalRule (back T) M t K :=
  fun i hi y hy u hu x hx v hv a b => h i hi x hx v hv y hy u hu b a

theorem reverse (h : Rel T M t I X Y) : Rel (back T) M t I Y X := by
  intro i hi
  have e := h _ hi
  unfold back
  tauto

theorem restrict (h : Rel T M t K X Y) (s : I ⊆ K) : Rel T M t I X Y :=
  fun i hi => h i (s hi)

theorem agree (o : I.IsOrdinal) (sub : I ⊆ K) (u : LocalRule T M t K)
    (x : X ∈ M) (z : X' ∈ M) (y : Y ∈ M) (w : Y' ∈ M)
    (r : Rel T M t I X Y) (s : Rel T M t I X' Y') (a : Agree I X X') :
    Agree I Y Y' := by
  intro i
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    intro hi
    have q := o.isTransitive _ hi
    have v := u i (sub hi) X x X' z Y y Y' w (fun j hj => a j (q hj))
      (fun j hj => ih j hj (q hj))
    rw [r i hi,s i hi,a i hi,v]

theorem unique (o : I.IsOrdinal) (sub : I ⊆ K) (u : LocalRule T M t K)
    (x : X ∈ M) (y : Y ∈ M) (z : Y' ∈ M) (b : Y ⊆ I) (d : Y' ⊆ I)
    (r : Rel T M t I X Y) (s : Rel T M t I X Y') : Y = Y' := by
  have e := agree o sub u x x y z r s (fun _ _ => Iff.rfl)
  ext i
  exact ⟨fun k => (e i (b k)).mp k, fun k => (e i (d k)).mpr k⟩

theorem rel_code {α : Type} (c : Coded T) (t i x y : α) :
    Expressible (fun M v => Rel T M (v t) (v i) (v x) (v y)) := by
  unfold Rel
  apply Expressible.boundedAll
  apply Expressible.iff
  · apply Expressible.member
  apply Expressible.iff
  · apply Expressible.member
  apply Expressible.neg
  exact c _ _ _ _

def nextBit (T : Rule) (M t X i : Z) :=
  ∃ z ∈ M, Rel T M t i X z ∧ (i ∈ X ↔ ¬ T M t i X z)

theorem bit_code (c : Coded T) :
    Expressible (fun M (v : Option (Fin 2) → Z) => nextBit T M (v (some 0)) (v (some 1))
      (v none)) := by
  unfold nextBit
  apply Expressible.bound
  apply Expressible.conj
  · apply rel_code c
  apply Expressible.iff
  · apply Expressible.member
  apply Expressible.neg
  exact c _ _ _ _

/-- At stage I use Separation on I to read the unique earlier solutions.
    This avoids any external choice of a recursion graph. -/
theorem solve (m : ModelsZF M) (ht : t ∈ M) (o : I.IsOrdinal) (hi : I ∈ M)
    (sub : I ⊆ K) (c : Coded T) (u : LocalRule T M t K) (x : X ∈ M) :
    ∃ Y ∈ M, Y ⊆ I ∧ Rel T M t I X Y := by
  induction I using ZFSet.mem_wf.induction with
  | h I ih =>
    let Y := I.sep (nextBit T M t X)
    have y : Y ∈ M := (bit_code c).sep m hi ![t,X] (by
      intro b; fin_cases b; exact ht; exact x)
    refine ⟨Y,y,sep_subset,?_⟩
    intro i
    induction i using ZFSet.mem_wf.induction with
    | h i prev =>
      intro a
      have q := o.isTransitive _ a
      have s : i ⊆ K := fun _ h => sub (q h)
      have r : Rel T M t i X Y := fun j hj => prev j hj (q hj)
      have e (z : Z) (hz : z ∈ M) (v : Rel T M t i X z) :
          T M t i X z ↔ T M t i X Y :=
        u i (sub a) X x X x z hz Y y (fun _ _ => Iff.rfl)
          (agree (o.mem a) s u x x hz y v r (fun _ _ => Iff.rfl))
      rw [show i ∈ Y ↔ nextBit T M t X i from mem_sep.trans (and_iff_right a)]
      constructor
      · rintro ⟨z,hz,v,b⟩
        rwa [← e z hz v]
      intro b
      obtain ⟨z,hz,_,v⟩ := ih i a (o.mem a) (m.trans _ hi a) s
      exact ⟨z,hz,v,by rwa [e z hz v]⟩

#print axioms solve
#print axioms agree
end
end UniversalDet.MitchellChoice.Tri
