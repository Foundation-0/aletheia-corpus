import MLRecover

/-! Apply the projection and the binary quotient to the actual restoration. -/
namespace UniversalDet.MitchellChoice
noncomputable section
open ZFSet Iteration Forcing Search.Code Search.Code.Collapse Tri Stages TA
variable {D W G M L g : Z} {i κ : Ord}

structure BinaryStage (D W G : Z) (i κ : Ord) (M g : Z) : Prop where
  index : i.toZFSet ∈ D
  size : row D i = κ
  origin : ∃ L, Generic (pre D G i) (Cut.Q (pre D G i) κ (row D (i+1)))
    (reverse (Cut.Q (pre D G i) κ (row D (i+1)))) L ∧
    pre D G (i+1) = extension (pre D G i) L ∧
    M = extension (pre D G i) (L ∩ Cut.R (pre D G i) κ (row D (i+1))) ∧
    g = Cut.branch (pre D G i) L κ (row D (i+1))
  below : D ⊆ M
  model : ModelsZF M
  card : CardinalIn M κ
  gen : TreeGen M κ.toZFSet g
  result : extension M g = pre D G (i+1)
  inside : extension M g ⊆ W
  all : ∀ X ∈ powers W κ.toZFSet, X ∈ extension M g

namespace Actual
variable (a : Actual D W G)
include a

theorem binaryAt (hi : i.toZFSet ∈ D) (c : CardinalIn W κ) (eq : row D i = κ) :
    ∃ M g, BinaryStage D W G i κ M g := by
  subst κ
  have z := a.run.basis.model
  have hj : (i+1).toZFSet ∈ D := by
    rw [Ordinal.toZFSet_add_one]
    exact z.adjoin hi hi
  have v := (a.run.built hi).success
  have b := v.ctx.base
  have k := a.stage hi
  have r : Columns.Ready (pre D G i) (row D i) (row D (i+1)) :=
    (v.level _ k).ready (b.zf k) (b.ground k (a.run.built hj).success.ctx.row)
      (a.inc (Order.lt_succ _) hj)
  obtain ⟨L,l,u⟩ := a.factor hj
  have short : ∀ I ∈ (row D i).toZFSet, ∀ X ∈ extension (pre D G i) L, X ⊆ I →
      X ∈ pre D G i := by
    intro I h X hx sub
    obtain ⟨β,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    rcases (show (0 : Ord) ≤ β from bot_le).eq_or_lt with e|t
    · subst β
      have ex : X = ∅ := by
        ext x
        simp only [notMem_empty,iff_false]
        intro f
        have d := sub f
        simp at d
      exact ex.symm ▸ r.model.empty
    exact a.shortSubset hi (z.trans _ v.ctx.row h) lt t (a.preSub hj (u.symm ▸ hx)) sub
  obtain ⟨inc,m,t,e⟩ := Cut.split r l rfl short
  have low := fun {x : Z} (h : x ∈ D) => inc (b.ground k h)
  have extent := e.symm.trans u.symm
  have w := a.preSub hj
  have inW : extension _ _ ⊆ W := extent.symm ▸ w
  have model := Base.mk m (ground m (inc r.row) (isOrdinal_toZFSet _))
  have smaller := model.ground t
  refine ⟨_,_,hi,rfl,⟨L,l,u,rfl,rfl⟩,fun _ x => low x,m,⟨inc r.row,?_⟩,t,extent,inW,?_⟩
  · rintro β lt ⟨f,hf,a,d⟩
    exact c.2 β lt ⟨f,inW (smaller hf),a,d⟩
  intro X h
  rw [extent]
  exact a.capture hi (mem_powers.mp h).1 (mem_powers.mp h).2

theorem binary (c : CardinalIn W κ) (reg : RegularBound W κ) (big : Ordinal.omega0 < κ) :
    ∃ i ≤ κ, ∃ M g, BinaryStage D W G i κ M g := by
  obtain ⟨i,h,e⟩ := a.hit c reg big
  have hi : i.toZFSet ∈ D := by
    rcases h.eq_or_lt with rfl|t
    · exact a.ords _ c.1
    exact a.run.basis.model.trans _ (a.ords _ c.1) (Ordinal.toZFSet_mem_toZFSet_iff.mpr t)
  exact ⟨i,h,a.binaryAt hi c e⟩

theorem reduction (c : CardinalIn W κ) (reg : RegularBound W κ) (big : Ordinal.omega0 < κ) :
    ∃ i ≤ κ, ∃ M g, BinaryStage D W G i κ M g ∧
      ∃ F ∈ M, Grid κ.toZFSet F ∧ ∃ A ∈ W, IsFunc κ.toZFSet (powers W κ.toZFSet) A ∧
        ∀ B ∈ W, B.Nonempty → TailFamily W κ.toZFSet B →
          StemTransfer M W κ.toZFSet F B g →
          AllVerdicts W κ.toZFSet A B ∧
          ∃ b ∈ W, IsFunc (powers W κ.toZFSet) B b ∧ Bounds.Injects (powers W κ.toZFSet) B b ∧
            ∀ z U, pair z U ∈ b → Verdict κ.toZFSet A U z := by
  obtain ⟨i,h,M,g,s⟩ := a.binary c reg big
  exact ⟨i,h,M,g,s,patterns_of_transfer s.model a.zfc s.card big.le reg s.gen s.inside s.all⟩

#print axioms binary
#print axioms reduction
end Actual
end
end UniversalDet.MitchellChoice
