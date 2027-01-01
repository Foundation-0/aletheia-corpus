import V3Becker.Use
namespace V3Becker
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
open UniversalDet.Measure UniversalDet.TA UniversalDet.Boundary V3Reflection
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => κ.toZFSet
local notation "T₀" => Fixed M x

variable {Ω : Cardinal.{0}}

theorem start (j₀ : Integration.Joint Ω D K W) (h : Cutoffs.Measurable W κ)
    (u : OrdNormal W Λ U) :
    let T := U ∩ powers D Λ
    OrdNormal D Λ T ∧
    (∀ V, IsMeasure D Λ V → Boundary.Internal D Λ Λ T V) ∧
    ∃ τ, Next D κ τ ∧ CardinalIn D τ ∧ κ < τ ∧
      ¬ Disintegrates D (CountableIn D Λ) (CountableIn D τ.toZFSet)
        (quasi D Λ) (quasi D τ.toZFSet) (fun z => z ∩ Λ) := by
  obtain ⟨a,b⟩ := trace_normal j₀ h u
  have i := b.2.1.1
  obtain ⟨τ,n⟩ := next_exists j₀.zf i
  have c := n.initial j₀.zf i
  have l := n.above j₀.zf i
  refine ⟨a,?_,τ,n,c,l,(Cutoffs.measurable j₀.zf j₀.dc j₀.ta b c l).2⟩
  intro V v
  have s := j₀.comparisons.2.1 _ i (isOrdinal_toZFSet _) _ _ a.toIsMeasure v
  exact (internal_iff j₀.zf a.toIsMeasure v).mpr ((square_iff j₀.zf a.toIsMeasure v).mp s)

theorem verdicts (j₀ : Integration.Joint Ω D K W) (a : MitchellChoice.Actual D W G)
    (g : Unified.ParameterGames D W) :
    ∃ δ ε H C, V3Main.Bits.Cohen W δ ε H ∧
      let B := extension W H
      V3Main.Split D W B C ∧ D = V3Invariant.J W ∧ V3Invariant.J B = V3Invariant.J C ∧
      V3Invariant.J B ≠ D ∧ Weak.Universal D ∧ Weak.Universal (V3Invariant.J B) ∧
      Weak.Universal (V3Invariant.J C) ∧ UniversalOD W ∧ ¬ UniversalOD B ∧ ¬ UniversalOD C ∧
      V3Main.OneGame B C := by
  obtain ⟨_,_,_,_,δ,ε,H,C,y,s⟩ := V3Main.pair_example j₀ a g
  exact ⟨δ,ε,H,C,y,s,diagram j₀ s⟩

end
end V3Becker
