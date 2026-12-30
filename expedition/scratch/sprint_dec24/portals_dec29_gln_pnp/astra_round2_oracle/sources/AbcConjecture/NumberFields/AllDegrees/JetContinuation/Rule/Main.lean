import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.LawsStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.TorusStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

theorem systemRuleOf_of (data : RuleDataExists) (carr : CarrierSpec) (move : RuleMoveOf) (base : RuleBase)
    (congr : RuleCongr) (equi : RuleEquivariant) (names : NameMapExtends) (pull : RulePull) (keeps : TorusKeeps)
    (tmove : TorusMove) (fresh : RuleFresh) (shear : CombShear) (second : RuleSecond) (hypZ : HypZeta)
    (lvl : TorusLevelMove) : SystemRuleOf := by
  intro _ ren lines p _ _ W _ D S U lam m hU hI ok
  have mv' : RuleMove := move ren
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨ruleOf R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base carr p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a hZ hLZ hw
    exact pull carr mv' names p W D S U lam m hU hI ok R Z L w a hZ hLZ hw
  · intro A σ _ _ _ Z w a g hZ hw
    exact equi carr mv' p W D S U lam m hU hI ok R Z w a g hZ hw
  · intro A σ _ _ _ Z w w' a hZ hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a hZ hw hc
  · intro A _ _ Z l hZ
    have e0 : (1 : FinitaryGLZModPow p m).1 (eA 0) = eA 0 := rfl
    have e1 : mv (1 : FinitaryGLZModPow p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, variableMap₂ (carrier m Z) (fm (Function.Embedding.refl ℕ) ((1 : FinitaryGLZModPow p m).1 (eA (nameOf A k)))) = Z k :=
      carr p m Z hZ
    exact ⟨_, keeps p W D S U lam m hU hI ok R Z _ 1 l hZ e0 e1 spec,
      tmove carr mv' p W D S U lam m hU hI ok R Z _ 1 l hZ e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' hZ hZ'
    exact fresh carr mv' keeps tmove hypZ lvl p W D S U lam m hU hI ok R Z Z' hZ hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact shear p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second carr mv' keeps tmove hypZ lvl p W D S U lam m hU hI ok R ι i l c hc

end AbcNumberFields.DegreeFree.Continued
