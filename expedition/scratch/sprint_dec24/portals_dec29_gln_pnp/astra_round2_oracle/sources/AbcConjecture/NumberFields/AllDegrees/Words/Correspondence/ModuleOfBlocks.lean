import AbcConjecture.NumberFields.AllDegrees.Words.Correspondence.Statement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointDictionary
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcFoundations.WittJets.WittPolynomials AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb ResData)

theorem moduleOfBlocks : ModuleOfBlocks := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E P s hMM hBO hp2 hdep hcont hunif hok
  obtain ⟨d, c, hev⟩ := hBO p W n ζ ξ κ l dep E s hp2 hdep hcont hunif
  obtain ⟨D, ⟨u, hu⟩, hmod⟩ := (hev.and (hMM p (Var dep) (blockOrder₂ dep) W.M κ d.geo P hok c)).exists
  obtain ⟨m, hm⟩ := hmod u
  refine ⟨d, D, m, fun y hy x hx T hT d' a ha => ?_⟩
  refine hm x (above dep T) _ hT (fun b => ?_) d' a ha
  exact hu y hy x hx (above dep T) b
