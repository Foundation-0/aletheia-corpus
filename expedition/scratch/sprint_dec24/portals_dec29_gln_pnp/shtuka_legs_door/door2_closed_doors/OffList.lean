import AbcConjecture.NumberFields.Statement.Explicit
import ZilberPink.AbelianType.Statements.ZilberPink
import ZilberPink.ShimuraEffective.Statement
import ZilberPink.Tori.Statement
import ZilberPink.EllipticPowers.Statement
import ZilberPink.UniversalFamily.Statement
import Standalone

open Lean AbcVojtaHyperbolicity
set_option pp.fullNames true
set_option pp.maxSteps 200000
set_option pp.proofs false
set_option pp.deepTerms true
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem DoorTwo.abc_iff : AbcFoundations.AbcConjecture ↔ AbcOverIntegers := by
  constructor
  · intro εall ε hε
    obtain ⟨K, hK⟩ := εall ε hε
    refine ⟨K, fun a b c ha hb hc he => ?_⟩
    simpa only [natRadical, Nat.radical_eq_prod_primeFactors] using hK a b c ha hb he hc
  · intro εall ε hε
    obtain ⟨K, hK⟩ := εall ε hε
    refine ⟨K, fun a b c ha hb he hc => ?_⟩
    simpa only [natRadical, Nat.radical_eq_prod_primeFactors] using hK a b c ha hb hc he

theorem DoorTwo.hall_from_tower (towerBound : AbcQTower) {k x y d : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (co : x.Coprime y)
    (gap : x^3 + d = y^2 ∨ y^2 + d = x^3) :
    (max (x^3) (y^2))^k ≤ (tower 10 (2^15 * (k+6)) ^ (k+5))^6 * d^(6*(k+6)) := by
  apply DoorTwo.hallGap _ hx hy hd co gap
  apply DoorTwo.fromRealBound (by omega)
  have h := towerBound (k+4)
  rw [show (↑(k+4 : ℕ) : ℝ) + 1 = ↑(k+5 : ℕ) by push_cast; ring] at h
  exact h

#print axioms DoorTwo.abc_iff
#print axioms DoorTwo.hall_from_tower

run_cmd do
  let env ← getEnv
  let h ← IO.FS.Handle.mk "evidence/offlist.ndjson" .write
  for mod in #[`AbcConjecture.Foundations.Statement.AbcConjecture, `AbcConjecture.NumberFields.Foundations.Statement,
      `AbcConjecture.NumberFields.Statement.Explicit, `AbelianVarieties.IsogenyEstimate.Statement,
      `ZilberPink.AbelianType.Statements.ZilberPink, `ZilberPink.Siegel.Statement, `ZilberPink.Shimura.Statement,
      `ZilberPink.ShimuraEffective.Statement, `ZilberPink.Tori.Statement, `ZilberPink.EllipticPowers.Statement,
      `ZilberPink.UniversalFamily.Statement, `ZilberPink.Modular.Statement, `ZilberPink.ModularCurves.Statement] do
    let some idx := env.getModuleIdx? mod | throwError "missing {mod}"
    for c in env.header.moduleData[idx.toNat]!.constants do
      let r ← findDeclarationRanges? c.name
      let lines := r.map fun x => #[x.range.pos.line, x.range.endPos.line]
      let all := c.getUsedConstantsAsSet.toList.map (·.toString)
      let (t,v) ← Elab.Command.liftTermElabM do
        let ty := (← Meta.ppExpr c.type).pretty 150
        if let .defnInfo d := c then
          return (ty,(← Meta.ppExpr d.value).pretty 150)
        return (ty,"")
      h.putStrLn <| Json.compress <| Json.mkObj [("name",toJson c.name.toString),("module",toJson mod.toString),
        ("signature",toJson t),("body",toJson v),("range",toJson lines),("all",toJson all)]
  h.flush
