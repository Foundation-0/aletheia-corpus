import AbcConjecture.NumberFields.AllDegrees.SlopeLawStatements
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.WordsModPrimePower

namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E.MachineQ
open AbcFoundations.WittJets (LatticeWord Scale)

variable {T : Template} {p : ℕ} [Fact p.Prime] {W : JetTheory.ResData p} {A : Type} [Fintype A]

theorem wordValue_eq_eval_up (ξ : CombOver W T.n) (Z : A → NameSampleSpace → ZMod (p ^ T.n))
    (w : G.BlockVariableName T.dep → A → Witt p) (σ : ℝ) (s : Scale) (Y : T.V → T.ι → Witt p) (hY : Y T.o = 0)
    (b : Bool) (x : LatticeWord (Letter T.ι T.V)) :
    wordValue ξ Z w σ s Y x =
      ((up T s b x).map (G.Atom.map fun v : PointWithRole T => Y v.1)).eval (atomValue ξ Z w σ) := by
  have hf : (fun v : PointWithRole T => Y v.1) 0 = 0 := hY
  unfold wordValue up
  rw [map_bind_eq]
  congr 2
  funext a
  exact (map_scaleS s (fun v : PointWithRole T => Y v.1) hf (fun v => ((v, b) : PointWithRole T)) a).symm

end AbcNumberFields.DegreeFree
