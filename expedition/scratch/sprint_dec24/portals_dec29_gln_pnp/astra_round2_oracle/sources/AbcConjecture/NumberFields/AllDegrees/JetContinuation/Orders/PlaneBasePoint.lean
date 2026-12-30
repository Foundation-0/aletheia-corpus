import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.ActionStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

private theorem unif_pairVars_zero {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    Unif (fun ω b => pairVars (fm ι (eA 0 : AA p o)) (fm ι (eA 1 : AA p o)) 0 b ω) := by
  have h := JetTheory.Unif.comp (unif_frame (ι := ι) (1 : FinitaryGLZModPow p o) 2)
    (JetTheory.balanced_equiv (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [pairVars, Equiv.arrowCongr, JetTheory.fr] <;> rfl

theorem planeBase : PlaneBase := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have hup : ((X.plane 0).map hφ).up = S.G (gam U) (o + 1) (o + 1) (fm ι (eA 0 : AA p o)) := by
    show homFiltration hφ (X.plane 0).up = _
    rw [X.plane_up, zero_smul, add_zero]
    refine (hX _ (.inl (fg_line _ _))).trans ?_
    rw [S.moduleZeta_eq_frameZeta_of_fg (fg_line _ _), S.frameZeta_lineModule ok.pf isUnimodularVector_eA le_rfl]
  rw [hup]
  have hE : Unif fun ω (_ : Unit) => fm ι (eA 0 : AA p o) ω :=
    JetTheory.Unif.comp (unif_form_of_unimodular isUnimodularVector_eA) (JetTheory.balanced_equiv (Equiv.funUnique Unit _).symm)
  have hvar : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * pairVars (fm ι (eA 0 : AA p o)) (fm ι (eA 1 : AA p o)) 0 β ω) =
      fun _ => fm ι (eA 0 : AA p o) := by
    funext α ω
    simp [pairVars]
  have hframe : IsFrame (1 : Matrix Unit Unit (Witt p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have hpull := hξ.2.pull (A := Unit) (σ := Unit)
    (pairVars (fm ι (eA 0 : AA p o)) (fm ι (eA 1 : AA p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1) (unif_pairVars_zero ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun hvar α) ω]; exact hE) hframe
  have hrow : (1 : Matrix Unit Unit (Witt p)) * (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → Witt p) = pairRow 0 := by
    ext _ b
    cases b <;> simp [pairRow]
  have hbase : ξ (fun _ : Unit => fm ι (eA 0 : AA p o)) (1 : Matrix Unit Unit (Witt p)) (Pi.single ((), Fin.last o) 1) =
      S.G (gam U) (o + 1) (o + 1) (fm ι (eA 0 : AA p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.comb_single ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → NameSampleSpace → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (Witt p)) (Pi.single ((), Fin.last o) 1)) hvar.symm).trans (hpull.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (Witt p) =>
    ξ (pairVars (fm ι (eA 0 : AA p o)) (fm ι (eA 1 : AA p o)) 0) w (Pi.single ((), Fin.last o) 1)) hrow

end AbcNumberFields.DegreeFree.Continued
