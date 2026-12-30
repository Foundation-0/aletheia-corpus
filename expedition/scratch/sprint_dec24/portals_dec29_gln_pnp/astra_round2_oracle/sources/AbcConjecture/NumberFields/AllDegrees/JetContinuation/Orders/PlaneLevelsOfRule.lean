import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.ActionStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

variable {p o : ℕ}

private theorem unif_pairVars [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    Unif (fun ω b => pairVars (fm ι (eA 0 : AA p o)) (fm ι (eA 1 : AA p o)) 0 b ω) := by
  have h := (unif_frame (ι := ι) (1 : FinitaryGLZModPow p o) 2).comp
    (JetTheory.balanced_equiv (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [pairVars, JetTheory.fr, Equiv.arrowCongr, finTwoEquiv]

private theorem update_eq_pairVars (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => fm ι (eA k.toNat : AA p o)) false
      (fm ι (∑ k : Bool, (if k then z else 1) • eA k.toNat : AA p o)) =
      pairVars (fm ι (eA 0 : AA p o)) (fm ι (eA 1 : AA p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, fm, JetTheory.form_add, JetTheory.form_smul]
  cases b <;> simp [pairVars, add_comm]

private theorem line_full_depth_eq_span (z : ZMod (p ^ (o + 1))) :
    ln (eA 0 + z • eA 1 : AA p o) (o + 1) = sp (∑ k : Bool, (if k then z else 1) • eA k.toNat : AA p o) := by
  simp [ln, sp, add_comm]

theorem planeLevelsOfRule : PlaneLevelsOfRule := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨unif_pairVars ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, dn⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.plane z).map hφ := by
    refine Lvl.ext ?_ ?_
    · rw [up]
      change _ = homFiltration hφ (X.plane z).up
      rw [ExactModuleSystem.plane_up, homFiltration, val _ (.inl (fg_line _ _)), line_full_depth_eq_span]
      rfl
    · rw [dn]
      change _ = homFiltration hφ (X.plane z).dn
      rw [ExactModuleSystem.plane_dn, homFiltration, val _ (.inr (cof_hyp _ _))]
      rfl
  rw [← hNX, ← update_eq_pairVars ι z]
  exact hN

end AbcNumberFields.DegreeFree.Continued
