import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.ReductionStatement

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations AbcFoundations.Heights NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

namespace RedFiberDist
variable {A : Host}

theorem red_comap_le (π : A.FieldPair) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.O) (S : A.M.Sub κ) :
    A.B.red π (S.comap (toField t)) ≤ (A.B.red π S).comap (t.map π.res) := by
  rw [← PP.Sub.map_le_iff_le_comap]
  exact (A.B.red_op π t _).trans ((A.B.red π).monotone (PP.Sub.map_comap_le _ _))

theorem red_lam_le (π : A.FieldPair) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (SectionHeight.lam z R) ≤ SectionHeight.lam (fun v => A.reduceFiltration₂ π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := red_comap_le π (fun (_ : Unit) i => if i = j then (1 : A.O) else 0) ((z j.1).step (R j.1 - j.2))
  have e₁ : toField (fun (_ : Unit) i => if i = j then (1 : A.O) else 0) = fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [toField, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.O) else 0) π.res =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem red_Gam_le {k : ℕ} (E : A.B.IntegerNodeData₂ k) {π : A.FieldPair} {E' : HarderNarasimhan.Data (A.res π).M k} (h : E.IsRed π E') (e : ℕ) :
    A.B.red π (E.Gam e) ≤ E'.Gam e := by
  rw [SectionHeight.Gam_eq E.toData E.cast E.one, SectionHeight.Gam_eq E' h.1 E.one, h.2.2, funext h.2.1]
  have h₁ := red_comap_le π (intCastMatrix₂ A.O (SectionHeight.co E.gz E.R e)) (SectionHeight.lam E.z E.R)
  have e₁ : toField (intCastMatrix₂ A.O (SectionHeight.co E.gz E.R e)) = intCastMatrix₂ A.F (SectionHeight.co E.gz E.R e) := by
    ext i j
    simp [toField, intCastMatrix₂]
  have e₂ : (intCastMatrix₂ A.O (SectionHeight.co E.gz E.R e)).map π.res = intCastMatrix₂ _ (SectionHeight.co E.gz E.R e) := by
    ext i j
    simp [intCastMatrix₂]
  rw [e₁, e₂] at h₁
  exact h₁.trans (PP.Sub.comap_mono _ (red_lam_le π E.z E.R))

theorem rel_ev_le {k : ℕ} (E : A.B.IntegerNodeData₂ k) {π : A.FieldPair} {E' : HarderNarasimhan.Data (A.res π).M k} (h : E.IsRed π E') (s : A.O)
    (e : ℕ) :
    ValLat.rel ((E'.Gam e).map (evRow (π.res s, 1) e) : (A.res π).M.Sub Unit)
      (A.red π ((E.Gam e).map (evRow ((s : A.F), 1) e))) ≤ FiniteLengthSystem.lg (E'.Gam e) - FiniteLengthSystem.lg (E.Gam e) := by
  have low := A.B.red_op π (evRow (s, 1) e) (E.Gam e)
  rw [HarderNarasimhan.evRow_map, toField, HarderNarasimhan.evRow_map, map_one, map_one] at low
  refine (ValLat.rel_anti_right _ low).trans ?_
  rw [← FiniteLengthSystem.toReal_rel, ← A.B.reduction_length π (E.Gam e), ← FiniteLengthSystem.toReal_rel_of_le (red_Gam_le E h e)]
  exact ENNReal.toReal_mono (FiniteLengthSystem.rel_ne_top _ _) (PreLen.rel_map_le _ _ _ _)

theorem off {k : ℕ} (E : A.B.IntegerNodeData₂ k) {π : A.FieldPair} {E' : HarderNarasimhan.Data (A.res π).M k} (h : E.IsRed π E') {s : A.O}
    (hs : E'.Off (π.res s, 1)) : E.Off ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.gz v 0 0 : A.O) * s + (E.gz v 0 1 : A.O) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [HarderNarasimhan.Data.lin, E.cast v, intCastMatrix₂] using h₀
  simpa [HarderNarasimhan.Data.lin, h.1 v, intCastMatrix₂] using congrArg π.res int

end RedFiberDist

open RedFiberDist in
theorem redFiberDist : RedFiberDist := by
  intro A k E π E' s h hs'
  have hp := off E h hs'
  have hRR : E'.RR = E.RR := by rw [HarderNarasimhan.Data.RR, h.2.2, HarderNarasimhan.Data.RR]
  have hx : Mesh (E'.fib (π.res s, 1)) 1 E.RR :=
    mesh_iff_intLab.2 (hRR ▸ E'.hnCurve_fiber_of_off hs' ▸ E'.intLab_fib hs'.1)
  have hy : Mesh (A.reduceFiltration₂ π (E.fib ((s : A.F), 1))) 1 E.RR :=
    mesh_iff_intLab.2 (Host.isIntegerLabel_reduceFiltration π (E.hnCurve_fiber_of_off hp ▸ E.intLab_fib hp.1))
  have mean : (E'.fib (π.res s, 1)).mean = (A.reduceFiltration₂ π (E.fib ((s : A.F), 1))).mean := by
    rw [Host.reduceFiltration_mean, ← E.hnCurve_fiber_of_off hp, ← E'.hnCurve_fiber_of_off hs', E.mean_fib hp.1, E'.mean_fib hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact Host.reduceFiltration_mean π (E.z v)
  have l1 : ∫ a, ValLat.rel ((E'.fib (π.res s, 1)).step a) ((A.reduceFiltration₂ π (E.fib ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.RR), (FiniteLengthSystem.lg (E'.Gam (j + 1)) - FiniteLengthSystem.lg (E.Gam (j + 1))) := by
    rw [integral_of_mesh one_pos (r := E.RR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => ValLat.rel_of_le (by rw [hy.within.low a (mul_one (E.RR : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => ValLat.rel_of_le (by rw [hx.2.2 a (mul_one (E.RR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [SectionHeight.sum_levels _
      fun a => ValLat.rel ((E'.fib (π.res s, 1)).step a) ((A.reduceFiltration₂ π (E.fib ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Host.reduceFiltration_step, SectionHeight.fib_step_sub E.toData hp, ← hRR, SectionHeight.fib_step_sub E' hs']
    exact rel_ev_le E h s _
  have law := (Fil.dist_sq_le_of_within hx.within hy.within).1
  rw [Fil.integral_abs_sub_of_mean_eq mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.RR.cast_nonneg (α := ℝ))]

end AbcNumberFields.DegreeFree.Laws.CurveA
