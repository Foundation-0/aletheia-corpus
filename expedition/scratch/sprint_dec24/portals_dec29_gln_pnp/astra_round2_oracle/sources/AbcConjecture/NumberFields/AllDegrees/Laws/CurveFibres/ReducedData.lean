import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.ReductionStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations AbcFoundations.Heights NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace RedDataExists

theorem not_dvd_sub {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H) (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem injective_mod {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine not_dvd_sub (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end RedDataExists

open RedDataExists in
theorem redDataExists : RedDataExists := by
  intro A k R H N z C π hP
  have hne : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    not_dvd_sub (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => intCastMatrix₂ _ (C.E.gz v), fun v => ?_, fun v w hvw e => hne hvw ?_,
    fun v => A.reduceFiltration₂ π (C.E.z v), C.E.R, fun v => A.isIntegerLabel_reduceFiltration π (C.E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩,
    injective_mod C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (Kbar π.1) (π.1 : ℕ)]
    simp only [intCastMatrix₂, Matrix.map_apply, C.gz, FiberClasses.node] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end AbcNumberFields.DegreeFree.Laws.CurveA
