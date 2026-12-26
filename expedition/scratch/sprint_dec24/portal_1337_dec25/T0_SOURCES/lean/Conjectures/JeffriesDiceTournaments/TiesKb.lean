import Conjectures.JeffriesDiceTournaments.TiesVanishA
import Mathlib.Tactic

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace JeffriesDiceTournaments.Ties

/-- Folded kernel for a threshold with fractional part `β`: `(coth(u/2) + e) e^{-β u}`, `e = [β ≠ 0]`. -/
noncomputable def Kb (β : ℝ) (u : ℂ) : ℂ :=
  (Kc u + (if β ≠ 0 then 1 else 0)) * Complex.exp (-(β : ℂ) * u)

theorem Kb_zero (u : ℂ) : Kb 0 u = Kc u := by simp [Kb]

/-- `Kb β u = 2/u + k u` with `k` analytic at `0`. -/
theorem Kb_pole (β : ℝ) : ∃ k : ℂ → ℂ, AnalyticAt ℂ k 0 ∧ ∀ u : ℂ, u ≠ 0 → Complex.exp u ≠ 1 →
    Kb β u = 2 / u + k u := by
  obtain ⟨k0, hk0, hk0eq⟩ := Kc_pole
  -- k = 2 (e^{-βu} - 1)/u + (k0 + e) e^{-βu}
  have hE : AnalyticAt ℂ (fun u : ℂ => Complex.exp (-(β : ℂ) * u) - 1) 0 :=
    (analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)).sub analyticAt_const
  obtain ⟨q, hq, -, hqeq⟩ := exists_divisor hE (by simp)
  refine ⟨fun u => 2 * q u + (k0 u + (if β ≠ 0 then 1 else 0)) * Complex.exp (-(β : ℂ) * u),
    ?_, fun u hu hu1 => ?_⟩
  · exact (analyticAt_const.mul hq).add ((hk0.add analyticAt_const).mul
      (analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)))
  · unfold Kb
    rw [hk0eq u hu hu1]
    have h := hqeq u
    have key : ∀ (E c : ℂ), E = 1 + u * q u →
        (2 / u + k0 u + c) * E = 2 / u + (2 * q u + (k0 u + c) * E) := by
      intro E c hE
      subst hE
      field_simp
      ring
    exact key _ _ (by linear_combination h)

theorem Kb_conj (β : ℝ) (u : ℂ) : Kb β (conj u) = conj (Kb β u) := by
  unfold Kb
  rw [map_mul, map_add, Kc_conj, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]
  simp only [apply_ite conj, map_one, map_zero]

end JeffriesDiceTournaments.Ties
