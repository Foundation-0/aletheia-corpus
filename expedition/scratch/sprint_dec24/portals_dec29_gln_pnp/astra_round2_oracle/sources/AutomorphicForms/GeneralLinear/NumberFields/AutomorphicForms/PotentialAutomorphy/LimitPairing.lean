import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.DirichletMeans
open GeneralLinearForms.LanglandsGroupStatements.Pair (bd_const bd_add bd_smul bd_sub bounded_mul_conj bd_sum)

namespace Null
variable {k : Type} [Field k] [NumberField k] {M : (Pl k → ℂ) → ℂ} {φ φ' ψ ψ' : Pl k → ℂ}

def P (M : (Pl k → ℂ) → ℂ) (φ ψ : Pl k → ℂ) : ℂ := M fun v => φ v * conj (ψ v)

variable (A : MeanOverPlacesRules M)
include A

theorem pairing_eq_of_inner {c : ℂ} (b : Bd φ) (b' : Bd ψ) (h : HasMeanInnerProduct φ ψ c) : P M φ ψ = c := A.mn _ _ (bounded_mul_conj b b') h

theorem symm (b : Bd φ) (b' : Bd ψ) : P M ψ φ = conj (P M φ ψ) := by
  rw [P, P, ← A.star _ (bounded_mul_conj b b')]
  simp only [map_mul, conj_conj, mul_comm]

theorem add_l (b : Bd φ) (b' : Bd φ') (bψ : Bd ψ) : P M (φ + φ') ψ = P M φ ψ + P M φ' ψ := by
  rw [P, P, P, ← A.add _ _ (bounded_mul_conj b bψ) (bounded_mul_conj b' bψ)]
  congr 1
  funext v
  simp only [Pi.add_apply, add_mul]

theorem sub_l (b : Bd φ) (b' : Bd φ') (bψ : Bd ψ) : P M (φ - φ') ψ = P M φ ψ - P M φ' ψ := by
  rw [eq_sub_iff_add_eq, ← add_l A (bd_sub b b') b' bψ, sub_add_cancel]

theorem sum_l {ι : Type} (s : Finset ι) (a : ι → ℂ) (f : ι → Pl k → ℂ) (b : ∀ i ∈ s, Bd (f i)) (bψ : Bd ψ) :
    P M (∑ i ∈ s, a i • f i) ψ = ∑ i ∈ s, a i * P M (f i) ψ := by
  simp only [P]
  rw [← A.sum ι s a _ fun i hi => bounded_mul_conj (b i hi) bψ]
  congr 1
  funext v
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]

theorem smul_l (a : ℂ) (b : Bd φ) (bψ : Bd ψ) : P M (a • φ) ψ = a * P M φ ψ := by
  simpa using sum_l A {()} (fun _ => a) (fun _ => φ) (fun _ _ => b) bψ

theorem congr (b : Bd φ) (bψ : Bd ψ) (e : φ =ᶠ[cofinite] φ') (e' : ψ =ᶠ[cofinite] ψ') : P M φ ψ = P M φ' ψ' :=
  A.ae _ _ (bounded_mul_conj b bψ) (by filter_upwards [e, e'] with v h1 h2; rw [h1, h2])

theorem const (c : ℂ) : M (fun _ => c) = c := by
  simpa using A.mn _ _ (bd_const (c * 1)) ((auxiliary_assembly_step_holds k).mul _ _ c (auxiliary_assembly_step_holds k).one)

theorem nonneg (b : Bd φ) : 0 ≤ (P M φ φ).re := by
  have := A.le _ _ (bd_const 0) (bounded_mul_conj b b) (.of_forall fun v => by simpa [mul_conj] using normSq_nonneg (φ v))
  rwa [const A] at this

theorem sq_le {C : ℝ} (h : ∀ᶠ v in cofinite, ‖φ v‖ ≤ C) : (P M φ φ).re ≤ C ^ 2 := by
  have b := bounded_of_eventually_norm_le φ C h
  have := A.le _ _ (bounded_mul_conj b b) (bd_const ((C ^ 2 : ℝ) : ℂ)) (h.mono fun v hv => by
    rw [mul_conj, ofReal_re, ofReal_re, normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hv 2)
  rwa [const A] at this

theorem sq_add (t : ℝ) (b : Bd φ) (bψ : Bd ψ) :
    (P M (φ + (t : ℂ) • ψ) (φ + (t : ℂ) • ψ)).re = (P M φ φ).re + 2 * t * (P M φ ψ).re + t ^ 2 * (P M ψ ψ).re := by
  have b1 := bd_smul (t : ℂ) bψ
  have b2 := bd_add b b1
  rw [add_l A b b1 b2, smul_l A _ bψ b2, symm A b2 b, symm A b2 bψ, add_l A b b1 b, add_l A b b1 bψ, smul_l A _ bψ b, smul_l A _ bψ bψ, symm A b bψ]
  simp only [add_re, re_ofReal_mul, conj_re]
  ring

end Null
end GeneralLinearForms.Descent
