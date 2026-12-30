import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.LimitPairing

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.DirichletMeans
open GeneralLinearForms.LanglandsGroupStatements.Pair (bd_const bd_add bd_smul bd_sub bounded_mul_conj bd_sum)
open Null

theorem s_null : St_null := by
  rintro k _ _ M η φ A ⟨⟨C, hC⟩, fin⟩ ⟨B, hB⟩
  have be : ∀ j, Bd (η j) := fun j => bounded_of_eventually_norm_le _ C (hC j)
  obtain ⟨ψ, hψ, e⟩ : ∃ ψ : Pl k → ℂ, (∀ v, ‖ψ v‖ ≤ B) ∧ ∀ j, M (η j * φ) = P M (η j) ψ :=
    ⟨fun v => conj (φ v), fun v => by simpa using hB v, fun j => by simp only [P, conj_conj]; rfl⟩
  have bψ : Bd ψ := ⟨B, hψ⟩
  simp only [e]
  rw [← Nat.cofinite_eq_atTop]
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_cofinite.2 (by_contra fun hA => ?_)
  obtain ⟨J, hJ⟩ := exists_nat_gt ((C ^ 2 + 1) * B ^ 2 / ε ^ 2)
  obtain ⟨s, hc, hs, ho⟩ := avg_pick hA (O := fun i j => HasMeanInnerProduct (η i) (η j) 0) (fun i j h => by simpa using Pair.symm (auxiliary_assembly_step_holds k) h) fin J
  obtain ⟨y, hy⟩ : ∃ y, y = ∑ j ∈ s, conj (P M (η j) ψ) • η j := ⟨_, rfl⟩
  have bY : Bd y := hy ▸ bd_sum _ _ fun j _ => bd_smul _ (be j)
  have ex : ∀ χ, Bd χ → P M y χ = ∑ j ∈ s, conj (P M (η j) ψ) * P M (η j) χ := fun χ b => by
    rw [hy]; exact sum_l A s _ η (fun j _ => be j) b
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ j ∈ s, normSq (P M (η j) ψ) := ⟨_, rfl⟩
  have h1 : (P M y ψ).re = N := by
    rw [ex ψ bψ, re_sum, hN]
    exact Finset.sum_congr rfl fun j _ => by rw [← normSq_eq_conj_mul_self, ofReal_re]
  have h2 : (P M y y).re ≤ N * C ^ 2 := by
    rw [ex y bY, re_sum, hN, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [symm A bY (be i), ex _ (be i), Finset.sum_eq_single_of_mem i hi fun j hj ji => by rw [pairing_eq_of_inner A (be j) (be i) (ho j hj i hi ji), mul_zero],
      map_mul, conj_conj, ← mul_assoc, ← normSq_eq_conj_mul_self, re_ofReal_mul, conj_re]
    exact mul_le_mul_of_nonneg_left (sq_le A (hC i)) (normSq_nonneg _)
  have h3 : J * ε ^ 2 ≤ N := by
    rw [hN, ← hc, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_
    rw [normSq_eq_norm_sq]
    exact pow_le_pow_left₀ hε.le (by simpa using hs j hj) 2
  have h4 := nonneg A (bd_add bY (bd_smul ((-(C ^ 2 + 1) : ℝ) : ℂ) bψ))
  rw [sq_add A _ bY bψ, h1] at h4
  have h5 := mul_le_mul_of_nonneg_left (sq_le A (.of_forall hψ)) (sq_nonneg (-(C ^ 2 + 1)))
  rw [div_lt_iff₀ (by positivity)] at hJ
  have h6 := mul_lt_mul_of_pos_left (hJ.trans_le h3) (show 0 < C ^ 2 + 1 by positivity)
  have h7 : 0 ≤ N := le_trans (by positivity) h3
  nlinarith

end GeneralLinearForms.Descent
