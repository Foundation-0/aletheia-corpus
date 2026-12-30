import GaussianModel.Foundations.ArtinReciprocity.DirichletRayClassCharacters

namespace PCurvatureTheory.Frob.Primes
open GaussianFoundations GaussianFoundations.Statement NumberField Filter Topology

theorem exists_primes (F : Type) [Field F] [NumberField F] {Q : ℕ → Prop} (h : ∀ᶠ p in atTop, p.Prime → ∀ P : Ideal (𝓞 F), P.absNorm = p → Q p) (c : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Q p) ∧ c < ∑ p ∈ s, Real.log p / p := by
  classical
  by_contra! no
  have small : Summable fun p : ℕ => if Q p then Real.log p / p else 0 :=
    summable_of_sum_le (c := c) (fun p => by dsimp; positivity) fun s => by rw [← Finset.sum_filter]; exact no _ (by simp)
  let ψ : Hecke F := 1
  have pole := Artin.tendsto_mangoldt ψ
  rw [ite_eq_left Hecke.isPower_one] at pole
  have sum : Summable fun n => ‖LSeries.term ψ.mangoldt 1 n‖ := by
    refine (((ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).add small).mul_left
      (Module.finrank ℚ F : ℝ)).of_norm_bounded_eventually_nat ?_
    filter_upwards [h, eventually_ne_atTop 0] with n h n0
    rw [norm_norm, LSeries.term_of_ne_zero n0, Complex.cpow_one, norm_div, Complex.norm_natCast]
    have le := div_le_div_of_nonneg_right ((ψ.norm_mangoldt n).trans_eq (mul_comm ..)) n.cast_nonneg
    by_cases p : n.Prime
    · by_cases q : Q n
      · simpa [p, q, ArithmeticFunction.vonMangoldt_apply_prime, mul_div_assoc] using le
      have : Hecke.ofNorm F n = ∅ := Finset.eq_empty_of_forall_notMem fun P m => q (h p P (Hecke.mem_ofNorm.1 m))
      simp [p, q, Hecke.mangoldt_prime _ p, Hecke.coeff, this]
    grw [le, mul_div_assoc]; gcongr
    exact le_add_of_le_of_nonneg (by simp [p, Subsingleton.eq_zero (α := ZMod 1)]) (by positivity)
  refine one_ne_zero (tendsto_nhds_unique pole (Tendsto.zero_mul_isBoundedUnder_le
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ⟨∑' n, ‖LSeries.term ψ.mangoldt 1 n‖, eventually_map.2 ?_⟩))
  exact eventually_nhdsWithin_of_forall fun σ l => tsum_of_norm_bounded sum.hasSum (LSeries.norm_term_le_of_re_le_re _ (le_of_lt l))

theorem exists_factorization_le {s : Finset ℕ} {D : ℕ} {x : ℝ} (h : Real.log D < x * ∑ p ∈ s, Real.log p / p) : ∃ p ∈ s, D.factorization p ≤ x / p := by
  contrapose! h
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ (Finset.subset_union_right (s₁ := s)) _ (by simp), Finset.mul_sum]
  refine .trans (Finset.sum_le_sum fun p m => ?_) (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => by positivity)
  grw [← h p m]; exact le_of_eq (by ring)

end PCurvatureTheory.Frob.Primes
