import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.Velu.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements
import AbelianVarieties.IsogenyEstimate.Assembly.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.AssemblyStatements
import AbelianVarieties.IsogenyEstimate.Assembly.AuxiliaryStatements
import AbelianVarieties.IsogenyEstimate.Assembly.CyclicSubgroupBoundReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F.TaylorEvaluationLemmas

open IsogenyEstimate IsogenyEstimate.F IsogenyEstimate.G NumberField IsDedekindDomain

theorem sum_small (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (M : ℕ) (hM : ∀ p ∈ P, p ≤ M) :
    ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) := by
  have hsub : P ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hM p hp)), hP p hp⟩
  have h1 : ∑ p ∈ P, Real.log p ≤ ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => Real.log_nonneg (by
      exact_mod_cast (Finset.mem_filter.1 hp).2.one_le))
  have h2 : ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p = Real.log (primorial M : ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.1 hp).2.ne_zero
  have h3 : (primorial M : ℝ) ≤ (4 : ℝ) ^ M := by exact_mod_cast primorial_le_four_pow M
  have h4 : (0 : ℝ) < (primorial M : ℝ) := by exact_mod_cast primorial_pos M
  have h5 : Real.log (primorial M : ℝ) ≤ M * Real.log 4 := by
    rw [← Real.log_pow]; exact Real.log_le_log h4 h3
  have h6 : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have h7 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

theorem sum_dvd (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (hn : 0 < n) (hd : ∀ p ∈ P, p ∣ n) :
    ∑ p ∈ P, Real.log p ≤ Real.log n := by
  have h1 : ∏ p ∈ P, p ∣ n := Finset.prod_primes_dvd n (fun p hp => (hP p hp).prime) hd
  have h2 : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd hn h1
  have h3 : ∑ p ∈ P, Real.log p = Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hP p hp).ne_zero
  rw [h3]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (hP p hp).pos)
  · exact_mod_cast h2

theorem small_sum_bound_aux : F2b := by
  intro hcore hF2 hLf hRad hAb K _ _ W _ N T hSet fr Kk hKk
  classical
  have hNpos := hSet.1
  have hM1 : 1 ≤ Core.PowerBoundConstant Kk := Nat.one_le_pow _ _ (by omega)
  by_cases hN5 : 5 ≤ N
  swap
  · right; left
    have h4 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hM : (1 : ℝ) ≤ (Core.PowerBoundConstant Kk : ℝ) := by exact_mod_cast hM1
    have : (1 : ℝ) ≤ (Core.PowerBoundConstant Kk : ℝ) ^ 9 := one_le_pow₀ hM
    linarith
  rcases hcore K W N T hSet hN5 fr Kk hKk with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  right; right
  obtain ⟨hnf, hgal, hsub, -⟩ := hLf K W N T hSet fr
  have hK0 : fr.lamInTwoTorsionField ≠ 0 := fun h => LogarithmicBoundAssembly.lam_ne_zero fr (congrArg Subtype.val h)
  have hK1 : fr.lamInTwoTorsionField ≠ 1 := fun h => LogarithmicBoundAssembly.lam_ne_one fr (congrArg Subtype.val h)
  obtain ⟨hR0, S, hS, hRS⟩ := hRad (TwoTorsionField W) fr.lamInTwoTorsionField hK0 hK1
  let ι : TwoTorsionField W →+* FrameNormalClosure fr T :=
    (algebraMap (TwoTorsionField W) (AlgebraicClosure K)).codRestrict (FrameNormalClosure fr T) (fun a => hsub a a.2)
  have hD := (hF2 (TwoTorsionField W) fr.lamInTwoTorsionField (FrameNormalClosure fr T) ι).2
  have hn0 : 1 ≤ Module.finrank ℚ (RatAdjoinSimple fr.lamInTwoTorsionField) := Module.finrank_pos
  have hn0d : Module.finrank ℚ (RatAdjoinSimple fr.lamInTwoTorsionField) ≤ Module.finrank ℚ (TwoTorsionField W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (RatAdjoinSimple fr.lamInTwoTorsionField).val.toLinearMap) Subtype.val_injective
  have hd0 : (0 : ℝ) < (Module.finrank ℚ (TwoTorsionField W) : ℝ) := by exact_mod_cast Module.finrank_pos
  have hSsum : ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) =
      (Module.finrank ℚ (TwoTorsionField W) : ℝ) * radAbc (TwoTorsionField W) fr.lamInTwoTorsionField := by
    rw [hRS]; field_simp
  generalize Core.PowerBoundConstant Kk = M at *
  set P := (discr (RatAdjoinSimple fr.lamInTwoTorsionField)).natAbs.primeFactors with hPdef
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let bad : ℕ → Prop := fun p => ∃ v : HeightOneSpectrum (𝓞 (TwoTorsionField W)), (p : 𝓞 (TwoTorsionField W)) ∈ v.asIdeal ∧
    ¬ (v.valuation (TwoTorsionField W) fr.lamInTwoTorsionField = 1 ∧ v.valuation (TwoTorsionField W) (1 - fr.lamInTwoTorsionField) = 1)
  have e1 := Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ M) (fun p => Real.log p)
  have e2 := Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬ p ≤ M)) (fun p => p ∣ 6 * N)
    (fun p => Real.log p)
  have e3 := Finset.sum_filter_add_sum_filter_not
    ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)) bad (fun p => Real.log p)
  have b1 : ∑ p ∈ P.filter (fun p => p ≤ M), Real.log p ≤ 2 * (M : ℝ) :=
    sum_small _ (fun p hp => hPp p (Finset.mem_filter.1 hp).1) M (fun p hp => (Finset.mem_filter.1 hp).2)
  have b2 : ∑ p ∈ (P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N), Real.log p ≤
      Real.log (6 * N) := by
    have := sum_dvd ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N))
      (fun p hp => hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1) (6 * N) (by omega)
      (fun p hp => (Finset.mem_filter.1 hp).2)
    simpa using this
  have b3 : ∑ p ∈ ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter bad, Real.log p ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    set C3 := ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter bad with hC3
    have hC3p : ∀ p ∈ C3, p.Prime := fun p hp =>
      hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).1
    have hch : ∀ p ∈ C3, ∃ v ∈ S, (p : 𝓞 (TwoTorsionField W)) ∈ v.asIdeal := by
      intro p hp
      obtain ⟨v, hv, hb⟩ := (Finset.mem_filter.1 hp).2
      refine ⟨v, (hS v).2 ?_, hv⟩
      by_contra hcon
      push Not at hcon
      exact hb hcon
    choose v0 hv0S hv0p using hch
    have hinj : ∀ x ∈ C3.attach, ∀ y ∈ C3.attach, v0 x.1 x.2 = v0 y.1 y.2 → x = y := by
      intro x _ y _ hxy
      have hy := hv0p y.1 y.2
      rw [← hxy] at hy
      have h5 := ((hAb (TwoTorsionField W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (hC3p x.1 x.2) (hv0p x.1 x.2)).2 (y.1 : ℤ)
      have h6 : ((x.1 : ℕ) : ℤ) ∣ ((y.1 : ℕ) : ℤ) := h5.1 (by simpa using hy)
      have h7 : x.1 ∣ y.1 := by exact_mod_cast h6
      exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hC3p x.1 x.2) (hC3p y.1 y.2)).1 h7)
    calc ∑ p ∈ C3, Real.log p = ∑ x ∈ C3.attach, Real.log (x.1 : ℝ) :=
          (Finset.sum_attach C3 (fun p => Real.log (p : ℝ))).symm
      _ ≤ ∑ x ∈ C3.attach, Real.log (Ideal.absNorm (v0 x.1 x.2).asIdeal : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          apply Real.log_le_log
          · exact_mod_cast (hC3p x.1 x.2).pos
          · exact ((hAb (TwoTorsionField W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (hC3p x.1 x.2) (hv0p x.1 x.2)).1
      _ = ∑ v ∈ C3.attach.image (fun x => v0 x.1 x.2), Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
          (Finset.sum_image (f := fun v : HeightOneSpectrum (𝓞 (TwoTorsionField W)) => Real.log (Ideal.absNorm v.asIdeal : ℝ)) hinj).symm
      _ ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro v hv
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hv
            exact hv0S x.1 x.2
          · intro v _ _
            apply Real.log_nonneg
            exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have b4 := h (((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter (fun p => ¬ bad p)) (by
    intro p hp
    obtain ⟨hp1, hnb⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp2, hn6⟩ := Finset.mem_filter.1 hp1
    obtain ⟨hp3, hnM⟩ := Finset.mem_filter.1 hp2
    refine ⟨hPp p hp3, by omega, hn6, Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp3), ?_⟩
    intro v hv
    by_contra hcon
    exact hnb ⟨v, hv, hcon⟩)
  have hSig : ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) + Real.log (6 * N) +
      (Module.finrank ℚ (TwoTorsionField W) : ℝ) * radAbc (TwoTorsionField W) fr.lamInTwoTorsionField +
      (Module.finrank ℚ (TwoTorsionField W) : ℝ) ^ 3 * ((10 * fr.H + 50 * Real.log (6 * N)) / Kk + (M : ℝ)) := by
    rw [hSsum] at b3
    linarith
  have hSig0 : 0 ≤ ∑ p ∈ P, Real.log p :=
    Finset.sum_nonneg (fun p hp => Real.log_nonneg (by exact_mod_cast (hPp p hp).one_le))
  have hn0' : (1 : ℝ) ≤ (Module.finrank ℚ (RatAdjoinSimple fr.lamInTwoTorsionField) : ℝ) := by exact_mod_cast hn0
  have hn0d' : (Module.finrank ℚ (RatAdjoinSimple fr.lamInTwoTorsionField) : ℝ) ≤ (Module.finrank ℚ (TwoTorsionField W) : ℝ) := by exact_mod_cast hn0d
  have hrd : logRootDiscriminant (RatAdjoinSimple fr.lamInTwoTorsionField) ≤ (Module.finrank ℚ (RatAdjoinSimple fr.lamInTwoTorsionField) : ℝ) * ∑ p ∈ P, Real.log p := by
    unfold logRootDiscriminant
    have hpos : (0 : ℝ) < (Module.finrank ℚ (RatAdjoinSimple fr.lamInTwoTorsionField) : ℝ) := by linarith
    rw [div_le_iff₀ hpos]
    have e : (Module.finrank ℚ (RatAdjoinSimple fr.lamInTwoTorsionField) : ℝ) ^ 2 * (∑ p ∈ P, Real.log p) =
        (Module.finrank ℚ (RatAdjoinSimple fr.lamInTwoTorsionField) : ℝ) * (∑ p ∈ P, Real.log p) * (Module.finrank ℚ (RatAdjoinSimple fr.lamInTwoTorsionField) : ℝ) := by ring
    linarith
  calc logRootDiscriminant (RatAdjoinSimple fr.lamInTwoTorsionField) ≤ (Module.finrank ℚ (RatAdjoinSimple fr.lamInTwoTorsionField) : ℝ) * ∑ p ∈ P, Real.log p := hrd
    _ ≤ (Module.finrank ℚ (TwoTorsionField W) : ℝ) * ∑ p ∈ P, Real.log p := mul_le_mul_of_nonneg_right hn0d' hSig0
    _ ≤ _ := mul_le_mul_of_nonneg_left hSig hd0.le



end IsogenyEstimate.F.TaylorEvaluationLemmas

namespace IsogenyEstimate.F

theorem small_sum_bound : F2b := TaylorEvaluationLemmas.small_sum_bound_aux

end IsogenyEstimate.F
