import AbelianVarieties.EffectiveTheta.Torsion.Nonvanishing

namespace ThetaBound

open AnalyticThetaSeries.K MvPolynomial

variable {ν ρ : Type} [Fintype ν] [DecidableEq ν] [DecidableEq ρ] {Ω : Matrix ν ν ℂ} {N : ℕ}

theorem isSection_update (h : InSiegelHalfSpace₂ Ω) (hN : Even N) {H : MvPolynomial (ρ × ThetaIndex ν N) ℂ} {d : ρ → ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (a : ρ → V ν) (i : ρ) :
    IsSection N Ω (d i) fun t => eval (fun v => point N Ω (Function.update a i t v.1) v.2) H := by
  refine IsSection.eval (w := fun v => (Pi.single v.1 1 : ρ → ℕ) i) (fun v => ?_) fun e he => ?_
  · by_cases hv : v.1 = i
    · simpa [hv] using isSection_point h hN v.2
    · simpa [hv, Ne.symm hv] using IsSection.const _
  · simp [← hH he, Finsupp.weight_apply, Finsupp.sum]

omit [Fintype ν] [DecidableEq ν] in
theorem le_totalDegree_of_isWeightedHomogeneous {H : MvPolynomial (ρ × ThetaIndex ν N) ℂ} {d : ρ → ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (H₀ : H ≠ 0) (i : ρ) : d i ≤ H.totalDegree := by
  obtain ⟨e, he⟩ := exists_coeff_ne_zero H₀
  refine le_trans ?_ (le_totalDegree (mem_support_iff.2 he))
  simp only [← hH he, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  exact Finset.sum_le_sum fun v _ => by split_ifs <;> simp

theorem torsionDense : TorsionDense := by
  intro g N M k r Ω S h hN M₀ hM hk hS
  choose! d hd using fun H m => (hS H m).1
  have key : ∀ s : Finset (Fin r), ∃ l : Fin r → _, ∀ H ∈ S, ∃ a : Fin r → V (Fin g),
      (∀ i ∈ s, a i = torsion M (l i)) ∧ eval (fun v => point N Ω (a v.1) v.2) H ≠ 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun H m => (hS H m).2.imp fun a ha => ⟨by simp, ha⟩⟩
    | insert i s hi ih =>
      obtain ⟨l, hl⟩ := ih
      choose! a ha ha' using hl
      have sec := fun H m => isSection_update h hN (hd H m) (a H) i
      obtain ⟨t, ht⟩ := (IsSection.prod S sec).exists_torsion_of_le h hN M₀ hM
        ((Finset.sum_le_sum fun H m => le_totalDegree_of_isWeightedHomogeneous (hd H m)
          (fun e => ha' H m (by rw [e, map_zero])) i).trans hk)
        (IsSection.prod_ne_zero h S sec fun H m => Function.ne_iff.2 ⟨a H i, by simpa using ha' H m⟩)
      rw [Finset.prod_apply, Finset.prod_ne_zero_iff] at ht
      refine ⟨Function.update l i t, fun H m => ⟨_, fun j hj => ?_, ht H m⟩⟩
      by_cases e : j = i
      · simp [e]
      · simp [e, ha H m j (Finset.mem_of_mem_insert_of_ne hj e)]
  obtain ⟨l, hl⟩ := key Finset.univ
  refine ⟨l, fun H m => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hl H m
  simpa only [ha _ (Finset.mem_univ _)] using ha'

end ThetaBound
