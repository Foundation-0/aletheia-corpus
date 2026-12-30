module

public import AbcConjecture.Foundations.Heights.Variables.Shear

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.ZetaClasses
variable {R : Regime}

theorem exists_prime {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.mostP, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra none
  obtain ⟨p, hp, hp'⟩ := (h.and (R.tendsto_fst_mostPrimes.eventually (Ultrafilter.eventually_not.2 none))).exists
  exact hp' ⟨p.2, hp⟩

theorem hat_congr_inst {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → IntVariableSeq} {E}
    (h : @Regime.Hat R σ _ d Z E) : @Regime.Hat R σ _ d' Z E :=
  Subsingleton.elim d d' ▸ h

theorem tendsto_log_pow :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.mostP (𝓝 0) := by
  have hJ := Regime.tendsto_J.comp R.tendsto_fst_mostPrimes
  have sq := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp hJ
  refine squeeze_zero' ?_ ?_ sq
  · filter_upwards [hJ.eventually_ge_atTop 0] with p hp using div_nonneg (Real.log_natCast_nonneg _) hp
  · filter_upwards [hJ.eventually_ge_atTop 1, ShearDivision.mostPrimes_mul_pow_le_exp (R := R)] with p hp hle
    have pos : (0 : ℝ) < ((p.2 : ℕ) ^ R.n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    refine div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp pos).2 (le_trans ?_ hle)) (zero_le_one.trans hp)
    exact le_mul_of_one_le_left pos.le hp

theorem tendsto_H {D : ∀ p : ℕ × Nat.Primes, NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.mostP, Loc (D p))
    (h : (fun p => pr fun ω => D p ω ≠ 0) =O[R.mostP] fun p => 1 / R.J p.1) :
    Tendsto (fun p => JetTheory.H (D p)) R.mostP (𝓝 0) := by
  have small : Tendsto (fun p => pr fun ω => D p ω ≠ 0) R.mostP (𝓝 0) :=
    h.trans_tendsto (tendsto_const_nhds.div_atTop (Regime.tendsto_J.comp R.tendsto_fst_mostPrimes))
  have binary := (Real.binEntropy_continuous.tendsto' 0 0 Real.binEntropy_zero).comp small
  have count : Tendsto (fun p => (pr fun ω => D p ω ≠ 0) * Real.log ((p.2 : ℕ) ^ R.n : ℕ)) R.mostP (𝓝 0) :=
    (h.mul (isBigO_refl _ _)).trans_tendsto (tendsto_log_pow.congr fun p => (one_div_mul_eq_div _ _).symm)
  refine squeeze_zero' (.of_forall fun p => JetTheory.H_nonneg _) (l.mono fun p hp => ?_) (by simpa using binary.add count)
  simpa [ZMod.card] using JetTheory.H_le_fano hp 0

theorem tendsto_H_sub {Z : Unit → IntVariableSeq} {E E'} (h : R.Hat Z E) (h' : R.Hat Z E') :
    Tendsto (fun p => JetTheory.H fun ω => E p () ω - E' p () ω) R.mostP (𝓝 0) := by
  refine tendsto_H ((h.1.and h'.1).mono fun p hp => (hp.1.1.pair hp.2.1).comp fun c => c.1 () - c.2 ()) ?_
  refine ShearDivision.isBigO_of_nonneg_of_le (h.2.add h'.2) (fun _ => ShearDivision.residue_prob_nonneg _) (.of_forall fun p => ?_)
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_contra agree
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at agree
  exact hω (by rw [agree.1, agree.2, sub_self])

end AbcFoundations.Heights.ZetaClasses
