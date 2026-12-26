/- Reading edition
Defines shear-updated modular frames, shows they preserve prime power approximation, and
proves eventual norm and pairing lower bounds for interpolated combinations involving mass
differences of interlacing weights.
-/

module

public import P.Auxiliary.C.ClassWordReductionBounds
public import P.Auxiliary.J.JointBoxLawShiftAndResidues

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels.ClassWordReduction
variable {R : GrowthScale} (S : FinitePlace2 R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess}
  (E : ∀ p : ℕ × Nat.Primes, σ → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)

abbrev integerShearFrame (u : ℤ) : S.PrimeFiltrationFamily := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
abbrev linearUpdateFrame (s₁ s₂ : IntegerSequence) : S.PrimeFiltrationFamily := fun p =>
  S.ζ p (Function.update (E p) α fun ω =>
    (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w

variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : IntegerSequence}

theorem rep_update_integer_shear (hE : R.PrimePowerApproximation Z E) (hNonzero : α ≠ γ) (u : ℤ) :
    R.PrimePowerApproximation (Function.update Z α (Z α + (fun _ => u : IntegerSequence) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa using hE.shearMatrix hNonzero (β := 1) (GrowthScale.exponential_bound_const 1) (.of_forall fun _ => one_ne_zero)
    (χ := fun _ => u)

theorem eventually_eval_dist_and_norm_le (hN : Function.Injective N) (u u' : Fin k → S.PrimeFiltrationFamily) (s₁ s₂ : IntegerSequence) :
    ∀ᶠ p in R.indexedPrimeFilter, dist (perfectFieldFiltrationFamily N u s₁ s₂ p) (perfectFieldFiltrationFamily N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      MetricCone.norm2 (perfectFieldFiltrationFamily N u s₁ s₂ p) ≤ ∑ v, MetricCone.norm2 (u v p) := by
  filter_upwards [eventually_injective_int_cast R hN] with p inj
  exact dist_and_norm_charPGlued_le (S.A.res p.2).mass p.2 (residue_point_injective.comp inj) _ _ _

theorem eventually_shear_eval_norm_le (hE : R.PrimePowerApproximation Z E) (hNonzero : α ≠ γ) (hN : Function.Injective N) (h₂ : R.ExpBounded s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.indexedPrimeFilter,
    MetricCone.norm2 (perfectFieldFiltrationFamily N (fun v => integerShearFrame S E α γ w (N v)) s₁ s₂ p) ≤
      k * MetricCone.norm2 (linearUpdateFrame S E α γ w s₁ s₂ p) := by
  filter_upwards [eventually_eval_dist_and_norm_le S hN (fun v => integerShearFrame S E α γ w (N v)) 0 s₁ s₂, S.scheme_tensor_admissible,
    (hE.shearMatrix hNonzero h₂ unit (χ := s₁)).1, eventually_all.2 fun v => (rep_update_integer_shear hE hNonzero (N v)).1]
    with p distBound2 hζ hCoeffBound15 hWitness
  simpa [fun v => frame_norm_eq_of_nondegenerate hζ (hWitness v) hCoeffBound15 w] using distBound2.2

theorem eventually_shear_eval_gram_lower (hn : 0 < R.n) (hE : R.PrimePowerApproximation Z E) (hNonzero : α ≠ γ) (hN : Function.Injective N)
    (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.ExpBounded s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.indexedPrimeFilter,
    k * MetricCone.norm2 (linearUpdateFrame S E α γ w s₁ s₂ p) ^ 2 - (mass2 R.n (S.numerator p.1) (fun j => w (α, j)) -
        mass2 R.n (S.numerator p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤ MetricCone.pairing2
      (perfectFieldFiltrationFamily N (fun v => integerShearFrame S E α γ w (N v)) s₁ s₂ p) (linearUpdateFrame S E α γ w s₁ s₂ p) := by
  filter_upwards [S.auxiliary_arithmetic_input α γ w k ε hNonzero hw hε, S.scheme_tensor_admissible, hE.1, eventually_injective_int_cast R hN,
    (hE.shearMatrix hNonzero h₂ unit (χ := s₁)).1, cast_coprime_pair_ne_zero h₂ unit, ModularEquidistribution.eventually_isUnit_mod h₂ unit]
    with p bound hζ hu inj hCoeffBound15 ne hRatio8
  simpa [reduce_prime_pow_int_cast hn, frame_norm_eq_of_nondegenerate hζ hCoeffBound15 hu w] using bound (E p) (N ·) (s₂ p.1) (s₁ p.1)
    (residueRatio s₁ s₂ p) hu (by simpa [reduce_prime_pow_int_cast hn] using inj) hRatio8
    (by rw [reduce_prime_pow_int_cast hn, reduce_prime_pow_int_cast hn, residueRatio, div_mul_cancel₀ _ ne])

end AuxiliaryTheory.GrowthScaleModels.ClassWordReduction
