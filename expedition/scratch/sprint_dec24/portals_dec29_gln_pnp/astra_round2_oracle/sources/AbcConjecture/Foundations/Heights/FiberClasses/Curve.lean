module

public import AbcConjecture.Foundations.Heights.FiberClasses.RationalFibers
public import AbcConjecture.Foundations.Heights.Variables.Shear

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.FiberClasses
variable {R : Regime} (S : Setup R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntVariableSeq}
  (E : ∀ p : ℕ × Nat.Primes, σ → NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)

abbrev atNode (u : ℤ) : S.ResidueFiltrationFamily := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
abbrev atPoint (s₁ s₂ : IntegerSeq) : S.ResidueFiltrationFamily := fun p =>
  S.ζ p (Function.update (E p) α fun ω => (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w

variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : IntegerSeq}

theorem hat_node (hE : R.Hat Z E) (hne : α ≠ γ) (u : ℤ) :
    R.Hat (Function.update Z α (Z α + (fun _ => u : IntegerSeq) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa only [one_smul, Pi.one_apply, Int.cast_one, one_mul] using
    hE.shear hne (β := 1) (χ := fun _ => u) (Regime.exp_const 1) (.of_forall fun _ => one_ne_zero)

theorem strong_lip (hN : Function.Injective N) (u u' : Fin k → S.ResidueFiltrationFamily) (s₁ s₂ : IntegerSeq) : ∀ᶠ p in R.mostP,
    dist (strong N u s₁ s₂ p) (strong N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      HCone.nrm (strong N u s₁ s₂ p) ≤ ∑ v, HCone.nrm (u v p) :=
  (nodes_injective R hN).mono fun p hp =>
    hS_lip (S.A.res p.2).mass p.2 (primeFieldPoint_injective.comp hp) (fun v => u v p) (fun v => u' v p) (ptK (slope s₁ s₂ p))

theorem nrm_curve_le (hE : R.Hat Z E) (hne : α ≠ γ) (hN : Function.Injective N) (h₂ : R.Exp s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.mostP,
    HCone.nrm (strong N (fun v => atNode S E α γ w (N v)) s₁ s₂ p) ≤ k * HCone.nrm (atPoint S E α γ w s₁ s₂ p) := by
  filter_upwards [strong_lip S hN (fun v => atNode S E α γ w (N v)) 0 s₁ s₂, S.isZeta,
    eventually_all.2 fun v => (hat_node hE hne (N v)).1, (hE.shear hne (χ := s₁) h₂ unit).1] with p lip zeta node point
  refine lip.2.trans_eq ?_
  rw [Finset.sum_congr rfl fun v _ => nrm_zeta_eq zeta (node v) point w, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

theorem inner_curve_atPoint_ge (hn : 0 < R.n) (hE : R.Hat Z E) (hne : α ≠ γ) (hN : Function.Injective N)
    (hw : Interlace (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.Exp s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.mostP,
    k * HCone.nrm (atPoint S E α γ w s₁ s₂ p) ^ 2 -
        (mass R.n (S.kp p.1) (fun j => w (α, j)) - mass R.n (S.kp p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤
      HCone.ip (strong N (fun v => atNode S E α γ w (N v)) s₁ s₂ p) (atPoint S E α γ w s₁ s₂ p) := by
  filter_upwards [S.curveBound α γ w k ε hne hw hε, S.isZeta, hE.1, (hE.shear hne (χ := s₁) h₂ unit).1,
    nodes_injective R hN, cast_ne_zero h₂ unit, R.mostPrimes_not_dvd s₂ h₂ unit] with p c2 zeta unif point inj ne ndvd
  have isUnit : IsUnit (s₂ p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 ndvd).pow_left
  have bound := c2 (E p) (fun v => N v) (s₂ p.1) (s₁ p.1) (slope s₁ s₂ p) unif
    (by simpa only [reduceModPrime_intCast hn] using inj) isUnit
    (by rw [reduceModPrime_intCast hn, reduceModPrime_intCast hn, div_mul_cancel₀ _ ne])
  simp only [reduceModPrime_intCast hn] at bound
  rwa [nrm_zeta_eq zeta point unif w]

end AbcFoundations.Heights.FiberClasses
