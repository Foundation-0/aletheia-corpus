module

public import AbcConjecture.Foundations.Heights.Transfer.Reduction
import AbcConjecture.Foundations.Heights.FiberClasses.Reduction
import AbcConjecture.Foundations.Heights.TameOperations.Scale

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.FiberClasses
variable {R : Regime} {S : Setup R} {k : ℕ} {x z : S.X} {u h w : S.ResidueFiltrationFamily} {δ μ : ℕ × Nat.Primes → ℝ} {tl m : ℝ}

private theorem limit_eps (hk : 0 < k) (hx : S.Red x u) (hz : S.Red z w)
    (near : ∀ᶠ p in R.mostP, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.mostP (𝓝 (k * tl)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.mostP (𝓝 m))
    (norm : ∀ᶠ p in R.mostP, HCone.nrm (h p) ≤ k * HCone.nrm (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.mostP, k * HCone.nrm (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ HCone.ip (h p) (w p)) :
    k * nrm z ^ 2 - (m + ε) - k * tl * nrm z ≤ ip x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tl + √(2 * (m + ε) / k) := by
  have each : ∀ᶠ p in R.mostP, (0 : ℝ) < S.lam p.1 ∧
      k * HCone.nrm (w p) ^ 2 - (μ p + ε * (S.lam p.1 : ℝ) ^ 2) - δ p * HCone.nrm (w p) ≤ HCone.ip (u p) (w p) ∧
      dist ((k : ℝ≥0)⁻¹ • u p) (w p) ≤ δ p / k + √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) := by
    filter_upwards [near, norm, c2, R.tendsto_fst_mostPrimes.eventually (TameOperations.one_le_lam S)] with p near norm c2 one
    exact ⟨by linarith, near_curve hk norm rfl (by rwa [← sub_sub]) near⟩
  constructor
  · refine le_of_tendsto_of_tendsto ((((hz.tendsto_nrm.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub
      (hδ.mul hz.tendsto_nrm)) (hx.tendsto_inner_of_reduces hz) (each.mono fun p ⟨pos, prod, _⟩ => ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right prod (sq_nonneg _))
    field_simp
  · have bound := (hδ.div_const k).add (((hμ.add_const ε).const_mul 2).div_const k).sqrt
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')] at bound
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendsto_dist hz) bound (each.mono fun p ⟨pos, _, gap⟩ => ?_)
    refine (div_le_div_of_nonneg_right gap pos.le).trans (le_of_eq ?_)
    have root : 2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k =
        2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k / (S.lam p.1 : ℝ) ^ 2 := by field_simp
    simp only [root]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq pos.le, add_div, div_right_comm]

theorem limit (hk : 0 < k) (hx : S.Red x u) (hz : S.Red z w) (near : ∀ᶠ p in R.mostP, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.mostP (𝓝 (k * tl)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.mostP (𝓝 m))
    (norm : ∀ᶠ p in R.mostP, HCone.nrm (h p) ≤ k * HCone.nrm (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.mostP,
      k * HCone.nrm (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ HCone.ip (h p) (w p)) :
    k * nrm z ^ 2 - m - k * tl * nrm z ≤ ip x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tl + √(2 * m / k) := by
  have all := fun ε hε => limit_eps hk hx hz near hδ hμ norm (c2 ε hε)
  refine ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(all ε hε).1], ?_⟩
  have cont : Tendsto (fun ε : ℝ => tl + √(2 * (m + ε) / k)) (𝓝 0) (𝓝 (tl + √(2 * m / k))) :=
    (by fun_prop : Continuous fun ε : ℝ => tl + √(2 * (m + ε) / k)).tendsto' 0 _ (by rw [add_zero])
  exact ge_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => (all ε hε).2)

theorem tendsto_mass (S : Setup R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => mass R.n (S.kp p.1) a / (S.lam p.1 : ℝ) ^ 2) R.mostP (𝓝 (mass R.n S.κ a)) := by
  simp only [mass, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (S.kappa_tendsto.comp R.tendsto_fst_mostPrimes).const_mul _

end AbcFoundations.Heights.FiberClasses
