module

public import AbcConjecture.Foundations.Heights.Transfer.Reduction
public import AbcConjecture.Foundations.Heights.ZetaClasses.GoodPrimes
public import AbcConjecture.Foundations.Heights.ZetaClasses.OnePrime
import AbcConjecture.Foundations.Heights.TameOperations.Scale
import AbcConjecture.Foundations.Preliminaries.Filtrations.GradingInvariants

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.ZetaClasses
open HCone
variable {R : Regime} {S : Setup R} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem near_box {w₁ w₂ v₁ v₂ : S.ResidueFiltrationFamily} (h : S.Near w₁ w₂) (h' : S.Near v₁ v₂) :
    S.Near (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ =>
    (Real.norm_of_nonneg dist_nonneg).trans_le ((HCone.dist_box _ _ _ _).trans (le_abs_self _)))) (h.add h')

theorem hat_near_unit {Z : Unit → IntVariableSeq} {E E'} (h : R.Hat Z E) (h' : R.Hat Z E') (a) :
    S.Near (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have root : (fun p => √(JetTheory.H fun ω => E p () ω - E' p () ω)) =o[R.mostP] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using (tendsto_H_sub h h').sqrt)
  have bound := ((isBigO_refl (fun p : ℕ × Nat.Primes => (S.lam p.1 : ℝ)) R.mostP).const_mul_left
    (4 * ∑ j, a ((), j) : ℝ≥0)).mul_isLittleO root
  refine IsBigO.trans_isLittleO (.of_bound' ?_) (by simpa only [mul_one] using bound)
  filter_upwards [S.isZeta, h.1, h'.1] with p hζ hE hE'
  refine (Real.norm_of_nonneg dist_nonneg).trans_le (le_trans ?_ (le_abs_self _))
  refine (hζ.mod _ _ a (unif_unit hE) (unif_unit hE')).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)}

theorem tendsto_inner_zeta_gram (hE : ∀ᶠ p in R.mostP, Unif fun ω α => E p α ω) (a b) :
    Tendsto (fun p => HCone.ip (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.mostP
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * gram σ R.n S.κ x y * b y)) := by
  have factor : ∀ κ : ℝ, ∑ x, ∑ y, (a x : ℝ) * gram σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * gram σ R.n 1 x y * b y) * κ := fun κ => by
    simp only [Finset.sum_mul, gram_eq σ R.n κ]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [factor]
  refine ((S.kappa_tendsto.comp R.tendsto_fst_mostPrimes).const_mul _).congr' ?_
  filter_upwards [S.isZeta, hE] with p hζ hp
  rw [hζ.gram _ a b hp, factor (S.kp p.1), mul_div_assoc, Function.comp_apply]

theorem lam_pos : ∀ᶠ p in R.mostP, (0 : ℝ) < S.lam p.1 :=
  (R.tendsto_fst_mostPrimes.eventually (TameOperations.one_le_lam S)).mono fun _ h => one_pos.trans_le h

theorem nrm_zeta_le (hE : ∀ᶠ p in R.mostP, Unif fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.mostP, HCone.nrm (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  refine ⟨√(∑ x, ∑ y, (a x : ℝ) * gram σ R.n S.κ x y * a y + 1), ?_⟩
  filter_upwards [(tendsto_inner_zeta_gram hE a a).eventually_le_const (lt_add_one _), lam_pos (S := S)] with p hp pos
  rw [HCone.coneInner_self, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

theorem exists_class {y : ℕ → S.A.M.F} (adm : S.Adm y) (hE : ∀ᶠ p in R.mostP, Unif fun ω α => E p α ω) {a}
    (near : S.Near (fun p => S.A.reduceFiltration p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X, S.Rep y x.1 := by
  obtain ⟨c, hc⟩ := nrm_zeta_le (S := S) hE a
  obtain ⟨x, rep⟩ := adm.exists_rep ⟨1 + c, by
    filter_upwards [exists_prime (hc.and (near.def one_pos))] with i ⟨P, h₁, h₂⟩
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
    rw [← Arith.norm_reduceFil P, add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₂ h₁)⟩
  refine ⟨⟨x, rep.tame fun ε hε => ?_⟩, rep⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * c ^ 2 / (ε / 3))
  have pos : (0 : ℝ) < A := lt_of_le_of_lt (by positivity) hA
  have small : 2 * c ^ 2 / A ≤ ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hA
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨A, ?_⟩
  filter_upwards [exists_prime ((S.isZeta.and hE).and
    ((hc.and (near.def (show 0 < ε / 3 by positivity))).and (lam_pos (S := S))))] with i ⟨P, ⟨hζ, hu⟩, ⟨h₁, h₂⟩, h₃⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
  have tail := dist_zeta_clip_le hζ hu a (A := A) (t := S.lam i) (by exact_mod_cast pos) (by exact_mod_cast h₃) h₁
  have move := dist_clip_le_two_mul_dist_add (S.A.reduceFiltration P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)
  rw [Fil.dist_clip_eq_of_law_eq₂ (Arith.reduceFil_law P (y i))] at move
  have := mul_le_mul_of_nonneg_right small h₃.le
  push_cast at tail
  linarith

end AbcFoundations.Heights.ZetaClasses
