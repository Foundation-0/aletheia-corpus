module
public import AbcConjecture.Foundations.Heights.Transfer.LimitCone02
import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanProperties
import AbcConjecture.Foundations.Heights.JetTiling.SinglePart
import AbcConjecture.Foundations.Heights.ZetaClasses.TameLift

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.ExactSetup
open Heights HCone

theorem mass_eq (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : Heights.mass n κ a = Heights.mass n 1 a * κ := by
  simp only [Heights.mass, Finset.sum_mul, mul_one]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem nrm_zeta_sq {ζ : Comb W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : IsZeta ζ κ κ₁ l) {E : σ → NameSampleSpace → ZMod (p ^ n)}
    (hE : Unif fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    nrm (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * gram σ n 1 x y * a y) * κ := by
  rw [← coneInner_self, h.gram E a a hE]
  simp only [Finset.sum_mul, ZetaClasses.gram_eq σ n κ]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem curveBoundAt_of_near {ζ ζ' : Comb W n} {κ κ' e δ r : ℝ} {α γ : σ} (hne : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (near : ∀ E : σ → NameSampleSpace → ZMod (p ^ n), (Unif fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → NameSampleSpace → ZMod (p ^ n), (Unif fun ω α => E α ω) → nrm (ζ E a) ≤ r)
    (h : CurveBoundAt ζ κ α γ a k e) :
    CurveBoundAt ζ' κ' α γ a k (e + (Heights.mass n 1 (fun j => a (α, j)) - Heights.mass n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have main := h E N β χ s hE hN hβ hs
  have label : ∀ v, Unif fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using JetTiling.unif_shear hE hne isUnit_one (N v)
  have test := JetTiling.unif_shear hE hne hβ χ
  have inj : Function.Injective fun v => ptK (reduceModPrime (N v)) := JetTiling.injective_primeFieldPoint.comp hN
  have hδ : 0 ≤ δ := dist_nonneg.trans (near E hE)
  have hr : 0 ≤ r := (nrm_nonneg _).trans (size E hE)
  have size' : ∀ E : σ → NameSampleSpace → ZMod (p ^ n), (Unif fun ω α => E α ω) → nrm (ζ' E a) ≤ nrm (ζ E a) + δ :=
    fun E hE => (dist_triangle _ (ζ E a) _).trans (by linarith [near E hE, show dist (ζ E a) 0 = nrm (ζ E a) from rfl])
  obtain ⟨lip, bound⟩ := hS_lip W.mass p inj (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a)
    (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (ptK s)
  have lip' := lip.trans (Finset.sum_le_card_nsmul _ _ δ fun v _ => (dist_comm _ _).trans_le (near _ (label v)))
  have bound' := bound.trans (Finset.sum_le_card_nsmul _ _ r fun v _ => size _ (label v))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lip' bound'
  set h := hS p (fun v => ptK (reduceModPrime (N v))) (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (ptK s)
  set h' := hS p (fun v => ptK (reduceModPrime (N v))) (fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a) (ptK s)
  set w := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set w' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have first : ip h w - ip h w' ≤ k * r * δ := (product_sub_product_le h w w').trans
    (mul_le_mul bound' (dist_comm w w' ▸ near _ test) dist_nonneg (by positivity))
  have second : ip w' h - ip w' h' ≤ (r + δ) * (k * δ) := (product_sub_product_le w' h h').trans
    (mul_le_mul ((size' _ test).trans (by linarith [size _ test])) lip' dist_nonneg (by positivity))
  have square : nrm (ζ' E a) ^ 2 ≤ nrm (ζ E a) ^ 2 + δ * (2 * r + δ) := by
    have := pow_le_pow_left₀ (nrm_nonneg _) (size' E hE) 2
    nlinarith [mul_le_mul_of_nonneg_left (size E hE) hδ]
  rw [coneInner_comm w' h, coneInner_comm w' h'] at second
  rw [mass_eq n κ, mass_eq n κ] at main
  rw [mass_eq n κ', mass_eq n κ']
  nlinarith [mul_le_mul_of_nonneg_left square (Nat.cast_nonneg (α := ℝ) k)]
end Prime

variable {R : Regime} (S : Setup R) {ζ : ∀ p : ℕ × Nat.Primes, Comb (p := p.2) (S.A.res p.2) R.n}

abbrev NearZeta (ζ : ∀ p : ℕ × Nat.Primes, Comb (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.mostP, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), Unif (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem exists_nrm_le {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.mostP,
    ∀ E : σ → NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n), (Unif fun ω α => E α ω) → nrm (S.ζ p E a) ≤ c * S.lam p.1 := by
  set g := ∑ x, ∑ y, (a x : ℝ) * gram σ R.n 1 x y * a y
  refine ⟨√(g * S.κ + 1), ?_⟩
  filter_upwards [((S.kappa_tendsto.comp R.tendsto_fst_mostPrimes).const_mul g).eventually_le_const (lt_add_one _), S.isZeta,
    ZetaClasses.lam_pos (S := S)] with p hp hζ pos E hE
  rw [Function.comp_apply, ← mul_div_assoc, ← nrm_zeta_sq hζ hE, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

variable {S}

theorem curveBound_near {kp : ℕ → ℝ} (lim : Tendsto (fun i => kp i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (near : NearZeta S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (hne : α ≠ γ) (ha : Interlace (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.mostP, CurveBoundAt (ζ p) (kp p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, size⟩ := exists_nrm_le S a
  set t := ∑ q, (a q : ℝ)
  set m := Heights.mass R.n 1 (fun j => a (α, j)) - Heights.mass R.n 1 fun j => a (γ, j)
  have third : 0 < ε / 3 := by positivity
  have cont : Tendsto (fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun x : ℝ => 2 * k * (x * t * (2 * c + x * t))).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨x, small, hx⟩ := ((cont.eventually_le_const third).and self_mem_nhdsWithin).exists
  have loss := ((S.kappa_tendsto.sub lim).const_mul m).comp R.tendsto_fst_mostPrimes
  rw [sub_self, mul_zero] at loss
  filter_upwards [S.curveBound α γ a k _ hne ha third, near x hx, size, loss.eventually_le_const third, ZetaClasses.lam_pos (S := S)]
    with p old near size loss pos E N β χ s hE hN hβ hs
  refine le_trans (sub_le_sub_left ?_ _) (curveBoundAt_of_near hne (fun E => near E a) size old E N β χ s hE hN hβ hs)
  rw [Function.comp_apply, ← sub_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at loss
  nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg (S.lam p.1 : ℝ))]

theorem near_single (near : NearZeta S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.mostP, Unif fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.mostP]
      fun p => (S.lam p.1 : ℝ) := by
  refine .of_bound fun ε hε => ?_
  filter_upwards [near ε hε, hE] with p near hE
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  refine (near (E p) _ hE).trans_eq ?_
  rw [← NNReal.coe_sum, Finset.sum_pi_single']
  simp

theorem reduces_near (near : NearZeta S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.mostP, Unif fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.mostP] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.mostP] fun p => (S.lam p.1 : ℝ) :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ => (Real.norm_of_nonneg dist_nonneg).trans_le
    ((dist_triangle_right _ _ _).trans (le_abs_self _)))) (red.add (near_single near hE j))

end AbcFoundations.WittJets.ExactSetup
