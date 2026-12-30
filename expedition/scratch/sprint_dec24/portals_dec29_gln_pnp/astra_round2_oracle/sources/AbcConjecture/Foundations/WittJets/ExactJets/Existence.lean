module
public import AbcConjecture.Foundations.WittJets.ExactJets.Lifts
public import AbcConjecture.Foundations.Heights.Transfer.LimitCone02
public import AbcConjecture.Foundations.Heights.Transfer.TilingLaws
public import AbcConjecture.Foundations.JetTheory.Lifts
public import AbcConjecture.Foundations.Heights.Variables.Shear
import AbcConjecture.Foundations.Heights.LiftSum.CurveBound
import AbcConjecture.Foundations.WittJets.ExactJets.Existence.Perturbation
import AbcConjecture.Foundations.WittJets.ExactJets.Existence.IntervalTiling

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open Heights Heights.LiftSum

theorem exists_setup_near {R : Regime} (S : Setup R) (kp kp₁ : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, Comb (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => kp i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (lim₁ : Tendsto (fun i => kp₁ i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.mostP, IsZeta (ζ p) (kp p.1) (kp₁ p.1) (S.lam p.1))
    (near : ∀ ε > 0, ∀ᶠ p in R.mostP, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), Unif (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : Setup R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.kp = kp ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : JetTheory.ResData p.2, Comb (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.mostP, q p _ (ζ p)) → ∀ᶠ p in R.mostP, q p _ (S'.ζ p) :=
  ⟨{ S with
      kp := kp
      kp₁ := kp₁
      kappa_tendsto := lim
      kp₁_lim := lim₁
      ζ := ζ
      isZeta := zeta
      curveBound := fun _ _ _ k _ hne ha hε => ExactSetup.curveBound_near lim near k hne ha hε
      lift := fun z hz j => by
        obtain ⟨L, y, E, size, adm, height, hat, red⟩ := S.lift z hz j
        exact ⟨L, y, E, size, adm, height, hat, ExactSetup.reduces_near near hat.1 red⟩ },
    rfl, rfl, rfl, fun _ h => h⟩

theorem exists_setup_exact {A : Arith} (d : Degree A) {C} (hA : d.HeightLaws C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : Regime) : ∃ S : Setup R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.mostP, Exact (S.ζ p) (S.kp p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, both, hκ, hκ₁⟩ := ExactSetup.exists_tiled_exact (lifts_hasExact d hA) R.n h0 h1
  have hT := both.mono fun _ h => h.1
  have large := R.hJ.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  let S : Setup R := {
    A := A
    d := d
    c₀ := C
    hA := hA
    lam := fun i => lamOf b (R.J i)
    lam_top := tendsto_nat_ceil_atTop.comp ((tendsto_log_pow (by omega)).comp R.hJ)
    lam_ge := large.mono fun i ht => (le_self_pow₀ (by linarith) (by omega)).trans le_lamOf
    lam_le := by
      filter_upwards [large, R.hJ.eventually (eventually_log_pow_le (b + 1) (by norm_num : (0 : ℝ) < 1 / 20))]
        with i ht le using (lamOf_le ht).trans le
    κ := (1 - θ ^ 2) / 2
    κ₁ := 1 - θ
    κ_pos := by nlinarith
    kp := fun i => kap (R.J i) (Λ (R.J i))
    kp₁ := fun i => kap₁ (R.J i) (Λ (R.J i))
    kappa_tendsto := hκ.comp R.tendsto_J
    kp₁_lim := hκ₁.comp R.tendsto_J
    ζ := fun p => ζ (R.J p.1) p.2
    isZeta := isZeta_mostPrimes hT
    curveBound := fun _ _ _ k _ hne ha hε => curveBoundAt_mostPrimes hT hκ k hne ha hε
    lift := fun _ hz j => exists_lift hA hb hT hκ hz j }
  have lim := ExactSetup.tendsto_of_between (g := fun J => windowFirstMoment (eta J) (Λ J)) 2 (fun _ => sq_nonneg _) hκ
    (hT.mono fun _ h => ExactSetup.windowFirstMoment_bounds (eta_mem h.large).1 (eta_mem h.large).2 fun l hl => (h.mem l hl).1)
  have lim₁ := ExactSetup.tendsto_of_between (g := fun J => kapX₁ (eta J) (Λ J)) 1 (fun _ => Nat.cast_nonneg _) hκ₁
    (hT.mono fun _ h => by
      simpa only [pow_one] using
        ExactSetup.kapX₁_bounds (eta_mem h.large).1 (eta_mem h.large).2 fun l hl => (h.mem l hl).1)
  have beside : ∀ᶠ p in R.mostP, ExactSetup.Beside (eta (R.J p.1)) (Λ (R.J p.1)) (lamOf b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [mostPrimes_window, R.tendsto_fst_mostPrimes.eventually (along both)] with p win h using h.2 p.2 win.1 win.2
  have small := (tendsto_eta.const_mul √(2 * R.n)).comp (R.tendsto_J.comp R.tendsto_fst_mostPrimes)
  rw [mul_zero] at small
  obtain ⟨S', e, e₁, kp, keep⟩ := exists_setup_near S (fun i => windowFirstMoment (eta (R.J i)) (Λ (R.J i)))
    (fun i => kapX₁ (eta (R.J i)) (Λ (R.J i))) (fun p => ζ' (R.J p.1) p.2) (lim.comp R.tendsto_J)
    (lim₁.comp R.tendsto_J) (beside.mono fun _ h => h.isZeta) fun ε hε => by
      filter_upwards [beside, small.eventually_le_const hε] with p h le σ _ _ E a hE
      exact (h.near E a hE).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (by positivity)) (Nat.cast_nonneg _))
  refine ⟨S', e, e₁, ?_⟩
  rw [kp]
  exact keep (fun p _ ξ => Exact ξ (windowFirstMoment (eta (R.J p.1)) (Λ (R.J p.1)))) (beside.mono fun _ h => h.exact)

end AbcFoundations.WittJets
