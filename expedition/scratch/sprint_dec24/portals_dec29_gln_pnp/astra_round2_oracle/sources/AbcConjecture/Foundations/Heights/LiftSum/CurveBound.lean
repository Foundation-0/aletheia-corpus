module

public import AbcConjecture.Foundations.Heights.LiftSum.Scale
public import AbcConjecture.Foundations.Heights.Transfer.LimitCone02
public import AbcConjecture.Foundations.Heights.Transfer.TilingLaws

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.LiftSum
open Regime

variable {A : Arith} {d : Degree A} {R : Regime} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, Comb (p := P) (A.res P) R.n} {κ : ℝ}

theorem along {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) := tendsto_J.eventually h

theorem mostPrimes_window :
    ∀ᶠ p in R.mostP, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  rw [R.eventually_mostPrimes₂]
  filter_upwards [R.most_mem_window, R.most_fst.eventually (along (eventually_ge_atTop 1))] with p h hJ _
  exact ⟨(R.prime_and_bounds_of_mem_window h hJ).2.1, (R.prime_and_bounds_of_mem_window h hJ).2.2.1⟩

theorem mostPrimes_scale_le : ∀ᶠ p in R.mostP, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [mostPrimes_window, R.tendsto_fst_mostPrimes.eventually (along (eventually_ge_atTop 1))] with p h hJ
  exact (le_self_pow₀ hJ (by norm_num)).trans h.1

theorem isZeta_mostPrimes (hT : ∀ᶠ J in atTop, Tiled d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.mostP,
    IsZeta (ζ (R.J p.1) p.2) (kap (R.J p.1) (Λ (R.J p.1))) (kap₁ (R.J p.1) (Λ (R.J p.1))) (lamOf b (R.J p.1)) := by
  filter_upwards [mostPrimes_window, R.tendsto_fst_mostPrimes.eventually (along hT)] with p win h
  obtain ⟨𝒥, hζ, -⟩ := h.jets
  have := isZeta_tile (𝒥 p.2 win.1 win.2) (lamOf b (R.J p.1)) (eta_mem h.large)
    fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans le_lamOf⟩
  rwa [← (hζ p.2 win.1 win.2).2] at this

theorem curveBound_error (hT : ∀ᶠ J in atTop, Tiled d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => kap J (Λ J) / (lamOf b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → eta J * (R.n * kap J (Λ J)) + c * ((Λ J).card + 1) ^ 2 * (lamOf b J : ℝ) ^ 2 / P ≤
      ε * (lamOf b J : ℝ) ^ 2 := by
  have small := (tendsto_eta.mul (hκ.const_mul (R.n : ℝ))).add ((tendsto_log_pow_div 6).const_mul |c|)
  rw [zero_mul, mul_zero, add_zero] at small
  filter_upwards [hT, small.eventually_le_const hε, eventually_gt_atTop 0] with J h le hJ P hP
  have lam := one_le_lamOf (b := b) h.large
  have ht := h.large
  have card : ((Λ J).card + 1 : ℝ) ≤ Real.log J ^ 3 := by nlinarith [h.card]
  have second : c * ((Λ J).card + 1) ^ 2 / P ≤ |c| * (Real.log J ^ 6 / J) := by
    rw [mul_div_assoc, show 6 = 3 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) (div_nonneg (sq_nonneg _) (hJ.le.trans hP))).trans ?_
    gcongr
  rw [← div_le_iff₀ (by positivity), add_div, mul_div_assoc, mul_div_assoc, div_right_comm,
    mul_div_cancel_right₀ _ (by positivity)]
  linarith

theorem curveBoundAt_mostPrimes (hT : ∀ᶠ J in atTop, Tiled d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => kap J (Λ J) / (lamOf b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ} (hne : α ≠ γ)
    (ha : Interlace (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.mostP,
      CurveBoundAt (ζ (R.J p.1) p.2) (kap (R.J p.1) (Λ (R.J p.1))) α γ a k (ε * (lamOf b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := curveBound_tile hne a ha k
  filter_upwards [mostPrimes_window, mostPrimes_scale_le, R.tendsto_fst_mostPrimes.eventually (along (hT.and ((curveBound_error hT hκ c hε).and
    (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ)))))] with p win hP ⟨h, err, hk⟩
  obtain ⟨𝒥, hζ, -⟩ := h.jets
  have main := hc p.2 _ _ _ (𝒥 p.2 win.1 win.2) (lamOf b (R.J p.1)) (hζ _ _ _).1 (eta_mem h.large).1
    (eta_mem h.large).2 (fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans le_lamOf⟩) (Nat.cast_le.1 (hk.trans hP))
  rw [← (hζ p.2 win.1 win.2).2] at main
  intro E N β χ s hE hN hβ hs
  exact le_trans (sub_le_sub_left (err _ hP) _) (main E N β χ s hE hN hβ hs)

theorem exists_auxiliary_data {z : ℕ → ℝ} (hz : R.IsSize z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, Unif fun ω α => E p α ω) ∧
      ∀ᶠ p in R.mostP, (pr fun ω => ∃ α, E p α ω ≠ (JetTheory.sized (z p.1) 0 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4 := by
  choose E unif hE using fun p : ℕ × Nat.Primes => exists_hat_sized (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, unif, ?_⟩
  have power : ∀ᶠ p in R.mostP, R.J p.1 * (((p.2 : ℕ) ^ (R.n + 1) : ℕ) : ℝ) ≤ Real.exp (R.LogScaleSq p.1) :=
    ShearDivision.mostPrimes_mul_pow_le_exp (R := { R with n := R.n + 1 })
  filter_upwards [power, mostPrimes_window, R.tendsto_fst_mostPrimes.eventually (hz.1.and (hz.nonneg.and
    (along (eventually_ge_atTop 2))))] with p hp win ⟨low, h₀, hJ⟩
  refine (hE p h₀).trans ?_
  have four : R.J p.1 ^ 4 ≤ (p.2 : ℕ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans win.1
  rw [inv_pow, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hp.trans (Real.exp_le_exp.2 low))
  push_cast
  rw [pow_succ _ R.n, mul_assoc]
  gcongr

theorem isLittleO_lamOf {ι : Type} {l : Filter ι} {J f : ι → ℝ} (hJ : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (lamOf b (J x) : ℝ) := by
  refine .of_bound fun ε hε => ?_
  have small := (tendsto_inv_log.comp hJ).const_mul 10
  rw [mul_zero] at small
  filter_upwards [h, small.eventually_le_const hε, hJ.eventually_ge_atTop 1] with x hx le one
  rw [Real.norm_natCast]
  exact hx.trans (mul_le_mul le le_lamOf (pow_nonneg (Real.log_nonneg one) b) hε.le)

theorem sq_le_inv_mul {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) hb

theorem red_bound {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have t₀ : 0 < t := by linarith
  have root : t ^ 2 * √e ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 he) (sq_nonneg t)
  have inv : t ^ 2 * t⁻¹ ^ 5 ≤ t⁻¹ := by
    rw [show t ^ 2 * t⁻¹ ^ 5 = t⁻¹ ^ 3 by field_simp]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  linarith [sq_le_inv_mul ht hb, mul_le_mul_of_nonneg_right inv (pow_pos t₀ b).le]

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : IntVariableSeq} {y : ℕ → A.M.F} {bad : ℕ → Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem exists_choice {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (junk : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  have all : ∀ i, ∃ x, p i x ∧ ((∃ x, p i x ∧ q i x) → q i x) := fun i => by
    by_cases good : ∃ x, p i x ∧ q i x
    · exact good.imp fun _ hx => ⟨hx.1, fun _ => hx.2⟩
    · exact (junk i).imp fun _ hx => ⟨hx, fun h => absurd h good⟩
  choose f hp hq using all
  exact ⟨f, hp, h.mono hq⟩

theorem exists_sums (hA : d.HeightLaws c) (hT : ∀ᶠ J in atTop, Tiled d b C J (Λ J) (ζ J)) (hz : R.IsSize z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (bad : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.Fin' (y i) ∧ HarderNarasimhan.IsIntegerLabel (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ∀ᶠ i in (R.U : Filter ℕ),
        IsSumLift d c b C (R.J i) (kap (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (JetTheory.sized (z i) 0) (y i) (bad i)
          (err i) := by
  obtain ⟨c', hc', high⟩ := hz.2
  obtain ⟨f, hf⟩ := exists_choice (l := (R.U : Filter ℕ))
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.Fin' x.1 ∧ HarderNarasimhan.IsIntegerLabel x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (q := fun i x => IsSumLift d c b C (R.J i) (kap (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (JetTheory.sized (z i) 0)
      x.1 x.2.1 x.2.2) (fun _ => ⟨(0, ∅, 0), .zero, HarderNarasimhan.IsIntegerLabel.zero.of_le (Nat.zero_le _)⟩) (by
    filter_upwards [along hT, hz.1, high, hz.nonneg, along (eventually_ge_atTop 0),
      along (Real.tendsto_log_atTop.eventually_ge_atTop C)] with i h low high h₀ hJ hC
    have above : C * Real.log (R.J i) ≤ z i := by
      rw [LogScaleSq, sq] at low
      exact (mul_le_mul_of_nonneg_right hC (by linarith [h.large])).trans low
    obtain ⟨y, bad, err, hy⟩ := h.exists_isSumLift hA j above
      (high.trans (mul_le_mul_of_nonneg_right hc'.le hJ)) (JetTheory.hasSize_sized hJ h₀ 0)
    exact ⟨(y, bad, err), hy⟩)
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hf⟩

theorem height_le (hc : 0 ≤ c) (hκ : Tendsto (fun J => kap J (Λ J) / (lamOf b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.IsSize z) (h : ∀ᶠ i in (R.U : Filter ℕ), IsSumLift d c b C (R.J i) (kap (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (bad i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.sz z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((lamOf b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have factor : Tendsto (fun J : ℝ => 1 + 3 / √(Real.log J)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).const_add 1
  have main := (((factor.mul_const ((j : ℕ) + 1 : ℝ)).mul hκ).comp R.tendsto_J).mul hz.tendsto
  have margin := (((tendsto_log_pow_div (2 + b + C)).const_mul 2).add
    ((tendsto_log_pow_div (2 + (b + 5) * 2)).const_mul (4 * c))).comp R.tendsto_J
  have both := main.add margin
  simp only [add_zero, mul_zero, one_mul] at both
  refine ⟨_, both, ?_⟩
  filter_upwards [h, along (Real.tendsto_log_atTop.eventually_ge_atTop 3), along (eventually_gt_atTop 0)]
    with i hi ht hJ T
  refine (hi.height T).trans ?_
  have lam := one_le_lamOf (b := b) ht
  simp only [Function.comp]
  set t := Real.log (R.J i)
  set l : ℝ := (lamOf b (R.J i) : ℝ)
  have rest : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) * l ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ lam)
  refine (add_le_add le_rfl rest).trans_eq ?_
  field_simp
  ring

theorem reduces (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ), IsSumLift d c b C (R.J i) (kap (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (bad i) (err i))
    (defect : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)} (unif : ∀ p, Unif fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.mostP, (pr fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.reduceFiltration p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.mostP]
      fun p => (lamOf b (R.J p.1) : ℝ) := by
  have share : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_pow three_ne_zero, mul_zero, Function.comp] using
      ((tendsto_inv_log.comp R.tendsto_J).pow 3).const_mul 2
  have good : ∀ᶠ p in R.mostP, (p.2 : ℕ) ∉ bad p.1 :=
    R.eventually_mostPrimes₂.2 ((R.most_of_bad bad _ share (h.mono fun i hi => hi.bad_le)).mono fun _ hp _ => hp)
  refine isLittleO_lamOf (R.tendsto_J.comp R.tendsto_fst_mostPrimes) ?_
  filter_upwards [good, hat, mostPrimes_window, R.mostPrimes_le_of_sum_le err (h.mono fun i hi => hi.err_nonneg) defect,
    R.tendsto_fst_mostPrimes.eventually (h.and (along ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
      ((eventually_log_pow_le (b + 5) one_pos).and (eventually_ge_atTop 8)))))]
    with p good hat win small ⟨sum, ht, range, hJ⟩
  rw [abs_of_nonneg dist_nonneg]
  refine (sum.red p.2 win.1 win.2 good _ (unif p) hat).trans (red_bound ht hb ?_)
  rw [Real.rpow_one] at range
  calc 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
        have := sum.err_nonneg p.2
        gcongr
    _ = 1 := by field_simp

theorem exists_lift (hA : d.HeightLaws c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop, Tiled d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => kap J (Λ J) / (lamOf b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.IsSize z) (j : Fin R.n) :
    ∃ (L : IntVariableSeq) (y : ℕ → A.M.F) (E : _), R.HasSize L z ∧ Adm d R (fun i => lamOf b (R.J i)) y ∧
      ulim R.U (fun i => d.D (y i) / ((lamOf b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.sz z ∧
      R.Hat (fun _ : Unit => L) E ∧
      (fun p => dist (A.reduceFiltration p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.mostP]
        fun p => (lamOf b (R.J p.1) : ℝ) := by
  have large := along (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  obtain ⟨y, bad, err, fin, sum⟩ := exists_sums hA hT hz j
  obtain ⟨g, lim, bound⟩ := height_le hA.nonneg hκ hz sum
  set K := (j + 1) * κ * R.sz z + 1
  have hK := lim.eventually_le_const (lt_add_one _)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (lamOf b (R.J i) : ℝ) ^ 2 * R.J i := by
    filter_upwards [large, along (eventually_gt_atTop 0)] with i ht hJ
    exact mul_pos (pow_pos (one_pos.trans_le (one_le_lamOf ht)) 2) hJ
  have height : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((lamOf b (R.J i) : ℝ) ^ 2 * R.J i) ≤ g i := by
    filter_upwards [bound, pos] with i hi h₀
    simpa only [div_le_iff₀ h₀, Finset.sum_empty, add_zero] using hi ∅
  have height' : ∀ᶠ i in (R.U : Filter ℕ), |d.D (y i) / ((lamOf b (R.J i) : ℝ) ^ 2 * R.J i)| ≤ K := by
    filter_upwards [height, hK, pos] with i hi le h₀
    exact (abs_of_nonneg (div_nonneg (d.D_nonneg (fin i).1) h₀.le)).trans_le (hi.trans le)
  have defect : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [bound, hK, pos, large, along (eventually_ge_atTop K), along (eventually_ge_atTop 1),
      along (eventually_log_pow_le ((b + 1) * 2) one_pos)] with i hi le h₀ ht h₁ hJ lam T
    rw [Real.rpow_one, pow_mul] at lam
    have sq : (lamOf b (R.J i) : ℝ) ^ 2 ≤ R.J i := (pow_le_pow_left₀ (Nat.cast_nonneg _) (lamOf_le ht) 2).trans lam
    calc ∑ P ∈ T, err i P * Real.log P ≤ g i * ((lamOf b (R.J i) : ℝ) ^ 2 * R.J i) := by
          linarith [hi T, d.D_nonneg (fin i).1]
      _ ≤ R.J i * (R.J i * R.J i) := by
          gcongr
          exact le.trans h₁
      _ = R.J i ^ 3 := by ring
      _ ≤ R.J i ^ 4 := pow_le_pow_right₀ hJ (by norm_num)
  obtain ⟨E, unif, hat⟩ := exists_auxiliary_data hz
  refine ⟨fun i => JetTheory.sized (z i) 0, y, E, ?_, ⟨fun i => (fin i).1, ⟨_, fun i => (fin i).2, ?_⟩, ?_, ?_⟩,
    le_of_tendsto_of_tendsto (tendsto_ultralimit_of_bounded R.U height') lim height, ⟨.of_forall unif, ?_⟩,
    reduces hb sum defect unif hat⟩
  · exact hasSize_of_law (fun i => loc_sized _) hz
      (negligible_zero₂.mono' (.of_forall fun _ => totalVariation_nonneg _ _) (hz.nonneg.mono fun _ => totalVariation_sized_boxLaw_nonpos))
  · refine .of_bound' ?_
    filter_upwards [large, along (eventually_log_pow_le (b + 5) (by norm_num : (0 : ℝ) < 1 / 10))] with i ht le
    rw [Real.norm_natCast]
    exact (Nat.floor_le (by positivity)).trans (le.trans (le_abs_self _))
  · refine isLittleO_lamOf R.tendsto_J ?_
    filter_upwards [sum, large] with i hi ht
    linarith [hi.mean, sq_le_inv_mul ht hb, sq_nonneg (Real.log (R.J i))]
  · refine .of_bound K ?_
    filter_upwards [height', pos] with i hi h₀
    rwa [abs_div, div_le_iff₀ (abs_pos.2 h₀.ne')] at hi
  · refine ShearDivision.isBigO_of_nonneg_of_le (isBigO_refl _ _) (fun _ => ShearDivision.residue_prob_nonneg _) ?_
    filter_upwards [hat, R.tendsto_fst_mostPrimes.eventually (along (eventually_ge_atTop 1))] with p hp hJ
    rw [one_div]
    exact hp.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hJ) (by norm_num))
end Lift

end AbcFoundations.Heights.LiftSum
