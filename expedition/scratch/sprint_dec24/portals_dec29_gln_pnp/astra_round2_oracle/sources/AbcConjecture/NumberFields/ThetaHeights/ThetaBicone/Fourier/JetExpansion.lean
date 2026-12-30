module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ThetaJet
public import AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Summable

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private def charShift (c : Characteristic g M) (n : Fin g → ℤ) : Fin g → ℚ :=
  fun j => (n j : ℚ) + ((c.1 j : ℕ) : ℚ) / M

private def charPhase (c : Characteristic g M) (n : Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ j, charShift c n j * ((c.2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

private def jetTerm (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (x : ThetaJetVariable g M)
    (n : Fin g → ℤ) : ℂ :=
  ((Sum.elim (fun _ => (1 : ℚ))
      (fun p : Characteristic g M × Fin g => charShift (jetVariableCharacteristic x) n p.2) x : ℚ) :
      ℂ) *
    charPhase (jetVariableCharacteristic x) n *
    biconeExponential (Matrix.of fun j k =>
        charShift (jetVariableCharacteristic x) n j * charShift (jetVariableCharacteristic x) n k)
      (if jetVariableInZ x then charShift (jetVariableCharacteristic x) n else 0) τ z

private theorem prod_biconeExponential {ι : Type} (t : Finset ι)
    (A : ι → Matrix (Fin g) (Fin g) ℚ) (v : ι → Fin g → ℚ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) :
    ∏ s ∈ t, biconeExponential (A s) (v s) τ z =
      biconeExponential (∑ s ∈ t, A s) (∑ s ∈ t, v s) τ z := by
  simp only [biconeExponential, ← Complex.exp_sum]
  congr 1
  simp only [Matrix.sum_apply, Finset.sum_apply, Rat.cast_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

private theorem prod_jetTerm (m : ThetaJetVariable g M →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (n : JetSlot m → Fin g → ℤ) :
    ∏ s, jetTerm τ z s.1 (n s) =
      (jetSlotWeight n : ℂ) * jetSlotPhase n *
        biconeExponential (jetSlotTauFrequency n) (jetSlotZFrequency n) τ z := by
  simp only [jetTerm, Finset.prod_mul_distrib]
  rw [prod_biconeExponential]
  congr 2
  · rw [jetSlotWeight, Rat.cast_prod]
    rfl
  · simp only [jetSlotPhase, charPhase, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    push_cast
    rfl

private theorem eval_monomial_one (x : ThetaJetVariable g M → ℂ) (m : ThetaJetVariable g M →₀ ℕ) :
    eval x (monomial m 1) = ∏ s : JetSlot m, x s.1 := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sigma]
  simp [Finset.prod_const]

private theorem hasSum_prod_fin {X : Type} (k : ℕ) :
    ∀ (f : Fin k → X → ℂ) (a : Fin k → ℂ), (∀ i, Summable fun x => ‖f i x‖) →
      (∀ i, HasSum (f i) (a i)) →
      Summable (fun n : Fin k → X => ‖∏ i, f i (n i)‖) ∧
        HasSum (fun n : Fin k → X => ∏ i, f i (n i)) (∏ i, a i) := by
  induction k with
  | zero =>
    intro f a _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, norm_one]
    exact ⟨Summable.of_finite, by simp⟩
  | succ k ih =>
    intro f a hs ha
    obtain ⟨hs', ha'⟩ := ih (fun i => f i.succ) (fun i => a i.succ)
      (fun i => hs i.succ) (fun i => ha i.succ)
    set G : (Fin k → X) → ℂ := fun n => ∏ i, f i.succ (n i) with hG
    have he : ∀ p : X × (Fin k → X),
        ∏ i, f i (Fin.consEquiv (fun _ => X) p i) = f 0 p.1 * G p.2 := by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    have hsn : Summable fun p : X × (Fin k → X) => ‖f 0 p.1 * G p.2‖ := (hs 0).mul_norm hs'
    have hm : HasSum (fun p : X × (Fin k → X) => f 0 p.1 * G p.2)
        (a 0 * ∏ i : Fin k, a i.succ) := by
      rw [← (ha 0).tsum_eq, ← ha'.tsum_eq, tsum_mul_tsum_of_summable_norm (hs 0) hs']
      exact hsn.of_norm.hasSum
    refine ⟨?_, ?_⟩
    · rw [← (Fin.consEquiv fun _ => X).summable_iff]
      exact hsn.congr fun p => by simp only [Function.comp_apply, he]
    · rw [← (Fin.consEquiv fun _ => X).hasSum_iff, Fin.prod_univ_succ]
      exact hm.congr_fun fun p => by simp only [Function.comp_apply, he]

private theorem hasSum_prod_fintype {ι X : Type} [Fintype ι] (f : ι → X → ℂ) (a : ι → ℂ)
    (hs : ∀ i, Summable fun x => ‖f i x‖) (ha : ∀ i, HasSum (f i) (a i)) :
    Summable (fun n : ι → X => ‖∏ i, f i (n i)‖) ∧
      HasSum (fun n : ι → X => ∏ i, f i (n i)) (∏ i, a i) := by
  let e := Fintype.equivFin ι
  obtain ⟨hs', ha'⟩ := hasSum_prod_fin (Fintype.card ι) (fun j => f (e.symm j))
    (fun j => a (e.symm j)) (fun j => hs _) (fun j => ha _)
  let φ : (Fin (Fintype.card ι) → X) ≃ (ι → X) := (e.arrowCongr (Equiv.refl X)).symm
  have hφ : ∀ p, ∏ i, f i (φ p i) = ∏ j, f (e.symm j) (p j) := by
    intro p
    exact Fintype.prod_equiv e _ _ fun i => by simp [φ, Equiv.arrowCongr]
  refine ⟨?_, ?_⟩
  · rw [← φ.summable_iff]
    exact hs'.congr fun p => by simp only [Function.comp_apply, hφ]
  · rw [← φ.hasSum_iff, ← Fintype.prod_equiv e.symm (fun j => a (e.symm j)) a fun _ => rfl]
    exact ha'.congr_fun fun p => by simp only [Function.comp_apply, hφ]

private theorem hasSum_group {X Y : Type} (F c : X → ℂ) (E : Y → ℂ) (fr : X → Y)
    (hF : ∀ x, F x = c x * E (fr x)) (hs : Summable fun x => ‖F x‖) {a : ℂ} (ha : HasSum F a) :
    Summable (fun y => ‖(∑' x : {x // fr x = y}, c x) * E y‖) ∧
      HasSum (fun y => (∑' x : {x // fr x = y}, c x) * E y) a := by
  let e := Equiv.sigmaFiberEquiv fr
  have exists_place_above₆ : ∀ y, (∑' x : {x // fr x = y}, c x) * E y = ∑' x : {x // fr x = y}, F x := by
    intro y
    rw [← tsum_mul_right]
    exact tsum_congr fun x => by rw [hF, x.2]
  have hsF : Summable fun p => F (e p) := e.summable_iff.mpr hs.of_norm
  have hsN : Summable fun p => ‖F (e p)‖ := e.summable_iff.mpr hs
  refine ⟨?_, ?_⟩
  · have hN := (e.hasSum_iff.mpr hs.hasSum).sigma fun y => (hsN.sigma_factor y).hasSum
    refine hN.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
    rw [exists_place_above₆]
    exact norm_tsum_le_tsum_norm (hsN.sigma_factor y)
  · have hA := (e.hasSum_iff.mpr ha).sigma fun y => (hsF.sigma_factor y).hasSum
    refine hA.congr_fun fun y => ?_
    rw [exists_place_above₆]
    rfl

private def realShift (c : Characteristic g M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M

private def thetaSummand (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (c : Characteristic g M)
    (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
  Complex.exp (Real.pi * Complex.I * dotProduct u (Matrix.mulVec τ u) +
    2 * Real.pi * Complex.I * dotProduct u fun j => w j + ((c.2 j : ℕ) : ℂ) / M)

private theorem biconeExponential_eq_thetaTerm (q : Fin g → ℚ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) :
    biconeExponential (Matrix.of fun j k => q j * q k) q τ w =
      thetaTerm τ w (fun j => (q j : ℝ)) := by
  simp only [biconeExponential, thetaTerm, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Complex.ofReal_ratCast, Rat.cast_mul]
  congr 1
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

private theorem biconeExponential_zero (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    biconeExponential A 0 τ z = biconeExponential A v τ 0 := by
  simp [biconeExponential]

private theorem charPhase_mul (c : Characteristic g M) (n : Fin g → ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    charPhase c n * biconeExponential (Matrix.of fun j k => charShift c n j * charShift c n k)
      (charShift c n) τ w = thetaSummand τ w c n := by
  simp only [charPhase, biconeExponential, thetaSummand, ← Complex.exp_add, dotProduct,
    Matrix.mulVec, Matrix.of_apply]
  congr 1
  push_cast [charShift]
  have h1 : ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) *
      ∑ y, τ x y * ((n y : ℂ) + ((c.1 y : ℕ) : ℂ) / M) =
      ∑ x, ∑ y, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * ((n y : ℂ) + ((c.1 y : ℕ) : ℂ) / M) *
        τ x y :=
    Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * (w x + ((c.2 x : ℕ) : ℂ) / M) =
      ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * ((c.2 x : ℕ) : ℂ) / M +
        ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * w x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2]
  ring

private theorem norm_charPhase (c : Characteristic g M) (n : Fin g → ℤ) : ‖charPhase c n‖ = 1 := by
  rw [charPhase, Complex.norm_exp]
  simp

private theorem norm_thetaSummand (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ)
    (c : Characteristic g M) (n : Fin g → ℤ) :
    ‖thetaSummand τ w c n‖ = ‖thetaTerm τ w (realShift c n)‖ := by
  rw [← charPhase_mul, norm_mul, norm_charPhase, one_mul, biconeExponential_eq_thetaTerm]
  congr 3
  funext j
  simp [charShift, realShift]

private theorem summable_weighted_thetaSummand {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (s : Multiset (Fin g)) (w : Fin g → ℂ) (c : Characteristic g M) :
    Summable fun n => ‖monomialWeight s (realShift c n) * thetaSummand τ w c n‖ := by
  refine (summable_norm_thetaMoment s hτ (fun j => ((c.1 j : ℕ) : ℝ) / M) w).congr fun n => ?_
  rw [norm_mul, norm_mul, norm_thetaSummand]
  rfl

section

open Matrix Real

private def pairingForm (u : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, u j • ContinuousLinearMap.proj j

private lemma pairingForm_apply (u v : Fin g → ℂ) : pairingForm u v = u ⬝ᵥ v := by
  simp [pairingForm, dotProduct]

private lemma norm_pairingForm_le (u : Fin g → ℂ) : ‖pairingForm u‖ ≤ ∑ j, ‖u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  rw [pairingForm_apply, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)

private def thetaSeriesTerm (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  Complex.exp (π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j))

private lemma re_exponent (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ) (z : Fin g → ℂ) :
    (π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
      2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j)).re =
      -π * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * π * ∑ j, u j * (z j).im := by
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma norm_thetaSeriesTerm_le (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖thetaSeriesTerm τ u b z‖ ≤
      Real.exp (-(π * lam) * ∑ j, u j ^ 2 + 2 * π * R * ∑ j, |u j|) := by
  rw [thetaSeriesTerm, Complex.norm_exp, re_exponent]
  refine Real.exp_le_exp.mpr ?_
  have hterm : ∀ j, -(u j * (z j).im) ≤ R * |u j| := fun j => by
    calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
      _ = |u j| * |(z j).im| := abs_mul _ _
      _ ≤ |u j| * R := mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = R * |u j| := mul_comm _ _
  have h1 : -∑ j, u j * (z j).im ≤ R * ∑ j, |u j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hterm j
  have h3 := mul_le_mul_of_nonneg_left (hq u) pi_pos.le
  nlinarith [pi_pos]

private lemma hasFDerivAt_thetaSeriesTerm (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) :
    HasFDerivAt (thetaSeriesTerm τ u b)
      (thetaSeriesTerm τ u b z • ((2 * π * Complex.I) • pairingForm fun j => (u j : ℂ))) z := by
  have he : thetaSeriesTerm τ u b = fun x => Complex.exp ((π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (u j : ℂ)) + 2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ
        fun j => (b j : ℂ))) + ((2 * π * Complex.I) • pairingForm fun j => (u j : ℂ)) x) := by
    funext x
    simp only [thetaSeriesTerm, _root_.smul_apply, pairingForm_apply, smul_eq_mul,
      dotProduct, mul_add, Finset.sum_add_distrib]
    ring_nf
  rw [he]
  exact (((2 * π * Complex.I) • pairingForm fun j => (u j : ℂ)).hasFDerivAt.const_add _).cexp

private lemma abs_le_exp_sum_abs (u : Fin g → ℝ) (j : Fin g) : |u j| ≤ Real.exp (∑ k, |u k|) := by
  have := Finset.single_le_sum (f := fun k => |u k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  linarith [Real.add_one_le_exp (∑ k, |u k|)]

private lemma norm_deriv_thetaSeriesTerm_le (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖thetaSeriesTerm τ u b z • ((2 * π * Complex.I) • pairingForm fun j => (u j : ℂ))‖ ≤
      2 * π * Real.exp (-(π * lam) * ∑ j, u j ^ 2 + (2 * π * R + 1) * ∑ j, |u j|) := by
  have hT := norm_thetaSeriesTerm_le τ hq u b z hz
  have hL : ‖pairingForm fun j => (u j : ℂ)‖ ≤ Real.exp (∑ j, |u j|) := by
    refine (norm_pairingForm_le _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (∑ j, |u j|)]
  have h2π : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos pi_pos]
  rw [norm_smul, norm_smul, h2π]
  calc ‖thetaSeriesTerm τ u b z‖ * (2 * π * ‖pairingForm fun j => (u j : ℂ)‖)
      ≤ Real.exp (-(π * lam) * ∑ j, u j ^ 2 + 2 * π * R * ∑ j, |u j|) *
          (2 * π * Real.exp (∑ j, |u j|)) := by
        gcongr
    _ = 2 * π * Real.exp (-(π * lam) * ∑ j, u j ^ 2 + (2 * π * R + 1) * ∑ j, |u j|) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

private theorem hasSum_thetaFunctionDeriv {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (z : Fin g → ℂ)
    (c : Characteristic g M) (j : Fin g) :
    Summable (fun n : Fin g → ℤ => ‖((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) *
        Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => z j + ((c.2 j : ℕ) : ℂ) / M))‖) ∧
      HasSum (fun n : Fin g → ℤ => ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) *
        Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => z j + ((c.2 j : ℕ) : ℂ) / M)))
        (thetaFunctionDeriv M τ z c j) := by
  obtain ⟨lam, hlam, hq⟩ := Siegel.exists_mul_sum_sq_le hτ
  let shift : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
  let idx : (Fin g → ℤ) → Fin g → ℝ := fun n j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have hterm : ∀ n w, Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => w j + ((c.2 j : ℕ) : ℂ) / M)) = thetaSeriesTerm τ (idx n) shift w := by
    intro n w
    simp only [thetaSeriesTerm, idx, shift]
    push_cast
    rfl
  have hweight : ∀ n : Fin g → ℤ, ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = (idx n j : ℂ) := by
    intro n
    simp only [idx]
    push_cast
    rfl
  simp only [hterm, hweight]
  have hθ : (fun w => thetaFunction M τ w c) =
      fun w => ∑' n, thetaSeriesTerm τ (idx n) shift w := by
    funext w
    rw [thetaFunction]
    exact tsum_congr fun n => hterm n w
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ‖z‖ + 1 := ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [hRdef]; positivity
  have hprod : Summable fun n : Fin g → ℤ =>
      Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
    refine (summable_prod_abs_mul_exp 0 (mul_pos pi_pos hlam) one_ne_zero (2 * π * R + 1)
      fun j => ((c.1 j : ℕ) : ℝ) / M).congr fun n => ?_
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, idx]
    congr 3 <;> exact Finset.sum_congr rfl fun j _ => by ring_nf
  have hball : ∀ x ∈ Metric.ball z 1, ∀ j, |(x j).im| ≤ R := by
    intro x hx j
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc |(x j).im| ≤ ‖x j‖ := Complex.abs_im_le_norm _
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ ≤ ‖z‖ + ‖x - z‖ := norm_le_norm_add_norm_sub' x z
      _ ≤ R := by rw [hRdef]; linarith
  have hz : z ∈ Metric.ball z 1 := Metric.mem_ball_self one_pos
  have hnorm : ∀ n, ‖thetaSeriesTerm τ (idx n) shift z‖ ≤
      Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
    intro n
    refine (norm_thetaSeriesTerm_le τ hq (idx n) shift z (hball z hz)).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ ∑ j, |idx n j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    nlinarith
  have hf0 : Summable fun n => thetaSeriesTerm τ (idx n) shift z :=
    (hprod.of_nonneg_of_le (fun n => norm_nonneg _) hnorm).of_norm
  have hD := hasFDerivAt_tsum_of_isPreconnected (hprod.mul_left (2 * π)) Metric.isOpen_ball
    (convex_ball z 1).isPreconnected
    (fun n x _ => hasFDerivAt_thetaSeriesTerm τ (idx n) shift x)
    (fun n x hx => norm_deriv_thetaSeriesTerm_le τ hq _ _ x (hball x hx)) hz hf0 hz
  have hsD : Summable fun n =>
      thetaSeriesTerm τ (idx n) shift z •
        ((2 * π * Complex.I) • pairingForm fun j => (idx n j : ℂ)) :=
    Summable.of_norm_bounded (hprod.mul_left (2 * π))
      fun n => norm_deriv_thetaSeriesTerm_le τ hq _ _ z (hball z hz)
  have hA := (hsD.hasSum.mapL (ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1))).div_const
    (2 * π * Complex.I)
  have h2πI : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [pi_ne_zero]
  refine ⟨?_, ?_⟩
  · refine (hprod.mul_left 1).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    calc |idx n j| * ‖thetaSeriesTerm τ (idx n) shift z‖
        ≤ Real.exp (∑ k, |idx n k|) *
          Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + 2 * π * R * ∑ j, |idx n j|) :=
          mul_le_mul (abs_le_exp_sum_abs _ j) (norm_thetaSeriesTerm_le τ hq _ _ z (hball z hz))
            (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
          rw [← Real.exp_add]
          ring_nf
  · rw [thetaFunctionDeriv, hθ, hD.fderiv]
    refine hA.congr_fun fun n => ?_
    simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_eq_mul,
      pairingForm_apply, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp

end

private theorem jetTerm_hasSum {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (z : Fin g → ℂ)
    (x : ThetaJetVariable g M) :
    Summable (fun n => ‖jetTerm τ z x n‖) ∧ HasSum (jetTerm τ z x) (thetaJetValue M τ z x) := by
  rcases x with (c | c) | ⟨c, j⟩
  · have ht : ∀ n, jetTerm τ z (Sum.inl (Sum.inl c)) n = thetaSummand τ 0 c n := by
      intro n
      simp only [jetTerm, jetVariableInZ, jetVariableCharacteristic, Sum.elim_inl, id_eq,
        Rat.cast_one, one_mul, Bool.false_eq_true, ite_false]
      rw [biconeExponential_zero _ (charShift c n), charPhase_mul]
    have hs : Summable fun n => ‖thetaSummand τ 0 c n‖ := by
      simpa [monomialWeight] using summable_weighted_thetaSummand hτ 0 0 c
    have hv : thetaJetValue M τ z (Sum.inl (Sum.inl c)) = ∑' n, thetaSummand τ 0 c n := rfl
    rw [hv, show jetTerm τ z (Sum.inl (Sum.inl c)) = thetaSummand τ 0 c from funext ht]
    exact ⟨hs, hs.of_norm.hasSum⟩
  · have ht : ∀ n, jetTerm τ z (Sum.inl (Sum.inr c)) n = thetaSummand τ z c n := by
      intro n
      simp only [jetTerm, jetVariableInZ, jetVariableCharacteristic, Sum.elim_inl, Sum.elim_inr,
        id_eq, Rat.cast_one, one_mul, ite_true]
      rw [charPhase_mul]
    have hs : Summable fun n => ‖thetaSummand τ z c n‖ := by
      simpa [monomialWeight] using summable_weighted_thetaSummand hτ 0 z c
    have hv : thetaJetValue M τ z (Sum.inl (Sum.inr c)) = ∑' n, thetaSummand τ z c n := rfl
    rw [hv, show jetTerm τ z (Sum.inl (Sum.inr c)) = thetaSummand τ z c from funext ht]
    exact ⟨hs, hs.of_norm.hasSum⟩
  · have ht : ∀ n, jetTerm τ z (Sum.inr (c, j)) n =
        ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) * thetaSummand τ z c n := by
      intro n
      simp only [jetTerm, jetVariableInZ, jetVariableCharacteristic, Sum.elim_inr, ite_true]
      rw [mul_assoc, charPhase_mul]
      congr 1
      push_cast [charShift]
      rfl
    obtain ⟨h1, h2⟩ := hasSum_thetaFunctionDeriv hτ z c j
    show _ ∧ HasSum _ (thetaFunctionDeriv M τ z c j)
    refine ⟨h1.congr fun n => ?_, h2.congr_fun fun n => ?_⟩
    · rw [ht]
      rfl
    · rw [ht]
      rfl

private theorem monomial_hasSum {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (z : Fin g → ℂ)
    (m : ThetaJetVariable g M →₀ ℕ) :
    Summable (fun n : JetSlot m → Fin g → ℤ =>
        ‖(jetSlotWeight n : ℂ) * jetSlotPhase n *
          biconeExponential (jetSlotTauFrequency n) (jetSlotZFrequency n) τ z‖) ∧
      HasSum (fun n : JetSlot m → Fin g → ℤ =>
          (jetSlotWeight n : ℂ) * jetSlotPhase n *
            biconeExponential (jetSlotTauFrequency n) (jetSlotZFrequency n) τ z)
        (eval (thetaJetValue M τ z) (monomial m 1)) := by
  obtain ⟨hs, ha⟩ := hasSum_prod_fintype (fun s : JetSlot m => jetTerm τ z s.1)
    (fun s => thetaJetValue M τ z s.1) (fun s => (jetTerm_hasSum hτ z s.1).1)
    (fun s => (jetTerm_hasSum hτ z s.1).2)
  rw [eval_monomial_one]
  simp only [prod_jetTerm] at hs ha
  exact ⟨hs, ha⟩

private theorem monomial_fourier {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (z : Fin g → ℂ)
    (m : ThetaJetVariable g M →₀ ℕ) :
    Summable (fun Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖jetMonomialFourierCoeff m Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z‖) ∧
      HasSum (fun Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          jetMonomialFourierCoeff m Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z)
        (eval (thetaJetValue M τ z) (monomial m 1)) := by
  obtain ⟨hs, ha⟩ := monomial_hasSum hτ z m
  have hc : ∀ Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ), jetMonomialFourierCoeff m Av.1 Av.2 =
      ∑' n : {n : JetSlot m → Fin g → ℤ // (jetSlotTauFrequency n, jetSlotZFrequency n) = Av},
        (jetSlotWeight n.1 : ℂ) * jetSlotPhase n.1 := by
    intro Av
    rw [jetMonomialFourierCoeff]
    exact (Equiv.tsum_eq (Equiv.subtypeEquivRight fun n => by
      rw [Prod.ext_iff]) (fun n => (jetSlotWeight n.1 : ℂ) * jetSlotPhase n.1)).symm
  have key := hasSum_group
    (fun n : JetSlot m → Fin g → ℤ => (jetSlotWeight n : ℂ) * jetSlotPhase n *
      biconeExponential (jetSlotTauFrequency n) (jetSlotZFrequency n) τ z)
    (fun n => (jetSlotWeight n : ℂ) * jetSlotPhase n)
    (fun Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) => biconeExponential Av.1 Av.2 τ z)
    (fun n => (jetSlotTauFrequency n, jetSlotZFrequency n)) (fun _ => rfl) hs ha
  simp only [hc]
  exact key

theorem jetFourierExpansion_holds : JetFourierExpansion g M := by
  intro _ Q τ z hτ
  have hQ : ∀ Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      jetFourierCoeff Q Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z =
        ∑ m ∈ Q.support, Q.coeff m *
          (jetMonomialFourierCoeff m Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z) := by
    intro Av
    simp only [jetFourierCoeff, Finset.sum_mul, mul_assoc]
  have hv : eval (thetaJetValue M τ z) Q =
      ∑ m ∈ Q.support, Q.coeff m * eval (thetaJetValue M τ z) (monomial m 1) := by
    conv_lhs => rw [Q.as_sum]
    simp only [map_sum, eval_monomial, one_mul]
  simp only [hQ, hv]
  refine ⟨?_, hasSum_sum fun m _ => (monomial_fourier hτ z m).2.mul_left _⟩
  refine (summable_sum (s := Q.support)
    fun m _ => ((monomial_fourier hτ z m).1.mul_left ‖Q.coeff m‖)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun Av => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]

end AbcNumberFields.ThetaHeights
