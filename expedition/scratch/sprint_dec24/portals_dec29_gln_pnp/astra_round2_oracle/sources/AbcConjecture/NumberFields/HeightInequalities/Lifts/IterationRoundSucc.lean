import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementRational
import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.Approximation
import AbcConjecture.Foundations.JetTheory.Lifts.Induction.Sizes

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory HCone
open AbcNumberFields.LiftsT (LiftLevelAtScale tt eta er slope)

section Order
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem approxLe_smul {δ : ℝ} {x y : (NameSampleSpace → Γ) → W.M.F} (h : LeUpToDist δ x y) (c : ℝ≥0) :
    LeUpToDist (c * δ) (fun E => c • x E) fun E => c • y E := fun E E' hE => by
  rw [← smul_box, ← smul_box, HCone.dist_smul]
  exact mul_le_mul_of_nonneg_left (h E E' hE) c.2

private theorem approxLe_mono {δ δ' : ℝ} {x y : (NameSampleSpace → Γ) → W.M.F} (h : LeUpToDist δ x y) (hδ : δ ≤ δ') : LeUpToDist δ' x y :=
  fun E E' hE => (h E E' hE).trans hδ

omit [AddCommGroup Γ] in
private theorem isNormalPoint_smul_reading {x : (NameSampleSpace → Γ) → W.M.F} (hx : IsNormalPoint x) (c : ℝ≥0) : IsNormalPoint fun E => c • x E :=
  ⟨LocalCut.eqv_smul hx.eqv c, fun E hE => (hx.inN E hE).smul c⟩

variable [NeZero p] [W.IsDense]

private theorem approxLe_of_le_of_approxLe (hT : LeShiftTrans) {b : ℝ} {x y z : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsNormalPoint y)
    (hz : Eqv z) (h : ShiftLe x y) (h' : LeUpToDist b y z) : LeUpToDist (2 * b) x z :=
  leUpToDist_iff_leShift.2 fun E' hE' => by
    simpa using hT hx hy (hz.fix hE') (le_iff.1 h) (leUpToDist_iff_leShift.1 h' E' hE')

private theorem approxLe_of_approxLe_of_le (hT : LeShiftTrans) {b : ℝ} {x y z : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsNormalPoint y)
    (hz : Eqv z) (h : LeUpToDist b x y) (h' : ShiftLe y z) : LeUpToDist (2 * b) x z :=
  leUpToDist_iff_leShift.2 fun E' hE' => by
    simpa using hT hx hy (hz.fix hE') h (leUpToDist_iff_leShift.1 (le_iff.1 h') E' hE')

omit [NeZero p] in
private theorem nrm_le_of_le_smul {x : (NameSampleSpace → Γ) → W.M.F} {R : ℝ≥0} (hR : 0 < R) (hx : IsNormalPoint x)
    (h : ShiftLe x fun E => R • FZ W E) {E : NameSampleSpace → Γ} (hE : Unif E) :
    nrm (x E) ≤ R * √(Real.log (Fintype.card Γ)) := by
  have h' : ShiftLe (fun E => R⁻¹ • x E) (FZ W) := by
    simpa [smul_smul, inv_mul_cancel₀ hR.ne'] using h.smul R⁻¹
  have key := LocalCut.nrm_le_of_le (isNormalPoint_smul_reading hx R⁻¹) h' hE
  rw [nrm_smul] at key
  have hR' : (0 : ℝ) < R := hR
  calc nrm (x E) = R * (((R⁻¹ : ℝ≥0) : ℝ) * nrm (x E)) := by push_cast; field_simp
    _ ≤ _ := by gcongr
end Order

section Scale
variable [LiftLevelAtScale] {n a : ℕ} {s : Sc}

private theorem scale_facts (h : Admissible n a s) :
    (10 : ℝ) ^ 6 ≤ tt s ∧ (2 : ℝ) ^ n ≤ s.J ∧ tt s ^ 2 ≤ s.lam ∧ 1 ≤ s.lam ∧ s.lam ^ 530 ≤ s.J ∧
      tt s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam := by
  obtain ⟨hT, hal, hbe, -⟩ := h.ok
  have ht : (10 : ℝ) ^ 6 ≤ tt s := (AbcNumberFields.LiftsT.T_num le_rfl).trans hT
  have ht1 : 1 ≤ tt s := le_trans (by norm_num) ht
  have hE : tt s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
    (pow_le_pow_right₀ ht1 h.exponent).trans hal
  have hl1 : 1 ≤ s.lam := (one_le_pow₀ ht1).trans hE
  have hlJ : s.lam ^ 530 ≤ s.J := (pow_le_pow_right₀ hl1 LiftLevelAtScale.beta_lower_bound).trans hbe
  have hl : s.lam ≤ s.lam ^ 530 := le_self_pow₀ hl1 (by norm_num)
  refine ⟨ht, ?_, (pow_le_pow_right₀ ht1 (by nlinarith)).trans hE, hl1, hlJ, hE⟩
  calc (2 : ℝ) ^ n ≤ tt s ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    _ ≤ tt s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ ht1 (by nlinarith)
    _ ≤ s.J := hE.trans (hl.trans hlJ)

private theorem fit_of_unif_residue (h : Admissible n a s) {q : ℕ} [NeZero q] {X : NameSampleSpace → ZMod q} (hX : Unif X)
    (hq : s.sz n 10 1 ≤ q) : Fit s n 10 (iv X) := by
  obtain ⟨-, h2J, -, hl1, hlJ, -⟩ := scale_facts h
  have hJ : 1 ≤ s.J := hl1.trans ((le_self_pow₀ hl1 (by norm_num)).trans hlJ)
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  have : NeZero ((p.1 : ℕ) ^ n) := ⟨(pow_pos p.1.2.pos n).ne'⟩
  have hbase : s.J ^ (10 * n + 60) ≤ (q : ℝ) := by
    have h1 : (s.sz n 10 1 : ℝ) ≤ q := by exact_mod_cast hq
    refine le_trans ?_ h1
    simp only [Sc.sz, Sc.base, pow_one]
    push_cast
    have := Nat.le_ceil (s.J ^ ((n + 4) * 10 + 20))
    rw [show (n + 4) * 10 + 20 = 10 * n + 60 by ring] at this ⊢
    linarith
  have hp : ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2.2
  have hpn : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 5 ≤ q := by
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n * s.J ^ 5 ≤ (2 * s.J ^ 10) ^ n * s.J ^ 5 := by gcongr
      _ = 2 ^ n * s.J ^ (10 * n + 5) := by ring
      _ ≤ s.J * s.J ^ (10 * n + 5) := by gcongr
      _ = s.J ^ (10 * n + 6) := by ring
      _ ≤ s.J ^ (10 * n + 60) := pow_le_pow_right₀ hJ (by omega)
      _ ≤ q := hbase
  have hm : (p.1 : ℕ) ^ n ≤ q := by
    have : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hJ)).trans hpn
    exact_mod_cast this
  obtain ⟨E, hE, -, hτ⟩ := Vars.exists_res hm hX (Vars.indep_const hX.1)
  refine ⟨E, hE, ?_⟩
  have hrs : rs ((p.1 : ℕ) ^ n) (iv X) = fun ω => ((X ω).val : ZMod ((p.1 : ℕ) ^ n)) :=
    funext fun ω => by simp [rs, iv]
  rw [hrs]
  refine hτ.trans ?_
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hJ5 : (0 : ℝ) < s.J ^ 5 := by positivity
  rw [div_le_iff₀ hq0, inv_pow]
  have key : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q / s.J ^ 5 := by rw [le_div_iff₀ hJ5]; exact hpn
  have : q / s.J ^ 5 ≤ 2 * (s.J ^ 5)⁻¹ * q := by
    rw [div_eq_inv_mul]
    nlinarith [inv_pos.2 hJ5]
  linarith
end Scale

section Numbers

private theorem sqrt_le_of_le_sq {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) : √x ≤ c :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hc).le

private theorem round_numbers {P Θ ε ρ t l J σ e d : ℝ} (ht : 10 ^ 6 ≤ t) (hρ : 1 ≤ ρ) (hΘ : 202 * ρ ≤ Θ)
    (hε : 0 < ε) (h6 : t ^ 6 ≤ ε ^ 3 * l) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hσsq : σ ^ 2 = t * ε) (hP : 1 ≤ P)
    (hl : 40 * ρ * P * t ^ 2 ≤ l) (hJ : l ^ 530 ≤ J) (he : e = P * ε * l) (hd : d = P * σ * l) :
    30 ≤ e ∧ 3 * (6 * P * l * t ^ 2) ≤ l ^ 2 ∧ 3 * (3 * P * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) ≤ l ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * (P * Θ) * l * t ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) + l ^ 138 ≤ 3 * (P * Θ) * l ^ 255 ∧
    9 * P * ε + 9 * P * ε + (2 * (9 * P * ε) + l⁻¹ ^ 1) + (2 * (9 * P * ε) + l⁻¹ ^ 1 + 3 * l⁻¹ ^ 1) ≤
      9 * (P * Θ) * ε ∧
    2 * (9 * P * ε) + l⁻¹ ^ 1 + 2 * l⁻¹ ^ 1 ≤ 9 * (P * Θ) * ε ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)))) + 2 * ρ * (12 * e) + 1 + 1 ≤ P * Θ * σ * l ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)) + 2 * (12 * e)) + 1 +
      2 * √(6 * ρ * l * t * (ρ * (7 * e) + 2 * ρ * (12 * e) + 5))) ≤ P * Θ * σ * l ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 5 ≤ 2 * (P * Θ * ε * l) ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 4 ≤ P * Θ * ε * l := by
  have ht1 : 1 ≤ t := le_trans (by norm_num) ht
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
  have hP0 : 0 ≤ P := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hΘ0 : 0 ≤ Θ := by linarith
  have htε : t * ε ≤ 1 := by rw [← hσsq]; nlinarith
  have hε1 : ε ≤ 1 := by nlinarith
  have hεσ : ε ≤ σ := (pow_le_pow_iff_left₀ hε.le hσ0 two_ne_zero).1 (by rw [hσsq]; nlinarith)
  have hPt : P * t ^ 2 ≤ ρ * P * t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ P * t ^ 2)]
  have hρP : ρ * P ≤ ρ * P * t ^ 2 := le_mul_of_one_le_right (by positivity) ht2
  have hA : 1 ≤ ρ * P := one_le_mul_of_one_le_of_one_le hρ hP
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hε3 : ε ^ 3 ≤ ε := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hεl : t ^ 6 ≤ ε * l := h6.trans (mul_le_mul_of_nonneg_right hε3 hl0)
  have ht6 : 10 ^ 6 ≤ t ^ 6 := le_trans ht (le_self_pow₀ ht1 (by norm_num))
  have hPεl : ε * l ≤ P * (ε * l) := le_mul_of_one_le_left (by linarith) hP
  subst he hd
  have he30 : 30 ≤ P * ε * l := by linarith
  have hed : P * ε * l ≤ P * σ * l := by gcongr
  have hd30 : 30 ≤ P * σ * l := he30.trans hed
  have hlte : l * t * (P * ε * l) ≤ (P * σ * l) ^ 2 := by
    have hPP : P ≤ P ^ 2 := by nlinarith
    have : l * t * (P * ε * l) = P * (σ ^ 2 * l ^ 2) := by rw [hσsq]; ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_right hPP (by positivity : 0 ≤ σ ^ 2 * l ^ 2)]
  have hlt : 30 * (l * t) ≤ (P * σ * l) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left he30 (by positivity : 0 ≤ l * t)]
  have hs1 : √(20 * l * t * (19 * (P * ε * l))) ≤ 20 * (P * σ * l) :=
    sqrt_le_of_le_sq (by positivity) (by linarith [sq_nonneg (P * σ * l)])
  have hs2 : √(6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5)) ≤
      14 * (ρ * (P * σ * l)) := by
    refine sqrt_le_of_le_sq (by positivity) ?_
    have e1 : 6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5) =
        186 * (ρ ^ 2 * (l * t * (P * ε * l))) + ρ * (30 * (l * t)) := by ring
    rw [e1]
    have f1 := mul_le_mul_of_nonneg_left hlte (sq_nonneg ρ)
    have f2 := mul_le_mul_of_nonneg_left hlt hρ0
    have f3 : ρ * (P * σ * l) ^ 2 ≤ ρ ^ 2 * (P * σ * l) ^ 2 := by
      have : ρ ≤ ρ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg (P * σ * l))]
  have hρd : P * σ * l ≤ ρ * (P * σ * l) := le_mul_of_one_le_left (by positivity) hρ
  have hρe : ρ * (P * ε * l) ≤ ρ * (P * σ * l) := mul_le_mul_of_nonneg_left hed hρ0
  have hρe30 : 30 ≤ ρ * (P * ε * l) := he30.trans (le_mul_of_one_le_left (by positivity) hρ)
  have hΘd := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * σ * l)
  have hΘe := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * ε * l)
  have hs1ρ := mul_le_mul_of_nonneg_left hs1 hρ0
  have hinv : l⁻¹ ^ 1 ≤ P * ε := by
    rw [pow_one, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hPε : 0 ≤ P * ε := by positivity
  have hρPε : P * ε ≤ ρ * (P * ε) := le_mul_of_one_le_left hPε hρ
  have hX := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * (l * t ^ 2))
  have hY := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * l ^ 255)
  have hlt2 : 1 ≤ l * t ^ 2 := one_le_mul_of_one_le_of_one_le hl1 ht2
  have hl255 : 1 ≤ l ^ 255 := one_le_pow₀ hl1
  have hl138 : l ^ 138 ≤ l ^ 255 := pow_le_pow_right₀ hl1 (by norm_num)
  have hl256 : l * l ^ 255 ≤ J := by
    calc l * l ^ 255 = l ^ 256 := by ring
      _ ≤ l ^ 530 := pow_le_pow_right₀ hl1 (by norm_num)
      _ ≤ J := hJ
  have hρPt0 : 0 ≤ ρ * P * t ^ 2 := by positivity
  have hPt2 : P ≤ P * t ^ 2 := le_mul_of_one_le_right hP0 ht2
  have h18 : 18 * P * t ^ 2 ≤ l := by linarith
  have h20 : 20 * (ρ * P) ≤ l := by linarith
  have h9 : 9 * P ≤ l := by linarith
  have h18l := mul_le_mul_of_nonneg_right h18 hl0
  have h40 := mul_le_mul_of_nonneg_right hl hl0
  have h20l := mul_le_mul_of_nonneg_right h20 (by positivity : 0 ≤ l ^ 255)
  have h9l := mul_le_mul_of_nonneg_right h9 (by positivity : 0 ≤ l ^ 255)
  have hAX := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l * t ^ 2)
  have hAY := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l ^ 255)
  have hΘX := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * (l * t ^ 2))
  have hΘY := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * l ^ 255)
  have hΘε := mul_le_mul_of_nonneg_right hΘ hPε
  refine ⟨he30, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩
end Numbers

private theorem abs_intValue_le_modulus {q : ℕ} [NeZero q] (X : NameSampleSpace → ZMod q) (ω : NameSampleSpace) : |(iv X ω : ℝ)| ≤ q := by
  simp only [iv]
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (ZMod.val_lt _).le

theorem roundSucc_of (hPrimeNumbers : PrimeNumbers) (hScaleNumbers : ScaleNumbers) (hLiftCut : LiftCut)
    (hLiftMeet : LiftMeet) (hExistsCutRead : ExistsCutRead) (hCutOrder : CutOrder) (hCutDatumLower : CutDatumLower)
    (hExistsUpper : ExistsUpper) (hLeShiftTrans : LeShiftTrans) (hSourceOfRead : SourceOfRead)
    (hExistsMeetRead : ExistsMeetRead) (hLeMeet : LeMeet) (hMeetLeMeet : MeetLeMeet) : RoundSucc := by
  intro _ A d C n a s _ _ _ 𝒮 T hA hadm k j hkj hjn h1 h0
  obtain ⟨y, hyE, hyM, hyL⟩ := h1
  obtain ⟨y', hy'E, hy'M, hy'L⟩ := h0
  have PN := hPrimeNumbers hadm
  obtain ⟨hρ1, hΘρ, h6, hsq, -, -, hszJ, hlog⟩ := hScaleNumbers hadm
  obtain ⟨ht, -, ht2l, hl1, hlJ, hexp⟩ := scale_facts hadm
  have ht1 : 1 ≤ tt s := le_trans (by norm_num) ht
  have ht0 : 0 ≤ tt s := by linarith
  have hρ1' : (1 : ℝ) ≤ amp n a s := by exact_mod_cast hρ1
  have hε : 0 < eps n a s := pow_pos (inv_pos.2 (by linarith)) _
  have hΘ1 : 1 ≤ gain a s := by linarith
  have hσ0 := Real.sqrt_nonneg (tt s * eps n a s)
  have hσ1 : √(tt s * eps n a s) ≤ 1 := by nlinarith [one_le_pow₀ (n := n + 1) hΘ1]
  have hσsq : √(tt s * eps n a s) ^ 2 = tt s * eps n a s := Real.sq_sqrt (by positivity)
  have hlN : (s.lN : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hn : (n : ℝ) ≤ tt s := (AbcNumberFields.LiftsT.T_self (n : ℝ)).trans hadm.ok.1
  have norms_le_uniformBound : 40 * (amp n a s : ℝ) * gain a s ^ k * tt s ^ 2 ≤ s.lam := by
    have hρv : (amp n a s : ℝ) = 8 * n * tt s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
    have hk : gain a s ^ k ≤ tt s ^ ((2 * a + 2) * n) := by
      rw [gain, ← pow_mul]
      exact pow_le_pow_right₀ ht1 (Nat.mul_le_mul_left _ (by omega))
    have h320 : (320 : ℝ) ≤ tt s ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 3)
    rw [hρv]
    calc 40 * (8 * n * tt s ^ (2 * a)) * gain a s ^ k * tt s ^ 2
        ≤ 40 * (8 * tt s * tt s ^ (2 * a)) * tt s ^ ((2 * a + 2) * n) * tt s ^ 2 := by gcongr
      _ = 320 * tt s ^ (2 * a + (2 * a + 2) * n + 3) := by ring
      _ ≤ tt s ^ 3 * tt s ^ (2 * a + (2 * a + 2) * n + 3) := by gcongr
      _ = tt s ^ (2 * a + (2 * a + 2) * n + 6) := by ring
      _ ≤ tt s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ ht1 (by nlinarith)
      _ ≤ s.lam := hexp
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ :=
    round_numbers (e := gain a s ^ k * eps n a s * s.lam) (d := gain a s ^ k * √(tt s * eps n a s) * s.lam) ht hρ1'
      hΘρ hε h6 hσ0 hσ1 hσsq (one_le_pow₀ hΘ1) norms_le_uniformBound hlJ rfl rfl
  rw [← show s.ti 1 = s.lam⁻¹ ^ 1 from rfl] at n8 n9
  set θ := thetaNNReal (etaUp n a s) s.lN with hθdef
  have h7 : ∀ p : PrimeWindow₂ 10 s.J, 7 ≤ (p.1 : ℕ) := fun p => (PN p).1.seven
  choose y₄ hy₄ using fun p => hExistsCutRead (W := (𝒮 p).W) θ (h7 p) (hyE p) (hy'E p)
  have hθ : (θ : ℝ) ≤ 2 * s.lam := by
    have hη : 0 ≤ etaUp n a s := add_nonneg (by unfold eta; positivity) (by positivity)
    rw [hθdef, thetaNNReal, Real.coe_toNNReal', hlN]
    exact max_le (by nlinarith) (by linarith)
  have szmono : ∀ {i i' : ℕ}, i ≤ i' → s.sz n 10 i ≤ s.sz n 10 i' := fun h => by
    have hb : 1 ≤ s.base n 10 := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by
      have : (1 : ℝ) ≤ s.J := hl1.trans ((le_self_pow₀ hl1 (by norm_num)).trans hlJ)
      positivity)).ne'
    exact Nat.add_le_add_right (Nat.pow_le_pow_right hb h) 2
  have two1 := s.two_le_sz n 10 1
  have twoK := s.two_le_sz n 10 (2 * n + 50 - k)
  have : NeZero (s.sz n 10 1) := ⟨by omega⟩
  have : NeZero (s.sz n 10 (2 * n + 50 - k)) := ⟨by omega⟩
  obtain ⟨B, -, -⟩ := exists_box twoK two1 (lX := 0) (lY := 1) fun h => Nat.zero_ne_one (congrArg Prod.snd h)
  have hX : Unif B.X := Chain.unif_name twoK B.lX
  have hY : Unif B.Y := Chain.unif_name two1 B.lY
  have hX6 : Unif B.X6 := hX.variableMap₃ _
  have h1K : s.sz n 10 1 ≤ s.sz n 10 (2 * n + 50 - k) := szmono (by omega)
  obtain ⟨u1, hu1R, hu1L⟩ := hyL (iv B.X) (fit_of_unif_residue hadm hX h1K) (abs_intValue_le_modulus B.X)
  obtain ⟨u0, hu0R, hu0L⟩ := hy'L (iv B.Y) (fit_of_unif_residue hadm hY le_rfl)
    fun ω => (abs_intValue_le_modulus B.Y ω).trans (by exact_mod_cast szmono (by omega))
  obtain ⟨u, b, hu, hbfix, hbM⟩ := hLiftCut (𝒮 := 𝒮) (k := 2 * n + 50 - k) (j := j) B (θ := θ) (y := y) (y₄ := y₄)
    (y' := y') hA hadm (by omega) (by omega) hjn hθ hu1R hu0R n2 n3 n1 (fun p => ⟨hyE p, hy'E p⟩) hy₄ hu1L hu0L
  have hJ1 : (1 : ℝ) ≤ s.J := hl1.trans ((le_self_pow₀ hl1 (by norm_num)).trans hlJ)
  have hj1 : j + 1 ≤ n := hjn
  have hK' : 2 * n + 49 - k + 1 = 2 * n + 50 - k := by omega
  have hpn : ∀ p : PrimeWindow₂ 10 s.J, ((p.1 : ℕ) : ℝ) ^ n ≤ 2 * (s.sz n 10 (2 * n + 49 - k) : ℝ) := fun p =>
    (PN p).2.2.2.trans (by
      have : (s.sz n 10 1 : ℝ) ≤ s.sz n 10 (2 * n + 49 - k) := by exact_mod_cast szmono (by omega)
      linarith only [this, (by positivity : (0 : ℝ) ≤ s.sz n 10 1)])
  have hsize : ∀ p : PrimeWindow₂ 10 s.J, 2 * ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ 2 * (s.sz n 10 (2 * n + 49 - k) : ℝ) ∧
      2 * (s.sz n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ (s.sz n 10 (2 * n + 50 - k) : ℕ) ∧
      Real.log (s.sz n 10 (2 * n + 50 - k) : ℕ) ≤ s.J := fun p => by
    have hp1 : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast (p.1.2.one_lt).le
    refine ⟨?_, ?_, ?_⟩
    · have := (PN p).2.2.2
      have h2 : ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ ((p.1 : ℕ) : ℝ) ^ n := pow_le_pow_right₀ hp1 hj1
      have h3 : (s.sz n 10 1 : ℝ) ≤ s.sz n 10 (2 * n + 49 - k) := by exact_mod_cast szmono (by omega)
      linarith only [this, h2, h3]
    · have := hszJ (2 * n + 49 - k)
      rw [hK'] at this
      calc 2 * (s.sz n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ 2 * (s.sz n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 45 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ1 (by norm_num)) (by positivity)
        _ ≤ _ := this
    · have hle : (s.sz n 10 (2 * n + 50 - k) : ℝ) ≤ (size n s 0 : ℕ) := by exact_mod_cast szmono (by omega)
      have hpos : (0 : ℝ) < s.sz n 10 (2 * n + 50 - k) := by exact_mod_cast (by omega : 0 < s.sz n 10 (2 * n + 50 - k))
      have hl0 : 0 ≤ Real.log (size n s 0 : ℕ) := Real.log_nonneg (by
        exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (s.two_le_sz n 10 (3 * n + 51 - 0)))
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      have hlJ' : s.lam ≤ s.J := (le_self_pow₀ hl1 (by norm_num)).trans hlJ
      calc Real.log (s.sz n 10 (2 * n + 50 - k) : ℕ) ≤ Real.log (size n s 0 : ℕ) := Real.log_le_log hpos hle
        _ ≤ 400 * n * Real.log (size n s 0 : ℕ) := le_mul_of_one_le_left hl0 (by linarith only [hn1])
        _ ≤ s.J := by linarith only [hlog, ht2l, hlJ']
  have srcB : ∀ p, Source B.X6 id (b p) (j + 1) (2 * (s.sz n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨hX6.1, hX6, hbfix p, hsize p⟩
  have srcρ : ∀ p, Source B.X6 id (amp n a s • b p) (j + 1) (2 * (s.sz n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨hX6.1, hX6, LocalCut.fix_smul (hbfix p) _, hsize p⟩
  have SOR := fun p (hp : ∀ E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n), Unif E →
      pr (fun ω => E ω ≠ rs _ (iv B.X6) ω) ≤ s.J⁻¹ ^ 4 / 2 →
      dist (b p) ((y₄ p).up n E) ≤ 12 * (gain a s ^ k * eps n a s * s.lam)) =>
    hSourceOfRead (amp n a s) (PN p).1 hj1 (srcB p) (hy₄ p).1 (hpn p) hp
  choose Y hYm using fun p => hExistsMeetRead (W := (𝒮 p).W) s.lN (srcρ p)
  have hmost : Most (2 * (9 * gain a s ^ k * eps n a s) + s.ti 1) fun p =>
      dist (A.reduceFiltration p.1 (amp n a s • u)) ((𝒮 p).inc (amp n a s • b p)) ≤
        amp n a s * (7 * (gain a s ^ k * eps n a s * s.lam)) ∧
      Per B.X6 id (amp n a s • b p) (j + 1) (2 * (s.sz n 10 (2 * n + 49 - k) : ℝ)) s.J
        (2 * amp n a s * (12 * (gain a s ^ k * eps n a s * s.lam))) :=
    hbM.mono le_rfl fun p hp => ⟨by
      rw [Arith.reduceFil_smul, Site.inc_smul, HCone.dist_smul]
      exact mul_le_mul_of_nonneg_left hp.1 (amp n a s).2, (SOR p hp.2.2).1⟩
  obtain ⟨pr0M, liftsV⟩ := hLiftMeet (𝒮 := 𝒮) (k := 2 * n + 49 - k) (j := j + 1) (Q := s.sz n 10 (2 * n + 50 - k))
    (Z := B.X6) (x := id) (v := amp n a s • u) (b := fun p => amp n a s • b p) (Y := Y) hA hadm (by omega) (by omega)
    hj1 (szmono (by omega)) (hu.smul hA _) n4 n5 srcρ hYm hmost
  refine ⟨Y, fun p => (hYm p).1, ?_, fun V hV hVb => ?_⟩
  swap
  · rw [show 2 * n + 50 - (k + 1) = 2 * n + 49 - k by omega] at hVb
    obtain ⟨w, hw, hwL⟩ := liftsV V hV hVb
    rw [pow_succ (gain a s) k]
    exact ⟨w, hw.mono n6 n7, hwL.mono n9 n13⟩
  rw [pow_succ (gain a s) k, Nat.add_sub_add_right]
  refine (((hyM.and hy'M).and hbM).and pr0M).mono n8 fun p ⟨⟨⟨H1, H0⟩, Hc⟩, Hp⟩ => ⟨?_, ?_, fun E hE => (Hp E hE).trans n12⟩
  ·
    obtain ⟨qL, hqL, hqLle⟩ := hCutDatumLower (L := T.low p) (PN p).1 (PN p).2.2.1 (PN p).2.1 hρ1 rfl hjn
    have lowq := (hCutOrder (h7 p) hqL (hyE p) (hy'E p) (hy₄ p) ht0 Hc.2.1).1 H1.1 H0.1
    have r := isNormalPoint_smul_reading hqL.isNormalPoint₂.1 s.lN
    have low2 := approxLe_of_le_of_approxLe hLeShiftTrans r.eqv (isNormalPoint_smul_reading hqL.isNormalPoint₂.2.2 _)
      (LocalCut.eqv_smul (hy₄ p).1 _) hqLle (approxLe_smul lowq (amp n a s))
    have lm := hLeMeet (PN p).1 hj1 (srcρ p) (hYm p) r (hqL.le.1.smul s.lN)
      ((SOR p Hc.2.2).2.1 _ _ r.eqv (hqL.le.1.smul s.lN) low2)
    exact approxLe_mono lm (by rw [hlN]; exact n10)
  ·
    obtain ⟨qU, hqU, hqUm, hqUle⟩ := hExistsUpper (L := T.high p) (i := j - k) (j := j) (PN p).1 (PN p).2.2.1 hρ1
      (Nat.sub_le j k) hjn
    have H1u := H1.2.1
    rw [show j + 1 - k = j - k + 1 by omega] at H1u
    have upq := (hCutOrder (h7 p) hqU (hyE p) (hy'E p) (hy₄ p) ht0 Hc.2.1).2 H1u H0.2.1
    have hR : (0 : ℝ≥0) < hiN (etaUp n a s) s.lN :=
      lt_of_lt_of_le (by rw [← NNReal.coe_pos, hlN]; linarith) (PN p).1.le.2.1
    have hcard : √(Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ (j + 1))))) ≤ tt s := by
      refine sqrt_le_of_le_sq ht0 ?_
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hp0 : 0 ≤ Real.log ((p.1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (p.1.2.one_lt).le)
      have hjn' : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj1
      exact (mul_le_mul_of_nonneg_right hjn' hp0).trans (PN p).1.ent.1
    have hnrm : ∀ E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ (j + 1)), Unif E →
        nrm (amp n a s • qU E) ≤ 2 * amp n a s * s.lN * tt s := fun E hE => by
      rw [nrm_smul, hlN]
      have h1 := nrm_le_of_le_smul hR hqU.isNormalPoint₂.2.2 hqU.le.2.2 hE
      have h2 : (hiN (etaUp n a s) s.lN : ℝ) ≤ 2 * s.lam := by
        rw [← hlN]; exact_mod_cast (PN p).1.le.2.2
      have h3 : nrm (qU E) ≤ 2 * s.lam * tt s :=
        h1.trans (mul_le_mul h2 hcard (Real.sqrt_nonneg _) (by linarith))
      calc (amp n a s : ℝ) * nrm (qU E) ≤ amp n a s * (2 * s.lam * tt s) :=
            mul_le_mul_of_nonneg_left h3 (amp n a s).2
        _ = _ := by ring
    have mlm := hMeetLeMeet (PN p).1 hj1 (srcρ p) (hYm p) (isNormalPoint_smul_reading hqU.isNormalPoint₂.2.2 _) hρ1 hnrm hqUm
      ((SOR p Hc.2.2).2.2 qU _ upq) Hp
    have hz : IsNormalPoint (upper (T.high p) (j - k) (j + 1)) := by
      rcases Nat.eq_zero_or_pos (j - k) with h | h
      · rw [h]
        exact ((T.high p).good (j + 1)).isNormalPoint₂
      · obtain ⟨i, hi⟩ : ∃ i, j - k = i + 1 := ⟨j - k - 1, by omega⟩
        rw [hi]
        exact (hExistsUpper (L := T.high p) (i := i) (j := j) (PN p).1 (PN p).2.2.1 hρ1 (by omega) hjn).choose_spec.1.isNormalPoint₂.1
    have up2 := approxLe_of_approxLe_of_le hLeShiftTrans (hYm p).1 hqUm (LocalCut.eqv_smul hz.eqv _) mlm hqUle
    exact approxLe_mono up2 (by rw [hlN]; exact n11)

end AbcNumberFields.E.LiftsP
