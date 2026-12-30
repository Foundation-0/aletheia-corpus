import ZilberPink.Siegel.Defs
import ZilberPink.Siegel.PointCounting.SymmetricMatrices
import ZilberPink.Siegel.PointCounting.GaussianSeries

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.Count
open Matrix Complex IdempotentFiltration

variable {g : ℕ}

theorem omL_mul_eq_zero_iff {n : Type} (τ : Pt g) (Z : Matrix (SymplecticIndex g) n ℂ) : omL τ * Z = 0 ↔ PeriodIdempotent τ * Z = 0 := by
  have e1 : PeriodIdempotent τ = fromRows (1 : Pt g) (0 : Pt g) * omL τ := by
    simp [PeriodIdempotent, omL, fromRows_mul_fromCols]
  have e2 : omL τ = fromCols (1 : Pt g) (0 : Pt g) * PeriodIdempotent τ := by
    simp [PeriodIdempotent, omL, fromCols_mul_fromBlocks]
  exact ⟨fun h => by rw [e1, Matrix.mul_assoc, h, Matrix.mul_zero],
    fun h => by rw [e2, Matrix.mul_assoc, h, Matrix.mul_zero]⟩

theorem mul_omR_eq_zero_iff {n : Type} (τ : Pt g) (Z : Matrix n (SymplecticIndex g) ℂ) :
    Z * omR τ = 0 ↔ Z * (1 - PeriodIdempotent τ) = 0 := by
  have e0 : 1 - PeriodIdempotent τ = fromBlocks 0 τ 0 1 := by
    rw [sub_eq_iff_eq_add, ← fromBlocks_one, PeriodIdempotent, fromBlocks_add]
    simp
  have e1 : 1 - PeriodIdempotent τ = omR τ * fromCols (0 : Pt g) (1 : Pt g) := by
    rw [e0, omR, fromRows_mul_fromCols]
    simp
  have e2 : omR τ = (1 - PeriodIdempotent τ) * fromRows (0 : Pt g) (1 : Pt g) := by
    rw [e0, omR, fromBlocks_mul_fromRows]
    simp
  exact ⟨fun h => by rw [e1, ← Matrix.mul_assoc, h, Matrix.zero_mul],
    fun h => by rw [e2, ← Matrix.mul_assoc, h, Matrix.zero_mul]⟩

theorem keeps_iff (v : MatrixTensorSquare₂ g ℂ) (τ : Pt g) : Keeps v τ ↔ PreservesIdempotentFiltration (tensorToMatrixLinearMap fun e => v e.1 e.2) (PeriodIdempotent τ) := by
  have h : ∀ Y : Mat g ℂ, omL τ * Y * omR τ = 0 ↔ PeriodIdempotent τ * Y * (1 - PeriodIdempotent τ) = 0 := fun Y => by
    rw [mul_omR_eq_zero_iff, Matrix.mul_assoc, omL_mul_eq_zero_iff, Matrix.mul_assoc]
  refine forall_congr' fun Y => ?_
  rw [h, h, omL_mul_eq_zero_iff, omL_mul_eq_zero_iff, mul_omR_eq_zero_iff, mul_omR_eq_zero_iff]
  rfl

theorem thetaNull_analytic_in_chart (ha : MonomialSeriesAnalytic) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (i : LevelCharacteristic g M) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (qe ζ) = thetaNull₂ M (tau w ζ) i) ∧
      ∀ q ∈ closure (qe '' {ζ | Low c (tau w ζ)}), AnalyticAt ℂ F q := by
  let a : Fin g → ℚ := fun j => -(((i (.inr j) : ℕ) : ℚ) / M)
  let b : Fin g → ℚ := fun j => ((i (.inl j) : ℕ) : ℚ) / M
  obtain ⟨F, h1, h2⟩ := GaussianSeries.gauss ha M hM w hw (fun j => ((i (.inr j) : ℕ) : ℤ))
    (fun n => ex ((∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) : ℂ)) (fun n => by
      generalize (∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) = x
      rw [ex, Complex.norm_exp]
      simp) c hc
  refine ⟨F, fun ζ => (h1 ζ).trans (tsum_congr fun n => ?_), h2⟩
  simp only [ex, ← Complex.exp_add]
  congr 1
  simp only [a, b, dotProduct, sub_eq_add_neg]
  push_cast
  ring

theorem good_of_reduced {c : ℝ} (hc : 0 < c) {τ : Pt g} (h : Reduced c τ) : Good c c⁻¹ (c * c) τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.1, fun a b => (h5 a b).trans (by norm_num), fun m => le_trans ?_ (h4 m),
    fun a => (τ a a).im, fun a => hc.trans_le (h2 a), fun a b => ?_, fun m => (h4 m).trans_eq ?_⟩
  · rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (h2 a) (sq_nonneg _)) hc.le
  · rw [le_inv_mul_iff₀ hc]
    exact h3 a b
  · simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]

theorem keeps_of (d : I8 g → ℂ) (τ : Pt g) :
    Keeps (Matrix.of fun x y => d (x, y)) τ ↔ PreservesIdempotentFiltration (tensorToMatrixLinearMap d) (PeriodIdempotent τ) := keeps_iff _ _

theorem keeps_int (v : MatrixTensorSquare₂ g ℤ) (τ : Pt g) :
    Keeps (v.map (Int.cast : ℤ → ℂ)) τ ↔ PreservesIdempotentFiltration (tensorToMatrixLinearMap fun e => ((v e.1 e.2 : ℤ) : ℂ)) (PeriodIdempotent τ) :=
  keeps_iff _ _

theorem arc_of_disc (Q : Pt g → Prop) (v : MatrixTensorSquare₂ g ℤ) (p : Pt g)
    (h : Disc (fun d τ => Q τ ∧ PreservesIdempotentFiltration (tensorToMatrixLinearMap d) (PeriodIdempotent τ)) (fun e => v e.1 e.2) p) :
    ∃ (τ : ℂ → Pt g) (w : ℂ → MatrixTensorSquare₂ g ℂ),
      Arc τ ∧ Hol (ent w) ∧ τ 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ RkLe 1 (ent w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, (τ t ∈ siegel g ∧ Q (τ t)) ∧ Keeps (w t) (τ t) := by
  obtain ⟨τ, d, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have he : ent (fun t => Matrix.of fun x y => d t (x, y)) = d := rfl
  refine ⟨τ, fun t => Matrix.of fun x y => d t (x, y),
    ⟨fun q => h1 q.1 q.2, fun t ht => ⟨(h7 t ht).1, (h7 t ht).2.1⟩, h5⟩, ?_, h3, ?_, ?_,
    fun t ht => ⟨⟨⟨(h7 t ht).1, (h7 t ht).2.1⟩, (h7 t ht).2.2.1⟩,
      (keeps_of (d t) (τ t)).2 (h7 t ht).2.2.2⟩⟩
  · rw [he]
    exact h2
  · ext x y
    exact congrFun h4 (x, y)
  · rw [he]
    intro j
    obtain ⟨H, hH, hz⟩ := h6 (j 0) (j 1)
    refine ⟨H, hH, fun t ht => ?_⟩
    have : (fun i => d t (j i)) = ![d t (j 0), d t (j 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [this]
    exact hz t ht

theorem eval_chart (ha : MonomialSeriesAnalytic) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (P : MvPolynomial (LevelCharacteristic g M) ℂ) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (qe ζ) = MvPolynomial.eval (thetaNull₂ M (tau w ζ)) P) ∧
      ∀ q ∈ closure (qe '' {ζ | Low c (tau w ζ)}), AnalyticAt ℂ F q := by
  choose F h1 h2 using thetaNull_analytic_in_chart ha M hM w hw hc
  refine ⟨fun x => MvPolynomial.eval (fun j => F j x) P, fun ζ => ?_,
    fun q hq => analyticAt_eval F q (fun j => h2 j q hq) _⟩
  exact congrArg (fun x => MvPolynomial.eval x P) (funext fun j => h1 j ζ)

theorem count_unif (h0 : ChartCountUniform) (hch : RankOneConesCoverForms) (ha : MonomialSeriesAnalytic) (M : ℕ) (hM : 0 < M) {α : Type} [Fintype α]
    (β : Type) [Fintype β] (P : α → MvPolynomial (LevelCharacteristic g M) ℂ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (a : β → α → ℂ) (V : Set (Pt g)),
      V = {τ ∈ siegel g | ∀ k, ∑ i, a k i * MvPolynomial.eval (thetaNull₂ M τ) (P i) = 0} →
      ∀ (T : ℝ) (S : Finset (Pt g)) (v : Pt g → MatrixTensorSquare₂ g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ V ∧ Reduced c p ∧ Keeps ((v p).map (Int.cast : ℤ → ℂ)) p ∧
        ∀ a b, |(v p a b : ℝ)| ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → Pt g) (w : ℂ → MatrixTensorSquare₂ g ℂ),
        Arc τ ∧ Hol (ent w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ RkLe 1 (ent w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ Keeps (w t) (τ t) := by
  obtain ⟨C, hC⟩ := count_mat h0 hch β (fun i τ => MvPolynomial.eval (thetaNull₂ M τ) (P i)) hε (2 * M)
    (by omega) c⁻¹ hc (mul_pos hc hc)
    (fun K w hw i => eval_chart ha M hM w hw (mul_pos hc hc) (P i))
  refine ⟨C, fun a V hV T S v hT hS hcard => ?_⟩
  have hV' : ∀ τ, τ ∈ V ↔ τ ∈ siegel g ∧ ∀ k, ∑ i, a k i * MvPolynomial.eval (thetaNull₂ M τ) (P i) = 0 :=
    fun τ => by rw [hV]; rfl
  obtain ⟨p, hp, p', hp', hD⟩ := hC a T S (fun p e => v p e.1 e.2) hT
    (fun p hp => ⟨good_of_reduced hc (hS p hp).2.1, ((hV' p).1 (hS p hp).1).2,
      (keeps_int (v p) p).1 (hS p hp).2.2.1, fun e => (hS p hp).2.2.2 e.1 e.2⟩) hcard
  obtain ⟨τ, w, h1, h2, h3, h4, h5, h6⟩ := arc_of_disc
    (fun τ => ∀ k, ∑ i, a k i * MvPolynomial.eval (thetaNull₂ M τ) (P i) = 0) (v p') p hD
  exact ⟨p, hp, p', hp', τ, w, h1, h2, h3, h4, h5, fun t ht => ⟨(hV' _).2 (h6 t ht).1, (h6 t ht).2⟩⟩

theorem CountImplication (h0 : ChartCountUniform) (hch : RankOneConesCoverForms) (ha : MonomialSeriesAnalytic) : SiegelZilberPink.ThetaPointCount := by
  intro g
  refine ⟨1, one_pos, fun M hM _ V c ε ⟨𝒯, h𝒯, hV⟩ hc hε => ?_⟩
  obtain ⟨n, P, hP⟩ := exists_finite_same_zeroLocus {Q : MvPolynomial (LevelCharacteristic g M) ℂ |
    (fun τ => MvPolynomial.eval (thetaNull₂ M τ) Q) ∈ 𝒯}
  obtain ⟨C, hC⟩ := count_unif h0 hch ha M hM (Fin n) P hc hε
  refine ⟨C, hC (fun k i => if k = i then 1 else 0) V ?_⟩
  rw [hV]
  ext τ
  refine and_congr_right fun _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hP]
  refine ⟨fun h Q hQ => h _ hQ, fun h f hf => ?_⟩
  obtain ⟨k, Q, -, -, rfl⟩ := h𝒯 hf
  exact h Q hf

end SiegelZilberPink.Count
