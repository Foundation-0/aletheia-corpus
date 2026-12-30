import AbcConjecture.NumberFields.AlgebraicPoints.PairStatements
import AbcConjecture.NumberFields.HeightInequalities.Effective.VojtaInequality.DualDerivations

noncomputable section
namespace AbcNumberFields.Points.VojtaDual
open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities AbcNumberFields.V.Four AbcNumberFields.DegreeFree
open AbcNumberFields.V.Charts (SumOverPlaces CountOverPlaces Cover)

private theorem final_le {m k g R : ℕ} {hp H S FS d E T : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R) (hm : m ≤ g)
    (hsum : hp ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (hFS : FS ≤ m * ((1 / (g + 1) ^ 2 : ℝ) * H + d * E)) (hT : m * E + (m + 2) * R ≤ T) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T := by
  have hd0 : 0 < d := by linarith
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g + 1) ^ 2 : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hg, one_mul]
    nlinarith
  have hlog : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have h2 : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have h3 : ((m : ℝ) * E + (m + 2) * R) * d ≤ T * d := mul_le_mul_of_nonneg_right hT hd0.le
  rw [div_le_iff₀ hd0]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + T * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem vojtaDual_of_levels (hsum : SumOverPlaces) (hcount : CountOverPlaces) {a : ℕ} {G E : ℕ → ℕ} {C g : ℕ}
    (hPP : PairPoint a G) (hBC : BoundsOfCoverQuot G) (hFF : FieldFrames E G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {m k N : ℕ} {f : Fin N → P.K} {𝒞 : Cover P m k f}
    {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {s : P.K} (hdual : DualTo P T) (hPB : PairBounded g P T)
    (h𝒞 : CoverBounded g 𝒞) (hps : ∀ i, s * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F]
    {y : Fin (P.M + 1) → F} (hy : Specialises P.x y) (ha : P.M + 1 ≤ a) (hgG : g ≤ G g) (hGG : G (G g) ≤ C)
    (hEC : E g ≤ C) (hC0 : 0 ≤ threshold C F)
    (hC : ∀ R : ℕ, R ≤ 2 ^ G g → (m : ℝ) * threshold (E g) F + (m + 2) * R ≤ threshold C F) :
    Exceptional C (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * P.truncCount y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + threshold C F := by
  classical
  have hm : m ≤ g := by have := h𝒞.1; omega
  have hTc := hcount P F y
  have hh := logHeight_nonneg y
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  by_cases hf : f = 0
  ·
    refine .inr ?_
    have hzero : (fun i => aeval y (p i)) = 0 := by
      funext i
      exact hy _ (by rw [← hps i, hf, Pi.zero_apply, mul_zero])
    rw [hzero, logHeight_zero, zero_div]
    have := mul_nonneg (Nat.cast_nonneg m) hTc.2.1
    have : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) :=
      mul_nonneg (by positivity) (div_nonneg hh (by linarith))
    linarith
  rcases hPP (G g) P T ha (AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities.VojtaDualWith.pairBounded_mono hgG hPB) F y hy with hex | ⟨z, hzQ, hzx⟩
  · exact .inl (AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities.VojtaDualWith.exceptional_mono hGG hex)
  have hzy : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  obtain ⟨n, R, u, hn, hR2, hfQ, hR, hu, hJ, hb⟩ := hBC g P T m k N f 𝒞 hf hPB hdual h𝒞
  rcases hFF g P T (Fin n) u hPB hdual (by simpa using hn) hu hJ F z hzQ with hex | hfr
  · refine .inl (AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities.VojtaDualWith.exceptional_mono hEC ?_)
    rwa [show (fun i => z.val (P.x (T i))) = y ∘ T from funext fun i => (hzx (T i)).2] at hex
  obtain ⟨hy0, hJz, huz, hg, atInf, atFin, hloc⟩ := hb F z hzQ
  rw [hzy] at hg hloc
  refine .inr ?_
  have hfA : ∀ i, f i ∈ z.A := fun i => hzQ _ (hfQ i)
  have hpA : ∀ i, aeval P.x (p i) ∈ z.A ∧ z.val (aeval P.x (p i)) = aeval y (p i) := fun i => by
    have := AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities.VojtaDualWith.aeval_mem_val z P.x (fun l => (hzx l).1) (p i)
    rw [hzy] at this
    exact this
  have hcross : ∀ i j, aeval y (p i) * z.val (f j) = aeval y (p j) * z.val (f i) := fun i j => by
    have e : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by rw [← hps i, ← hps j]; ring
    have := congrArg z.val e
    rwa [AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities.VojtaDualWith.val_mul z (hpA i).1 (hfA j),
      AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities.VojtaDualWith.val_mul z (hpA j).1 (hfA i), (hpA i).2, (hpA j).2] at this
  have hpf := AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities.VojtaDualWith.logHeight_le_of_proportional hy0 hcross
  have hy1 : y 0 = 1 := by
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simpa [sub_eq_zero] using this
  have hSum := hsum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i)) y
    (fun a => z.val (P.logJacobian (u a))) (fun a i => z.val (u a i)) (Charts.MeetsAt P y) atInf atFin
    hR hy0 (fun h => one_ne_zero (hy1.symm.trans (congrFun h 0))) hJz huz (hTc.2.2 hg) hloc
  have hfs : ∑ l : Fin m, frameSum (fun β => z.val (P.logJacobian (u β)))
      (fun β i => z.val (u β i)) (atInf l) (atFin l) ≤
        m * ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * threshold (E g) F) := by
    calc _ ≤ ∑ _l : Fin m, ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * threshold (E g) F) :=
          Finset.sum_le_sum fun l _ => by simpa [hzy] using hfr (atInf l) (atFin l)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hTc.1]
  exact final_le hd hh hR hm (hpf.trans hSum) hfs (hC R hR2)

end AbcNumberFields.Points.VojtaDual
