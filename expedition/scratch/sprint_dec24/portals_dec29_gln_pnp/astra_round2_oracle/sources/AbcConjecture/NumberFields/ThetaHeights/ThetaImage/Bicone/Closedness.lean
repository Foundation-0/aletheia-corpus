module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.Statement

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private lemma thetaFunction_add_period {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (w : Fin g → ℂ) (m q : Fin g → ℤ) (c : Characteristic g M) :
    thetaFunction M τ (w + τ *ᵥ intVector ((M : ℤ) • m) + intVector ((M : ℤ) • q)) c =
      exp (-(Real.pi * I * (intVector ((M : ℤ) • m) ⬝ᵥ τ *ᵥ intVector ((M : ℤ) • m))) -
        2 * Real.pi * I * (intVector ((M : ℤ) • m) ⬝ᵥ w)) * thetaFunction M τ w c := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set m' : Fin g → ℂ := intVector ((M : ℤ) • m) with hm'
  set q' : Fin g → ℂ := intVector ((M : ℤ) • q) with hq'
  have key : ∀ u : Fin g → ℂ, (u + m') ⬝ᵥ τ *ᵥ (u + m') =
      u ⬝ᵥ τ *ᵥ u + 2 * (u ⬝ᵥ τ *ᵥ m') + m' ⬝ᵥ τ *ᵥ m' := by
    intro u
    have hs : m' ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ m' := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]
    simp only [mulVec_add, dotProduct_add, add_dotProduct, hs]
    ring
  unfold thetaFunction
  conv_rhs => rw [← (Equiv.addRight ((M : ℤ) • m)).tsum_eq, ← tsum_mul_left]
  congr 1
  funext n
  simp only [Equiv.coe_addRight]
  set bM : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M with hbM
  set u : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M with hu
  have hv : (fun j => (((n + (M : ℤ) • m) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = u + m' := by
    funext j
    simp [hu, hm', intVector]
    ring
  have hz : (fun j => (w + τ *ᵥ m' + q') j + ((c.2 j : ℕ) : ℂ) / M) =
      (w + bM) + τ *ᵥ m' + q' := by
    funext j
    simp [hbM]
    ring
  have hw : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + bM := by
    funext j
    simp [hbM]
  simp only [hv, hz, hw]
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j - m j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hN : u ⬝ᵥ q' - m' ⬝ᵥ bM = ((∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j -
      m j * ((c.2 j : ℕ) : ℤ)) : ℤ) : ℂ) := by
    simp only [dotProduct, hu, hq', hm', hbM, intVector, ← Finset.sum_sub_distrib, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [key]
  simp only [dotProduct_add, add_dotProduct]
  linear_combination (2 * Real.pi * I) * hN

private def siegelCoord (D : Matrix (Fin g) (Fin g) ℂ) : SiegelIndex g → ℂ :=
  fun p => if p.1.1 = p.1.2 then D p.1.1 p.1.1 / 2 else D p.1.1 p.1.2

private lemma continuous_siegelCoord : Continuous (siegelCoord (g := g)) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [siegelCoord, h, ite_true]
    fun_prop
  · simp only [siegelCoord, h, ite_false]
    fun_prop

private lemma sum_siegelCoord_smul {D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) :
    ∑ p, siegelCoord D p • siegelDirection p = D := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, siegelDirection, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Fintype.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [siegelCoord, hij.ne]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [siegelCoord]; ring
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = i) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = i) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [siegelCoord, hij.ne, hD.apply]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => hp (Subtype.ext (Prod.ext h.2 h.1))
      simp [h1, h2]

private lemma tendsto_thetaFunction (hS : ThetaFunctionSmooth) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) {w : Fin g → ℂ} (c : Characteristic g M)
    {τs : ℕ → Matrix (Fin g) (Fin g) ℂ} {ws : ℕ → Fin g → ℂ} (hsym : ∀ k, (τs k).IsSymm)
    (hτs : Tendsto τs atTop (𝓝 τ)) (hws : Tendsto ws atTop (𝓝 w)) :
    Tendsto (fun k => thetaFunction M (τs k) (ws k) c) atTop (𝓝 (thetaFunction M τ w c)) := by
  obtain ⟨ε, hε, -, hcd⟩ := hS g M τ hτ
  have hcont : ContinuousAt (fun p : (SiegelIndex g → ℂ) × (Fin g → ℂ) =>
      thetaFunction M (siegelChart τ p.1) p.2 c) (0, w) :=
    (hcd c).continuousOn.continuousAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨by simpa using hε, trivial⟩)
  have h1 : Tendsto (fun k => siegelCoord (τs k - τ)) atTop (𝓝 0) := by
    have := ((continuous_siegelCoord.comp
      (continuous_id.sub (continuous_const (y := τ)))).tendsto τ).comp hτs
    have h0 : siegelCoord (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
      ext p; simp [siegelCoord]
    simpa [Function.comp_def, h0] using this
  have := hcont.tendsto.comp (h1.prodMk_nhds hws)
  have comp_eq_chart : ∀ k, siegelChart τ (siegelCoord (τs k - τ)) = τs k := fun k => by
    rw [siegelChart, sum_siegelCoord_smul ((hsym k).sub hτ.1)]; abel
  have h0 : siegelChart τ 0 = τ := by simp [siegelChart]
  convert this using 2 with k
  · simp only [Function.comp_apply, comp_eq_chart]
  · simp only [h0]


private lemma siegel_of_isReducedPoint {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hs : τ.IsSymm) (hr : IsReducedPoint c τ) : Siegel τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hs.apply i j]
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h1 := hr.2.2.1 x
    have hpos : 0 < ∑ k, (τ k k).im * x k ^ 2 := by
      apply Finset.sum_pos' (fun k _ => mul_nonneg (hc.le.trans (hr.1 k)) (sq_nonneg _))
      exact ⟨i, Finset.mem_univ _, mul_pos (hc.trans_le (hr.1 i))
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))⟩
    simpa using (mul_pos hc hpos).trans_le h1

private lemma isCompact_reducedPoints {c : ℝ} (hc : 0 < c) (R : ℝ) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ IsReducedPoint c τ ∧ ∑ i, (τ i i).im ≤ R} := by
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun i =>
    isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) (1 / 2 + R / c))
  · have hred : IsClosed {τ : Matrix (Fin g) (Fin g) ℂ | IsReducedPoint c τ} := by
      simp only [IsReducedPoint, Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      · exact isClosed_iInter fun i => isClosed_le continuous_const
          (Complex.continuous_im.comp (continuous_id.matrix_elem i i))
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
          (continuous_const.mul (Complex.continuous_im.comp
            (continuous_id.matrix_elem i j)).abs)
          ((Complex.continuous_im.comp (continuous_id.matrix_elem i i)).min
            (Complex.continuous_im.comp (continuous_id.matrix_elem j j)))
      · refine isClosed_iInter fun m => isClosed_le ?_ ?_
        · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
            (Complex.continuous_im.comp (continuous_id.matrix_elem i i)).mul continuous_const)
        · simp only [dotProduct, mulVec, Matrix.map_apply]
          exact continuous_finsetSum _ fun i _ => continuous_const.mul
            (continuous_finsetSum _ fun j _ =>
              (Complex.continuous_im.comp (continuous_id.matrix_elem i j)).mul continuous_const)
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
          (Complex.continuous_re.comp (continuous_id.matrix_elem i j)).abs continuous_const
    simp only [Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter hred ?_)
    · exact isClosed_eq continuous_id.matrix_transpose continuous_id
    · exact isClosed_le (continuous_finsetSum _ fun i _ =>
        Complex.continuous_im.comp (continuous_id.matrix_elem i i)) continuous_const
  · rintro τ ⟨hs, hr, htr⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    intro i j
    have hii : (τ i i).im ≤ R :=
      (Finset.single_le_sum (fun k _ => hc.le.trans (hr.1 k)) (Finset.mem_univ i)).trans htr
    have hij : |(τ i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc]
      nlinarith [hr.2.1 i j, min_le_left (τ i i).im (τ j j).im]
    calc ‖τ i j‖ ≤ |(τ i j).re| + |(τ i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2 + R / c := by linarith [hr.2.2.2 i j]


private lemma exists_reduce_mod_period {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (w : Fin g → ℂ) :
    ∃ m q : Fin g → ℤ, ‖w - τ *ᵥ intVector ((M : ℤ) • m) - intVector ((M : ℤ) • q)‖ ≤
      M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by
  classical
  set Y : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im with hY
  have hdet : IsUnit Y.det := (hτ.2.det_pos).ne'.isUnit
  set a : Fin g → ℝ := Y⁻¹ *ᵥ (fun j => (w j).im) with ha
  have hYa : Y *ᵥ a = fun j => (w j).im := by
    rw [ha, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  set b : Fin g → ℝ := fun i => (w i - ∑ j, τ i j * (a j : ℂ)).re with hb
  have hbim : ∀ i, w i - ∑ j, τ i j * (a j : ℂ) = (b i : ℂ) := by
    intro i
    apply Complex.ext
    · simp [hb]
    · have h := congrFun hYa i
      simp only [mulVec, dotProduct, hY, map_apply] at h
      simp [Complex.im_sum, Complex.mul_im, h]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hfl : ∀ x : ℝ, 0 ≤ x - M * ⌊x / M⌋ ∧ x - M * ⌊x / M⌋ ≤ M := by
    intro x
    have h1 := Int.floor_le (x / M)
    have h2 := Int.lt_floor_add_one (x / M)
    rw [le_div_iff₀ hMpos] at h1
    rw [div_lt_iff₀ hMpos] at h2
    constructor <;> nlinarith
  refine ⟨fun j => ⌊a j / M⌋, fun j => ⌊b j / M⌋, ?_⟩
  have key : ∀ i, (w - τ *ᵥ intVector ((M : ℤ) • fun j => ⌊a j / M⌋) -
      intVector ((M : ℤ) • fun j => ⌊b j / M⌋)) i =
      ∑ j, τ i j * ((a j - M * ⌊a j / M⌋ : ℝ) : ℂ) + ((b i - M * ⌊b i / M⌋ : ℝ) : ℂ) := by
    intro i
    have h := hbim i
    simp only [Pi.sub_apply, mulVec, dotProduct, intVector, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [← h]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hnn : (0 : ℝ) ≤ M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by positivity
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro i
  rw [key i]
  calc ‖∑ j, τ i j * ((a j - M * ⌊a j / M⌋ : ℝ) : ℂ) + ((b i - M * ⌊b i / M⌋ : ℝ) : ℂ)‖
      ≤ ∑ j, ‖τ i j‖ * M + M := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hfl (a j)], (hfl (a j)).2⟩)
            (norm_nonneg _)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.2 ⟨by linarith [hfl (b i)], (hfl (b i)).2⟩
    _ ≤ M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by
        rw [← Finset.sum_mul]
        have : ∑ j, ‖τ i j‖ ≤ ∑ i, ∑ j, ‖τ i j‖ :=
          Finset.single_le_sum (f := fun i => ∑ j, ‖τ i j‖)
            (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
        nlinarith


private lemma exists_eq_smul_of_tendsto {ι : Type*} {a : ℕ → ℂ} {v : ℕ → ι → ℂ}
    {v₀ x : ι → ℂ} (hv : Tendsto v atTop (𝓝 v₀)) (hx : Tendsto (fun k => a k • v k) atTop (𝓝 x))
    (hne : v₀ ≠ 0) : ∃ b : ℂ, x = b • v₀ := by
  obtain ⟨i, hi⟩ : ∃ i, v₀ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hvi : Tendsto (fun k => v k i) atTop (𝓝 (v₀ i)) := (tendsto_pi_nhds.mp hv) i
  have hxi : Tendsto (fun k => a k * v k i) atTop (𝓝 (x i)) := (tendsto_pi_nhds.mp hx) i
  have ha : Tendsto a atTop (𝓝 (x i / v₀ i)) := by
    refine (hxi.div hvi hi).congr' ?_
    filter_upwards [hvi.eventually_ne hi] with k hk
    simp only [Pi.div_apply]
    field_simp
  exact ⟨x i / v₀ i, tendsto_nhds_unique hx (ha.smul hv)⟩

private lemma symplecticAction_one (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticAction (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have e11 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have e12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₂]
  have e21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [Matrix.toBlocks₂₁]
  have e22 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  simp only [symplecticAction, symplecticNumerator, symplecticDenominator, e11, e12, e21, e22]
  simp

private lemma exists_symplecticAction_eq (hAct : SymplecticActionSiegel)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ∃ τ₀, Siegel τ₀ ∧ symplecticAction γ τ₀ = τ := by
  have hinv : γ⁻¹ ∈ symplecticGroup (Fin g) ℤ := by
    have h := (⟨γ, hγ⟩⁻¹ : symplecticGroup (Fin g) ℤ).2
    rwa [SymplecticGroup.coe_inv'] at h
  refine ⟨symplecticAction γ⁻¹ τ, (hAct g _ hinv τ hτ).2.1, ?_⟩
  rw [← (hAct g _ hinv τ hτ).2.2 γ hγ, Matrix.mul_nonsing_inv _ (SymplecticGroup.symplectic_det hγ),
    symplecticAction_one]

private lemma exists_thetaFunction_level_eq {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (h : Characteristic g 2) :
    ∃ c : Characteristic g M, thetaFunction M τ w c = thetaFunction 2 τ w h := by
  obtain ⟨k, rfl⟩ := h2
  have hk : 0 < k := by omega
  have hlt : ∀ a : Fin 2, k * (a : ℕ) < 2 * k := fun a => by
    have := a.isLt
    interval_cases (a : ℕ) <;> omega
  have key : ∀ a : ℕ, ((k * a : ℕ) : ℂ) / ((2 * k : ℕ) : ℂ) = (a : ℂ) / ((2 : ℕ) : ℂ) := by
    intro a
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
  refine ⟨(fun j => ⟨k * h.1 j, hlt _⟩, fun j => ⟨k * h.2 j, hlt _⟩), ?_⟩
  simp only [thetaFunction, key]

private lemma exists_subseq_const {M : ℕ} (hM : 0 < M)
    (π : ℕ → Characteristic g M ≃ Characteristic g M) (ζ : ℕ → Characteristic g M → ℂ)
    (hζ : ∀ k c, ζ k c ^ (8 * M ^ 2) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ π₀ ζ₀, ∀ k, π (φ k) = π₀ ∧ ζ (φ k) = ζ₀ := by
  let S : Set ((Characteristic g M ≃ Characteristic g M) × (Characteristic g M → ℂ)) :=
    Set.univ ×ˢ Set.pi Set.univ (fun _ => {z : ℂ | z ^ (8 * M ^ 2) = 1})
  have hroots : {z : ℂ | z ^ (8 * M ^ 2) = 1}.Finite := by
    refine (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRoots (by positivity : 0 < 8 * M ^ 2)] using hz
  have hfin : S.Finite := Set.finite_univ.prod (Set.Finite.pi fun _ => hroots)
  have := hfin.to_subtype
  let f : ℕ → S := fun k => ⟨(π k, ζ k), ⟨trivial, fun c _ => hζ k c⟩⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  replace hy := Set.infinite_coe_iff.mp hy
  refine ⟨Nat.nth (fun k => f k ∈ ({y} : Set S)), Nat.nth_strictMono hy, y.1.1, y.1.2,
    fun k => ?_⟩
  have h := congrArg Subtype.val (Set.mem_singleton_iff.mp (Nat.nth_mem_of_infinite hy k))
  exact Prod.ext_iff.mp h

private lemma mem_thetaBicone_of_tendsto (hAct : SymplecticActionSiegel)
    (hSm : ThetaFunctionSmooth) (hHalf : HalfPeriodsNoCommonZero) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {C δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → IsReducedPoint c₀ τ →
      (∃ c' : Characteristic g M, δ ≤ ‖thetaConstant M τ c'‖) ∧
      (∀ c' : Characteristic g M, ‖thetaConstant M τ c'‖ ≤ C) ∧
      ∀ T : Finset (Characteristic g M), IsQuarterTransversal M T →
        ‖eval (thetaVector M τ) (chiProduct T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    (π₀ : Characteristic g M ≃ Characteristic g M) (ζ₀ : Characteristic g M → ℂ)
    (hζ₀ : ∀ c, ζ₀ c ^ (8 * M ^ 2) = 1)
    (hπT : ∀ T : Finset (Characteristic g M), IsQuarterTransversal M T →
      IsQuarterTransversal M (T.map π₀.toEmbedding))
    (γ : ℕ → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hγ : ∀ k, γ k ∈ symplecticGroup (Fin g) ℤ)
    (hform : ∀ k, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
        ∀ (z : Fin g → ℂ) (c : Characteristic g M),
          thetaFunction M (symplecticAction (γ k) τ) (A *ᵥ z) (π₀ c) =
            s * ζ₀ c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * thetaFunction M τ z c)
    (τ : ℕ → Matrix (Fin g) (Fin g) ℂ) (hτ : ∀ k, Siegel (τ k))
    (hγr : ∀ k, IsReducedPoint c₀ (symplecticAction (γ k) (τ k)))
    (z : ℕ → Fin g → ℂ) (s r : ℕ → ℂ) {x : Characteristic g M ⊕ Characteristic g M → ℂ}
    (hux : Tendsto (fun k => Sum.elim (s k • thetaVector M (τ k))
      (r k • fun c => thetaFunction M (τ k) (z k) c)) atTop (𝓝 x))
    {T : Finset (Characteristic g M)} (hT : IsQuarterTransversal M T)
    (hTx : eval (fun c => x (Sum.inl c)) (chiProduct T) ≠ 0) :
    x ∈ thetaBicone g M := by
  set U := fun k => Sum.elim (s k • thetaVector M (τ k))
    (r k • fun c => thetaFunction M (τ k) (z k) c) with hU
  choose σ A N hσ hA hN using fun k => hform k (τ k) (hτ k)
  set τ' := fun k => symplecticAction (γ k) (τ k) with hτ'def
  have hτ' : ∀ k, Siegel (τ' k) := fun k => (hAct g _ (hγ k) _ (hτ k)).2.1
  have hζne : ∀ c, ζ₀ c ≠ 0 := fun c h => by
    have := hζ₀ c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have hζnorm : ∀ c, ‖ζ₀ c‖ = 1 := fun c => norm_eq_one_of_pow_eq_one (hζ₀ c) (by positivity)
  set lam : ℕ → ℂ := fun k => s k * (σ k)⁻¹ with hlam
  set v : ℕ → Characteristic g M → ℂ :=
    fun k c => (ζ₀ c)⁻¹ * thetaFunction M (τ' k) 0 (π₀ c) with hv
  have hfirst : ∀ k c, U k (Sum.inl c) = lam k * v k c := by
    intro k c
    have h := hN k 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    simp only [hU, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, thetaVector, thetaConstant, hlam, hv,
      hτ'def, h]
    field_simp [hσ k, hζne c]
  choose m q hmq using fun k => exists_reduce_mod_period hM (hτ' k) (A k *ᵥ z k)
  set w : ℕ → Fin g → ℂ := fun k => A k *ᵥ z k - τ' k *ᵥ intVector ((M : ℤ) • m k) -
    intVector ((M : ℤ) • q k) with hw
  set mu : ℕ → ℂ := fun k => r k * (σ k * exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ *
    exp (-(Real.pi * I * (intVector ((M : ℤ) • m k) ⬝ᵥ τ' k *ᵥ intVector ((M : ℤ) • m k))) -
      2 * Real.pi * I * (intVector ((M : ℤ) • m k) ⬝ᵥ w k)) with hmu
  set v2 : ℕ → Characteristic g M → ℂ :=
    fun k c => (ζ₀ c)⁻¹ * thetaFunction M (τ' k) (w k) (π₀ c) with hv2
  have hsecond : ∀ k c, U k (Sum.inr c) = mu k * v2 k c := by
    intro k c
    have h1 := hN k (z k) c
    have h2 := thetaFunction_add_period hM (hτ' k).1 (w k) (m k) (q k) (π₀ c)
    have hsum : w k + τ' k *ᵥ intVector ((M : ℤ) • m k) + intVector ((M : ℤ) • q k) =
        A k *ᵥ z k := by
      simp only [hw]
      abel
    rw [hsum] at h2
    simp only [hτ'def] at h2
    rw [h2] at h1
    simp only [hU, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hmu, hv2]
    have he : exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)) ≠ 0 := Complex.exp_ne_zero _
    have hθ : thetaFunction M (τ k) (z k) c = (σ k * ζ₀ c * exp (Real.pi * I *
        (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ * (exp (-(Real.pi * I * (intVector ((M : ℤ) • m k) ⬝ᵥ
        τ' k *ᵥ intVector ((M : ℤ) • m k))) - 2 * Real.pi * I * (intVector ((M : ℤ) • m k) ⬝ᵥ
        w k)) * thetaFunction M (τ' k) (w k) (π₀ c)) := by
      rw [h1]
      field_simp [hσ k, hζne c, he]
    rw [hθ]
    field_simp [hσ k, hζne c, he]
  obtain ⟨Bu, hBu⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto U hux)
  have hlam_le : ∀ k, ‖lam k‖ ≤ Bu / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hB (τ' k) (hτ' k) (hγr k)).1
    have h1 : ‖U k (Sum.inl (π₀.symm c'))‖ ≤ Bu :=
      (norm_le_pi_norm (U k) _).trans (hBu _ ⟨k, rfl⟩)
    rw [hfirst, hv] at h1
    simp only [Equiv.apply_symm_apply, norm_mul, norm_inv, hζnorm, inv_one, one_mul] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have hchi : ∀ k, eval (fun c => U k (Sum.inl c)) (chiProduct T) =
      ∏ c ∈ T, U k (Sum.inl c) := fun k => by simp [chiProduct, map_prod]
  have hchi_le : ∀ k, ‖eval (fun c => U k (Sum.inl c)) (chiProduct T)‖ ≤
      (Bu / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) := by
    intro k
    have hT' := (hB (τ' k) (hτ' k) (hγr k)).2.2 _ (hπT T hT)
    have he : eval (thetaVector M (τ' k)) (chiProduct (T.map π₀.toEmbedding)) =
        ∏ c ∈ T, thetaFunction M (τ' k) 0 (π₀ c) := by
      simp [chiProduct, map_prod, thetaVector, thetaConstant, Finset.prod_map]
    rw [he] at hT'
    rw [hchi, norm_prod]
    simp only [hfirst, hv, norm_mul, norm_inv, hζnorm, inv_one, one_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← norm_prod]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hlam_le k) _) hT' (norm_nonneg _)
      (pow_nonneg ((norm_nonneg _).trans (hlam_le 0)) _)
  have hlimchi : Tendsto (fun k => eval (fun c => U k (Sum.inl c)) (chiProduct T)) atTop
      (𝓝 (eval (fun c => x (Sum.inl c)) (chiProduct T))) := by
    have hcoord : ∀ c, Tendsto (fun k => U k (Sum.inl c)) atTop (𝓝 (x (Sum.inl c))) :=
      fun c => (tendsto_pi_nhds.mp hux) (Sum.inl c)
    simp only [hchi]
    rw [show eval (fun c => x (Sum.inl c)) (chiProduct T) = ∏ c ∈ T, x (Sum.inl c) by
      simp [chiProduct, map_prod]]
    exact tendsto_finsetProd _ fun c _ => hcoord c
  set η := ‖eval (fun c => x (Sum.inl c)) (chiProduct T)‖ / 2 with hη
  have hη0 : 0 < η := by positivity
  have hev : ∀ᶠ k in atTop, η < ‖eval (fun c => U k (Sum.inl c)) (chiProduct T)‖ :=
    hlimchi.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hTx)))
  set K := (Bu / δ) ^ T.card * C with hK
  set R := (Real.log K - Real.log η) / δ with hR
  have htr : ∀ᶠ k in atTop, ∑ i, (τ' k i i).im ≤ R := by
    filter_upwards [hev] with k hk
    have h := hk.trans_le (hchi_le k)
    rw [← mul_assoc, ← hK] at h
    have hK0 : 0 < K := by
      by_contra hK0
      push Not at hK0
      have : K * Real.exp (-(δ * ∑ i, (τ' k i i).im)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hK0 (Real.exp_pos _).le
      linarith
    have hl := Real.log_lt_log hη0 h
    rw [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    rw [hR, le_div_iff₀ hδ]
    linarith
  have hfreq : ∃ᶠ k in atTop, τ' k ∈ {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ IsReducedPoint c₀ τ ∧ ∑ i, (τ i i).im ≤ R} :=
    (htr.mono fun k hk => ⟨(hτ' k).1, hγr k, hk⟩).frequently
  have : FirstCountableTopology (Matrix (Fin g) (Fin g) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin g → Fin g → ℂ))
  obtain ⟨τs, ⟨hτs_sym, hτs_red, -⟩, φ₁, hφ₁, hlim₁⟩ :=
    (isCompact_reducedPoints hc₀ R).tendsto_subseq' hfreq
  have hτs : Siegel τs := siegel_of_isReducedPoint hc₀ hτs_sym hτs_red
  have hβ : Tendsto (fun k => (M : ℝ) * (∑ i, ∑ j, ‖τ' (φ₁ k) i j‖ + 1)) atTop
      (𝓝 ((M : ℝ) * (∑ i, ∑ j, ‖τs i j‖ + 1))) := by
    refine ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_).add
      tendsto_const_nhds).const_mul _
    exact ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim₁) i)) j).norm
  obtain ⟨Bw, hBw⟩ := hβ.bddAbove_range
  have hwball : ∀ k, w (φ₁ k) ∈ Metric.closedBall (0 : Fin g → ℂ) Bw := fun k => by
    rw [mem_closedBall_zero_iff]
    exact (hmq (φ₁ k)).trans (hBw ⟨k, rfl⟩)
  obtain ⟨ws, -, φ₂, hφ₂, hlim₂⟩ := (isCompact_closedBall (0 : Fin g → ℂ) Bw).tendsto_subseq hwball
  set ψ := φ₁ ∘ φ₂ with hψ
  have hψmono : StrictMono ψ := hφ₁.comp hφ₂
  have hτψ : Tendsto (fun k => τ' (ψ k)) atTop (𝓝 τs) := hlim₁.comp hφ₂.tendsto_atTop
  have hwψ : Tendsto (fun k => w (ψ k)) atTop (𝓝 ws) := hlim₂
  have hUψ : Tendsto (fun k => U (ψ k)) atTop (𝓝 x) := hux.comp hψmono.tendsto_atTop
  have hvlim : Tendsto (fun k => v (ψ k)) atTop
      (𝓝 fun c => (ζ₀ c)⁻¹ * thetaFunction M τs 0 (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (tendsto_thetaFunction hSm hτs (π₀ c) (fun k => (hτ' _).1)
      hτψ tendsto_const_nhds).const_mul _
  have hv0 : (fun c => (ζ₀ c)⁻¹ * thetaFunction M τs 0 (π₀ c)) ≠ 0 := by
    obtain ⟨c', hc'⟩ := (hB τs hτs hτs_red).1
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, hζne,
      false_or] at h'
    rw [thetaConstant, h', norm_zero] at hc'
    linarith
  have hx1 : Tendsto (fun k => lam (ψ k) • v (ψ k)) atTop (𝓝 fun c => x (Sum.inl c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← hfirst]
    exact (tendsto_pi_nhds.mp hUψ) (Sum.inl c)
  obtain ⟨a, ha⟩ := exists_eq_smul_of_tendsto hvlim hx1 hv0
  have hv2lim : Tendsto (fun k => v2 (ψ k)) atTop
      (𝓝 fun c => (ζ₀ c)⁻¹ * thetaFunction M τs ws (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (tendsto_thetaFunction hSm hτs (π₀ c) (fun k => (hτ' _).1)
      hτψ hwψ).const_mul _
  have hv20 : (fun c => (ζ₀ c)⁻¹ * thetaFunction M τs ws (π₀ c)) ≠ 0 := by
    obtain ⟨e, he⟩ := hHalf g τs hτs ws
    obtain ⟨c', hc'⟩ := exists_thetaFunction_level_eq hM h2 τs ws e
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, hζne,
      false_or] at h'
    exact he (hc' ▸ h')
  have hx2 : Tendsto (fun k => mu (ψ k) • v2 (ψ k)) atTop (𝓝 fun c => x (Sum.inr c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← hsecond]
    exact (tendsto_pi_nhds.mp hUψ) (Sum.inr c)
  obtain ⟨b, hb⟩ := exists_eq_smul_of_tendsto hv2lim hx2 hv20
  obtain ⟨τ₀, hτ₀, hτ₀s⟩ := exists_symplecticAction_eq hAct (hγ 0) hτs
  obtain ⟨σ₀, A₀, N₀, hσ₀, hA₀, hN₀⟩ := hform 0 τ₀ hτ₀
  rw [hτ₀s] at hN₀
  have hAinv : A₀ *ᵥ (A₀⁻¹ *ᵥ ws) = ws := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hA₀, one_mulVec]
  refine ⟨τ₀, hτ₀, A₀⁻¹ *ᵥ ws, a * σ₀,
    b * σ₀ * exp (Real.pi * I * ((A₀⁻¹ *ᵥ ws) ⬝ᵥ N₀ *ᵥ (A₀⁻¹ *ᵥ ws))), ?_⟩
  funext i
  cases i with
  | inl c =>
    have h := hN₀ 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    have hx := congrFun ha c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, thetaVector, thetaConstant, hx, h]
    field_simp [hζne c]
  | inr c =>
    have h := hN₀ (A₀⁻¹ *ᵥ ws) c
    rw [hAinv] at h
    have hx := congrFun hb c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hx, h]
    field_simp [hζne c]

public theorem thetaBiconeClosedOffOf_holds : ThetaBiconeClosedOffOf := by
  intro hAct hRed hTr hSm hChi hHalf g
  obtain ⟨c₀, hc₀, hred⟩ := hRed g
  obtain ⟨M₁, hM₁⟩ := hChi g c₀ hc₀
  refine ⟨4 * max M₁ 1, by positivity, fun M hM hdvd x hx hT _ => ?_⟩
  obtain ⟨T, hT, hTx⟩ := hT
  have h2 : 2 ∣ M := dvd_trans ⟨2 * max M₁ 1, by ring⟩ hdvd
  have hle : M₁ ≤ M := le_trans (by omega : M₁ ≤ 4 * max M₁ 1) (Nat.le_of_dvd hM hdvd)
  obtain ⟨C, δ, hδ, hB⟩ := hM₁ M hle
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.mp hx
  choose τ hτ z s r hu using hu
  choose γ hγ hγr using fun k => hred (τ k) (hτ k)
  choose π ζ hζ hπT hform using fun k => hTr g M h2 (γ k) (hγ k)
  obtain ⟨φ, hφ, π₀, ζ₀, hπζ⟩ := exists_subseq_const hM π ζ hζ
  rw [show u = _ from funext hu] at hux
  refine mem_thetaBicone_of_tendsto hAct hSm hHalf hc₀ hM h2 hδ hB π₀ ζ₀
    (fun c => (hπζ 0).2 ▸ hζ (φ 0) c) (fun T hT => (hπζ 0).1 ▸ hπT (φ 0) T hT)
    (fun k => γ (φ k)) (fun k => hγ (φ k)) (fun k => ?_) (fun k => τ (φ k)) (fun k => hτ (φ k))
    (fun k => hγr (φ k)) (fun k => z (φ k)) (fun k => s (φ k)) (fun k => r (φ k))
    (hux.comp hφ.tendsto_atTop) hT hTx
  rw [← (hπζ k).1, ← (hπζ k).2]
  exact hform (φ k)

end AbcNumberFields.ThetaHeights
