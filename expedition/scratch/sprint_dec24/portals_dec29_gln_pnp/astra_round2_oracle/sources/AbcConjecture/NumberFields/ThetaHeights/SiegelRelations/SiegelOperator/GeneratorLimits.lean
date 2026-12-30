module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.SiegelBound

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.CuspDecay

open Matrix Complex MvPolynomial Filter Topology

def cuspLine {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (j : Fin g) (y : ℝ) :
    Matrix (Fin g) (Fin g) ℂ :=
  τ + Matrix.single j j ((y : ℂ) * I)

def charRestrict {g M : ℕ} (j : Fin (g + 1)) (c : Characteristic (g + 1) M) :
    Characteristic g M :=
  (c.1 ∘ j.succAbove, c.2 ∘ j.succAbove)

def minorAt {g : ℕ} (j : Fin (g + 1)) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  τ.submatrix j.succAbove j.succAbove

theorem siegel_cuspLine {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (j : Fin g) {y : ℝ} (hy : 0 ≤ y) : Siegel (cuspLine τ j y) := by
  classical
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm cuspLine
    rw [Matrix.transpose_add, Matrix.transpose_single, hτ.1.eq]
  · have hmap : (cuspLine τ j y).map Complex.im = τ.map Complex.im + Matrix.single j j y := by
      ext a b
      simp only [cuspLine, Matrix.map_apply, Matrix.add_apply, Matrix.single_apply,
        Complex.add_im]
      split_ifs <;> simp
    rw [hmap, ← Matrix.diagonal_single]
    refine hτ.2.add_posSemidef (Matrix.PosSemidef.diagonal fun i => ?_)
    by_cases h : i = j
    · subst h; simp [hy]
    · simp [h]

theorem siegel_mem_siegelDomain {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    τ ∈ siegelDomain g := by
  have hmap : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    ext a b
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hmap]
  exact hτ.2.add hτ.2

theorem thetaTerm_cuspLine {g : ℕ} (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M) (n : Fin g → ℤ) (j : Fin g) (y : ℝ) :
    weightedThetaTerm M P (cuspLine τ j y) c n =
      (Real.exp (-(Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2)) : ℂ) *
        weightedThetaTerm M P τ c n := by
  have key : thetaShift c n ⬝ᵥ (cuspLine τ j y) *ᵥ thetaShift c n =
      thetaShift c n ⬝ᵥ τ *ᵥ thetaShift c n + (y : ℂ) * I * thetaShift c n j ^ 2 := by
    simp only [cuspLine, Matrix.add_mulVec, dotProduct_add]
    congr 1
    simp [Matrix.single_mulVec, dotProduct, Function.update_apply]
    ring
  have hu : thetaShift c n j = (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    simp [thetaShift]
  unfold weightedThetaTerm
  rw [key, hu, Complex.ofReal_exp]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem shift_eq_zero_iff {g M : ℕ} (hM : 0 < M) (c : Characteristic g M)
    (n : Fin g → ℤ) (j : Fin g) :
    (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M = 0 ↔ n j = 0 ∧ (c.1 j : ℕ) = 0 := by
  constructor
  · intro h
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hlt : ((c.1 j : ℕ) : ℝ) < M := by exact_mod_cast (c.1 j).isLt
    have h0 : (0 : ℝ) ≤ ((c.1 j : ℕ) : ℝ) := by positivity
    have h' : (n j : ℝ) * M + ((c.1 j : ℕ) : ℝ) = 0 := by
      field_simp at h
      linarith
    have hn1 : (n j : ℝ) ≤ 0 := by nlinarith
    have hn2 : (-1 : ℝ) < n j := by nlinarith
    have hn : n j = 0 := by
      have a1 : n j ≤ 0 := by exact_mod_cast hn1
      have a2 : -1 < n j := by exact_mod_cast hn2
      omega
    refine ⟨hn, ?_⟩
    rw [hn] at h'
    simp at h'
    exact_mod_cast h'
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

theorem tendsto_thetaMoment_cuspLine (hS : ThetaMomentSummable) {g M : ℕ} (hM : 0 < M)
    (P : MvPolynomial (Fin g) ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (c : Characteristic g M) (j : Fin g) :
    Tendsto (fun y : ℝ => weightedThetaSeries M P (cuspLine τ j y) c) atTop
      (𝓝 (∑' n : Fin g → ℤ,
        if n j = 0 ∧ (c.1 j : ℕ) = 0 then weightedThetaTerm M P τ c n else 0)) := by
  obtain ⟨U, hU, b, hb, hbd⟩ := hS g M P τ (siegel_mem_siegelDomain hτ)
  have hτU : τ ∈ U := mem_of_mem_nhds hU
  show Tendsto (fun y : ℝ => ∑' n, weightedThetaTerm M P (cuspLine τ j y) c n) atTop _
  refine tendsto_tsum_of_dominated_convergence hb (fun n => ?_) ?_
  · simp only [thetaTerm_cuspLine]
    split_ifs with h
    · have h0 : (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M = 0 := (shift_eq_zero_iff hM c n j).2 h
      simp only [h0]
      simp
    · have h0 : (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M ≠ 0 := fun h' =>
        h ((shift_eq_zero_iff hM c n j).1 h')
      have hpos : 0 < Real.pi * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 := by positivity
      have hlim : Tendsto (fun y : ℝ => Real.exp (-(Real.pi * y *
          ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2))) atTop (𝓝 0) := by
        have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hpos)
        refine this.congr (fun y => ?_)
        simp only [Function.comp_apply, id]
        ring_nf
      have := ((Complex.continuous_ofReal.tendsto 0).comp hlim).mul_const
        (weightedThetaTerm M P τ c n)
      simpa using this
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy n
    rw [thetaTerm_cuspLine, norm_mul]
    refine le_trans ?_ (hbd τ hτU c n)
    have h1 : ‖((Real.exp (-(Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2)) : ℝ) : ℂ)‖
        ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_le_one_iff]
      have : 0 ≤ Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 := by positivity
      linarith
    calc _ ≤ 1 * ‖weightedThetaTerm M P τ c n‖ := by gcongr
      _ = _ := one_mul _

theorem thetaShift_insertNth {g M : ℕ} (c : Characteristic (g + 1) M) (j : Fin (g + 1))
    (hc : (c.1 j : ℕ) = 0) (n : Fin g → ℤ) :
    thetaShift c (Fin.insertNth j 0 n) = Fin.insertNth j 0 (thetaShift (charRestrict j c) n) := by
  funext i
  induction i using Fin.succAboveCases j with
  | x => simp [thetaShift, hc]
  | p k => simp [thetaShift, charRestrict]

theorem thetaTerm_insertNth {g M : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (c : Characteristic (g + 1) M) (j : Fin (g + 1)) (hc : (c.1 j : ℕ) = 0) (n : Fin g → ℤ) :
    weightedThetaTerm M 1 τ c (Fin.insertNth j 0 n) =
      weightedThetaTerm M 1 (minorAt j τ) (charRestrict j c) n := by
  set u := thetaShift (charRestrict j c) n with hu
  have h1 : (Fin.insertNth j 0 u : Fin (g + 1) → ℂ) ⬝ᵥ τ *ᵥ Fin.insertNth j 0 u =
      u ⬝ᵥ minorAt j τ *ᵥ u := by
    simp only [dotProduct, mulVec, Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, zero_mul, mul_zero, zero_add, minorAt, submatrix_apply]
  have h2 : (Fin.insertNth j 0 u : Fin (g + 1) → ℂ) ⬝ᵥ (fun i => ((c.2 i : ℕ) : ℂ) / M) =
      u ⬝ᵥ fun i => (((charRestrict j c).2 i : ℕ) : ℂ) / M := by
    simp only [dotProduct, Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, zero_mul, zero_add, charRestrict, Function.comp_apply]
  unfold weightedThetaTerm
  rw [thetaShift_insertNth c j hc n, ← hu, h1, h2]
  simp

theorem tsum_thetaTerm_minorAt {g M : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (c : Characteristic (g + 1) M) (j : Fin (g + 1)) (hc : (c.1 j : ℕ) = 0) :
    (∑' n : Fin (g + 1) → ℤ, if n j = 0 ∧ (c.1 j : ℕ) = 0 then weightedThetaTerm M 1 τ c n else 0) =
      weightedThetaSeries M 1 (minorAt j τ) (charRestrict j c) := by
  have hinj : Function.Injective (fun n : Fin g → ℤ => (Fin.insertNth j 0 n : Fin (g + 1) → ℤ)) :=
    fun n m h => by simpa using congrArg (Fin.removeNth j) h
  rw [← hinj.tsum_eq]
  · unfold weightedThetaSeries
    congr 1
    funext n
    simp only [Fin.insertNth_apply_same, true_and, hc, ite_true]
    exact thetaTerm_insertNth τ c j hc n
  · intro n hn
    have h0 : n j = 0 := by
      by_contra h
      exact hn (by simp [h])
    exact ⟨Fin.removeNth j n, by simp [← h0]⟩

theorem tendsto_thetaConstant_cuspLine (hS : ThetaMomentSummable)
    (hD : ThetaDerivMoment) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ}
    (hτ : Siegel τ) (j : Fin (g + 1)) (c : Characteristic (g + 1) M) :
    Tendsto (fun y : ℝ => thetaConstant M (cuspLine τ j y) c) atTop
      (𝓝 (if (c.1 j : ℕ) = 0 then thetaConstant M (minorAt j τ) (charRestrict j c) else 0)) := by
  have h := tendsto_thetaMoment_cuspLine hS hM 1 hτ c j
  simp only [← (hD _ _ _ _).1] at h
  by_cases hc : (c.1 j : ℕ) = 0
  · simp only [hc, ↓reduceIte]
    rw [(hD _ _ _ _).1, ← tsum_thetaTerm_minorAt τ c j hc]
    exact h
  · simp only [hc, ↓reduceIte]
    simpa [hc] using h

theorem tendsto_frameJacobian_cuspLine (hS : ThetaMomentSummable)
    (hD : ThetaDerivMoment) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (j : Fin g) (f : Frame g M) :
    Tendsto (fun y : ℝ => frameJacobian M (cuspLine τ j y) f) atTop (𝓝 0) := by
  classical
  set S : MvPolynomial (Fin g) ℂ → Characteristic g M → ℂ := fun P c =>
    ∑' n : Fin g → ℤ, if n j = 0 ∧ (c.1 j : ℕ) = 0 then weightedThetaTerm M P τ c n else 0
      with hSdef
  set A : Matrix (Option (SiegelIndex g)) (Option (SiegelIndex g)) ℂ :=
    Matrix.of fun s t => t.elim (S 1 (f s)) fun p => S (X p.1.1 * X p.1.2) (f s) with hAdef
  have hA0 : A.det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (some ⟨(j, j), le_rfl⟩)
    intro s
    simp only [hAdef, Matrix.of_apply, Option.elim_some, hSdef]
    refine (tsum_congr fun n => ?_).trans tsum_zero
    split_ifs with h
    · simp [weightedThetaTerm, thetaShift, h.1, h.2]
    · rfl
  have hent : ∀ s t, Tendsto (fun y : ℝ => (Matrix.of fun s t : Option (SiegelIndex g) =>
      t.elim (thetaConstant M (cuspLine τ j y) (f s)) fun p =>
        thetaConstantDeriv M (cuspLine τ j y) (f s) p) s t) atTop (𝓝 (A s t)) := by
    intro s t
    cases t with
    | none =>
      simp only [hAdef, Matrix.of_apply, Option.elim_none]
      refine (tendsto_thetaMoment_cuspLine hS hM 1 hτ (f s) j).congr' ?_
      filter_upwards with y
      exact ((hD g M _ (f s)).1).symm
    | some p =>
      simp only [hAdef, Matrix.of_apply, Option.elim_some]
      refine (tendsto_thetaMoment_cuspLine hS hM _ hτ (f s) j).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with y hy
      exact ((hD g M _ (f s)).2 (siegel_mem_siegelDomain (siegel_cuspLine hτ j hy)) p).symm
  rw [← hA0]
  simp only [frameJacobian, Matrix.det_apply]
  refine tendsto_finsetSum _ fun e _ => ?_
  exact (tendsto_finsetProd _ fun i _ => hent (e i) i).const_smul _

def cuspValue {g M : ℕ} (j : Fin (g + 1))
    (σ : Characteristic (g + 1) M ≃ Characteristic (g + 1) M) (ζ : Characteristic (g + 1) M → ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) : Characteristic (g + 1) M ⊕ Frame (g + 1) M → ℂ :=
  Sum.elim (fun c => ζ c * if ((σ c).1 j : ℕ) = 0 then
    thetaConstant M τ' (charRestrict j (σ c)) else 0) fun _ => 0

theorem tendsto_twist_cuspLine (hS : ThetaMomentSummable) (hD : ThetaDerivMoment)
    {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ)
    (j : Fin (g + 1)) (σ : Characteristic (g + 1) M ≃ Characteristic (g + 1) M)
    (ζ : Characteristic (g + 1) M → ℂ)
    (G : MvPolynomial (Characteristic (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    Tendsto (fun y : ℝ => aeval (twistValue σ ζ (cuspLine τ j y)) G) atTop
      (𝓝 (aeval (cuspValue j σ ζ (minorAt j τ)) G)) := by
  have hv : Tendsto (fun y : ℝ => twistValue σ ζ (cuspLine τ j y)) atTop
      (𝓝 (cuspValue j σ ζ (minorAt j τ))) := by
    rw [tendsto_pi_nhds]
    rintro (c | f)
    · simp only [twistValue, cuspValue, Sum.elim_inl]
      exact (tendsto_thetaConstant_cuspLine hS hD hM hτ j (σ c)).const_mul (ζ c)
    · simp only [twistValue, cuspValue, Sum.elim_inr]
      simpa using (tendsto_frameJacobian_cuspLine hS hD hM hτ j (fun s => σ (f s))).const_mul
        (∏ s, ζ (f s))
  exact ((MvPolynomial.continuous_eval (p := G)).tendsto _).comp hv

theorem siegel_minorAt {g : ℕ} (j : Fin (g + 1))
    {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : Siegel τ) : Siegel (minorAt j τ) := by
  refine ⟨hτ.1.submatrix _, ?_⟩
  have : (minorAt j τ).map Complex.im = (τ.map Complex.im).submatrix j.succAbove j.succAbove := by
    ext a b
    simp [minorAt]
  rw [this]
  exact hτ.2.submatrix (Fin.succAbove_right_injective)

end AbcNumberFields.ThetaHeights.CuspDecay
