import ZilberPink.Modular.ModularTorusCounting.CountingLemmas
import ZilberPink.Modular.PointCounting.ExponentialCompositions
import ZilberPink.Modular.PointCounting.Cells
import ZilberPink.Modular.Tower.Closure
import ZilberPink.Siegel.PointCounting.Descent

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SiegelZilberPink.Count.SiegelChartFrame

noncomputable section

open Filter Topology ZilberPinkModular.F ZilberPinkModular.MixedModularTorusCount ZilberPinkModular.MixedModularTorusCount.PilaWilkieClassClosure ZilberPinkModular.F.F1Closure ZilberPinkModular.GL.ExponentialCompositionClass

def ql {n s : ℕ} (κ : Fin n → Fin s → ℚ) : (Fin s → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v j := ∑ i, ((κ j i : ℚ) : ℂ) * v i
  map_add' v w := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem coordinate_linear_map_apply {n s : ℕ} (κ : Fin n → Fin s → ℚ) (v : Fin s → ℂ) (j : Fin n) :
    ql κ v j = ∑ i, ((κ j i : ℚ) : ℂ) * v i := rfl

theorem inF_affine {N ℓ : ℕ} {T : ℕ → ℝ} {S : Seq N ℓ} (hT : Tendsto T Hy atTop) (a : ℕ → ℂ)
    (L : ℕ → (Fin N → ℂ) →ₗ[ℂ] ℂ) : InF T S (fun m y => a m + L m y.1) := by
  classical
  refine inF_add' F1a_holds hT (inF_const' F1c_holds F1e_holds hT a) ?_
  refine inF_congr' (inF_sum' F1a_holds F1c_holds F1e_holds hT Finset.univ
    (fun i m y => L m (fun j => if i = j then 1 else 0) * y.1 i)
    fun i _ => inF_smul' F1c_holds hT _ (inF_coord' F1e_holds hT i)) ?_
  funext m y
  rw [LinearMap.pi_apply_eq_sum_univ (L m) y.1]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

theorem inF_analytic_comp_qe {N ℓ K : ℕ} {T : ℕ → ℝ} (hT : ZilberPinkModular.GL.TT T) {S : Seq N ℓ} (hB : Base T S)
    (ζ0 : ℕ → Fin K → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] (Fin K → ℂ)) (κ' : Fin K → Fin ℓ → ℚ)
    (φ : (Fin K → ℂ) → ℂ) (qs : Fin K → ℂ) (hφ : AnalyticAt ℂ φ qs) (P : Fin K → Prop)
    (h1 : ∀ j, ¬ P j → κ' j = 0 ∧ Tendsto (fun m => ee (ζ0 m j)) Hy (𝓝 (qs j)))
    (h2 : ∀ j, P j → qs j = 0 ∧
      EventuallyForAllInSeq S (fun m x => LogSquaredSeq T m < ((ζ0 m + (L x.1 + ql κ' x.2)) j).im)) :
    InF T S (fun m x => φ (qe (ζ0 m + (L x.1 + ql κ' x.2)))) := by
  classical
  let e := Fintype.equivFin {j // P j}
  let π : Par ℓ :=
    { r := K
      p := Fintype.card {j // P j}
      lam := fun m j => if P j then 0 else ee (ζ0 m j) - qs j
      c := fun m i => ee (ζ0 m (e.symm i).1)
      κ := fun i => κ' (e.symm i).1
      c_ne := fun _ _ => Complex.exp_ne_zero _
      lam_tendsto := tendsto_pi_nhds.mpr fun j => by
        by_cases h : P j
        · simp [h]
        · simpa [h] using (h1 j h).2.sub_const (qs j) }
  let G : (Fin K → ℂ) × (Fin (Fintype.card {j // P j}) → ℂ) × (Fin N → ℂ) → Fin K → ℂ :=
    fun w j => (if h : P j then w.2.1 (e ⟨j, h⟩) else qs j + w.1 j) * ee (L w.2.2 j)
  refine ⟨π, fun w => φ (G w), ?_, ?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
  · intro C
    obtain ⟨η, hη, hBη⟩ := hB
    have hlog : Tendsto (fun m => Real.log (T m)) Hy atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [hBη, Filter.eventually_all.2 (fun j : {j // P j} => (h2 j.1 j.2).2),
      hlog.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m hBm hIm hLm
    intro x hx
    have hT1 : 1 ≤ T m := hT.2 m
    have hParameterPos : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hParameterPos.le _)]
    intro i
    show ‖ee (ζ0 m (e.symm i).1) * ee (ql κ' x.2 (e.symm i).1)‖ ≤ _
    rw [← expTwoPiI_add_eq_mul₂, norm_expTwoPiI_eq_exp, Real.rpow_def_of_pos hParameterPos, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (hBm x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith))
    have hLt : (L x.1 (e.symm i).1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1 (e.symm i).1).im ≤ |(L x.1 (e.symm i).1).im| := le_abs_self _
        _ ≤ ‖L x.1 (e.symm i).1‖ := Complex.abs_im_le_norm _
        _ ≤ ‖(LinearMap.toContinuousLinearMap L) x.1‖ := norm_le_pi_norm (L x.1) _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have hIx := hIm (e.symm i) x hx
    simp only [Pi.add_apply, Complex.add_im, LogSquaredSeq] at hIx
    exact key_ineq _ _ _ _ _ _ (norm_nonneg _) hLt hLm (by linarith)
  · have h0 : G 0 = qs := by
      funext j
      by_cases h : P j
      · simp [G, h, (h2 j h).1]
      · simp [G, h, expTwoPiI_zero₃]
    refine AnalyticAt.comp_of_eq hφ (AnalyticAt.pi fun j => ?_) h0
    refine AnalyticAt.mul ?_ (analyticAt_expTwoPiI_linearMap ((LinearMap.proj j).comp L) 0)
    by_cases h : P j
    · simp only [dif_pos h]
      exact analyticAt_nu _ _
    · simp only [dif_neg h]
      exact analyticAt_const.add (analyticAt_lam _ _)
  · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
    simp only [one_mul]
    congr 1
    funext j
    show ee (ζ0 m j + (L y.1 j + ql κ' y.2 j)) =
      (if h : P j then π.nu m y.2 (e ⟨j, h⟩) else qs j + π.lam m j) * ee (L y.1 j)
    rw [expTwoPiI_add_eq_mul₂, expTwoPiI_add_eq_mul₂]
    by_cases h : P j
    · rw [dif_pos h]
      simp only [Par.nu, π, Equiv.symm_apply_apply, coordinate_linear_map_apply]
      ring
    · rw [dif_neg h]
      simp [π, h, coordinate_linear_map_apply, (h1 j h).1, expTwoPiI_zero₃]

structure ChartFrameData (M : Model) (β L : Type) where
  T : ℕ → ℝ
  g : Chc M
  G : ℕ → β → (Fin M.K → ℂ) → ℂ
  Rp : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ
  s' : ℕ
  ℓ : ℕ
  r : ℕ
  μ : Fin s' → Fin M.K → ℚ
  μ' : Fin ℓ → Fin M.K → ℚ
  κ : Fin M.K → Fin s' → ℚ
  κ' : Fin M.K → Fin ℓ → ℚ
  B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)
  ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)
  Pm : M.ι → ℕ → MvPolynomial M.ι ℂ

namespace ChartFrameData

variable {M : Model} {β L : Type} [Fintype β] [Fintype L] (cd : ChartFrameData M β L) (x0 : ℕ → X M.K 0)

abbrev ChartFrameIndex : Type := M.ι ⊕ Fin cd.s' ⊕ Fin cd.r

def ChartFrameIndexCard : ℕ := Fintype.card cd.ChartFrameIndex

def sx : cd.ChartFrameIndex ≃ Fin cd.ChartFrameIndexCard := Fintype.equivFin _

def ph : cd.ChartFrameIndex → ℕ → X M.K 0 → ℂ
  | Sum.inl e, m, x => ((cd.g m x e : ℤ) : ℂ) / ((cd.T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => ql cd.μ x.1 i
  | Sum.inr (Sum.inr l), m, x => cd.B m (ql cd.μ' x.1) l

def emb (m : ℕ) (x : X M.K 0) : X cd.ChartFrameIndexCard cd.ℓ :=
  (fun q => cd.ph (cd.sx.symm q) m x - cd.ph (cd.sx.symm q) m (x0 m), ql cd.μ' x.1)

def pu : (Fin cd.ChartFrameIndexCard → ℂ) →ₗ[ℂ] (Fin cd.s' → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.sx (Sum.inr (Sum.inl i))

def ps : (Fin cd.ChartFrameIndexCard → ℂ) →ₗ[ℂ] (Fin cd.r → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => cd.sx (Sum.inr (Sum.inr i))

def dOf (m : ℕ) (y : X cd.ChartFrameIndexCard cd.ℓ) (e : M.ι) : ℂ :=
  ((cd.g m (x0 m) e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.sx (Sum.inl e))

def zeta0 (m : ℕ) : Fin M.K → ℂ := ql cd.κ (ql cd.μ (x0 m).1)

def chartLinearPart : X cd.ChartFrameIndexCard cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ) :=
  ((ql cd.κ).comp cd.pu).comp (LinearMap.fst ℂ _ _) + (ql cd.κ').comp (LinearMap.snd ℂ _ _)

def zeta (m : ℕ) (y : X cd.ChartFrameIndexCard cd.ℓ) : Fin M.K → ℂ :=
  cd.zeta0 x0 m + (ql cd.κ (cd.pu y.1) + ql cd.κ' y.2)

def hlin (m : ℕ) : X cd.ChartFrameIndexCard cd.ℓ →ₗ[ℂ] (Fin cd.r → ℂ) :=
  (cd.B m).comp (LinearMap.snd ℂ _ _) - cd.ps.comp (LinearMap.fst ℂ _ _)

def h0 (m : ℕ) : Fin cd.r → ℂ := cd.B m (ql cd.μ' (x0 m).1)

def chartAffineMap (m : ℕ) (t : Fin cd.ChartFrameIndexCard → ℂ) : Fin M.K → ℂ :=
  cd.zeta0 x0 m + ql cd.κ' (cd.ρ m (cd.h0 x0 m)) +
    (ql cd.κ (cd.pu t) + ql cd.κ' (cd.ρ m (cd.ps t)))

def fG : M.ι ⊕ β ⊕ L → ℕ → X cd.ChartFrameIndexCard cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.dOf x0 m y) (cd.Pm e m)
  | Sum.inr (Sum.inl i), m, y => cd.G m i (cd.zeta x0 m y)
  | Sum.inr (Sum.inr l), m, y =>
      MvPolynomial.eval (Sum.elim (cd.dOf x0 m y) (cd.chartAffineMap x0 m y.1)) (cd.Rp m l)

def Fr : Frm M where
  Nt := cd.ChartFrameIndexCard
  ℓ := cd.ℓ
  ℓ1 := cd.r
  na := Fintype.card (M.ι ⊕ β ⊕ L)
  emb := cd.emb x0
  gOf := cd.dOf x0
  zeta := cd.zeta x0
  f := fun q => cd.fG x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm q)
  h := cd.hlin
  eg := fun e => cd.sx (Sum.inl e)
  g0 := fun m => cd.g m (x0 m)
  Mp := cd.μ'

omit [Fintype β] [Fintype L]

theorem hlin_eq_B_sub_ps (m : ℕ) (y : X cd.ChartFrameIndexCard cd.ℓ) : cd.hlin m y = cd.B m y.2 - cd.ps y.1 := rfl

theorem dOf_emb (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X M.K 0) :
    cd.dOf x0 m (cd.emb x0 m x) = cZ (cd.g m x) := by
  funext e
  have hT0 : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := hT m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  simp only [dOf, emb, Equiv.symm_apply_apply, ph, cZ]
  field_simp
  ring

theorem pu_emb_eq_ql_sub_ql (m : ℕ) (x : X M.K 0) :
    cd.pu (cd.emb x0 m x).1 = ql cd.μ x.1 - ql cd.μ (x0 m).1 := by
  funext i
  simp [pu, emb, ph, LinearMap.funLeft_apply]

theorem ps_emb (m : ℕ) (x : X M.K 0) :
    cd.ps (cd.emb x0 m x).1 = cd.B m (ql cd.μ' x.1) - cd.h0 x0 m := by
  funext i
  simp [ps, emb, ph, h0, LinearMap.funLeft_apply]

theorem zeta_emb (hdec : ∀ z, ql cd.κ (ql cd.μ z) + ql cd.κ' (ql cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : cd.zeta x0 m (cd.emb x0 m x) = x.1 := by
  rw [zeta, pu_emb_eq_ql_sub_ql, zeta0, map_sub]
  conv_rhs => rw [← hdec x.1]
  show _ + (_ + ql cd.κ' (ql cd.μ' x.1)) = _
  abel

theorem linearLink_embedding (m : ℕ) (x : X M.K 0) : cd.hlin m (cd.emb x0 m x) = cd.h0 x0 m := by
  rw [hlin_eq_B_sub_ps, ps_emb]
  show cd.B m (ql cd.μ' x.1) - _ = _
  abel

theorem zeta_eq_zfl_add_of_hlin_eq (m : ℕ) (y : X cd.ChartFrameIndexCard cd.ℓ) (hh : cd.hlin m y = cd.h0 x0 m) :
    cd.zeta x0 m y = cd.chartAffineMap x0 m y.1 + ql cd.κ' (y.2 - cd.ρ m (cd.B m y.2)) := by
  rw [chartAffineMap, zeta, ← hh, hlin_eq_B_sub_ps]
  simp only [map_sub]
  abel

theorem exists_zfl_emb_eq (hdec : ∀ z, ql cd.κ (ql cd.μ z) + ql cd.κ' (ql cd.μ' z) = z) (m : ℕ)
    (x : X M.K 0) : ∃ E, cd.chartAffineMap x0 m (cd.emb x0 m x).1 = x.1 + ql cd.κ' (E - cd.ρ m (cd.B m E)) := by
  have e1 := cd.zeta_eq_zfl_add_of_hlin_eq x0 m _ (cd.linearLink_embedding x0 m x)
  rw [cd.zeta_emb x0 hdec] at e1
  generalize cd.emb x0 m x = y at e1
  refine ⟨-y.2, ?_⟩
  rw [e1]
  simp only [map_neg, map_sub]
  abel

theorem inF_dOf (hT : Tendsto cd.T Hy atTop) (S : Seq cd.ChartFrameIndexCard cd.ℓ) (e : M.ι) :
    InF cd.T S (fun m y => cd.dOf x0 m y e) :=
  inF_add' F1a_holds hT (inF_const' F1c_holds F1e_holds hT _)
    (inF_smul' F1c_holds hT _ (inF_coord' F1e_holds hT _))

theorem inF_zfl (hT : Tendsto cd.T Hy atTop) (S : Seq cd.ChartFrameIndexCard cd.ℓ) (j : Fin M.K) :
    InF cd.T S (fun m y => cd.chartAffineMap x0 m y.1 j) := by
  refine inF_congr' (inF_affine hT (fun m => (cd.zeta0 x0 m + ql cd.κ' (cd.ρ m (cd.h0 x0 m))) j)
    (fun m => (LinearMap.proj j).comp
      ((ql cd.κ).comp cd.pu + ((ql cd.κ').comp (cd.ρ m)).comp cd.ps))) ?_
  funext m y
  simp only [chartAffineMap, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.proj_apply, Pi.add_apply]

theorem inF_fG_of_totalDegree_le (hT : Tendsto cd.T Hy atTop) (S : Seq cd.ChartFrameIndexCard cd.ℓ) (δ : ℕ)
    (h : ∀ m l, (cd.Rp m l).totalDegree ≤ δ) (l : L) :
    InF cd.T S (cd.fG x0 (Sum.inr (Sum.inr l))) := by
  refine inF_congr' (inF_mvPolynomial_eval F1a_holds F1b_holds F1c_holds F1e_holds hT
    (fun k m y => Sum.elim (cd.dOf x0 m y) (cd.chartAffineMap x0 m y.1) k) ?_ (fun m => cd.Rp m l) δ
    (fun m => h m l)) rfl
  rintro (e | j)
  · exact cd.inF_dOf x0 hT S e
  · exact cd.inF_zfl x0 hT S j

theorem aff (hT : Tendsto cd.T Hy atTop) : ∃ C : ℝ, ∀ᶠ m in Hy, ∃ (ζ0 : Fin M.K → ℂ)
    (Lz : X cd.ChartFrameIndexCard cd.ℓ →ₗ[ℂ] (Fin M.K → ℂ)), (∀ x, cd.zeta x0 m x = ζ0 + Lz x) ∧
      ∀ x, ‖Lz x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [hT.eventually_ge_atTop ‖LinearMap.toContinuousLinearMap cd.chartLinearPart‖] with m hm
  refine ⟨cd.zeta0 x0 m, cd.chartLinearPart, fun x => by simp [zeta, chartLinearPart], fun x => ?_⟩
  rw [Real.rpow_one]
  exact ((LinearMap.toContinuousLinearMap cd.chartLinearPart).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem rigid (hT1 : ∀ m, 1 ≤ cd.T m)
    (hinj : ∀ u E u' E', ql cd.κ u + ql cd.κ' E = ql cd.κ u' + ql cd.κ' E' → u = u' ∧ E = E')
    (m : ℕ) (y y₀ : X cd.ChartFrameIndexCard cd.ℓ) (hh : cd.hlin m y = cd.hlin m y₀)
    (hg : cd.dOf x0 m y = cd.dOf x0 m y₀) (hz : cd.zeta x0 m y = cd.zeta x0 m y₀) : y = y₀ := by
  have hT0 : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
    have := hT1 m
    exact_mod_cast (show cd.T m ≠ 0 by linarith)
  unfold zeta at hz
  obtain ⟨hu, h2⟩ := hinj _ _ _ _ (add_left_cancel hz)
  refine Prod.ext ?_ h2
  funext q
  obtain ⟨p, rfl⟩ := cd.sx.surjective q
  rcases p with e | i | l
  · have := congrFun hg e
    unfold dOf at this
    exact mul_left_cancel₀ hT0 (add_left_cancel this)
  · exact congrFun hu i
  · rw [cd.hlin_eq_B_sub_ps, cd.hlin_eq_B_sub_ps, h2] at hh
    exact congrFun (sub_right_injective hh) l

theorem hb (m : ℕ) (y y' : X cd.ChartFrameIndexCard cd.ℓ) :
    ‖cd.B m (y.2 - y'.2)‖ ≤ ‖y.1 - y'.1‖ + ‖cd.hlin m y - cd.hlin m y'‖ := by
  have e : cd.B m (y.2 - y'.2) = cd.ps (y.1 - y'.1) + (cd.hlin m y - cd.hlin m y') := by
    rw [cd.hlin_eq_B_sub_ps, cd.hlin_eq_B_sub_ps, map_sub, map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => norm_le_pi_norm (y.1 - y'.1) _

theorem hE (hdual : ∀ u E, ql cd.μ' (ql cd.κ u + ql cd.κ' E) = E) (m : ℕ) (y : X cd.ChartFrameIndexCard cd.ℓ) :
    y.2 = ql cd.μ' (cd.zeta x0 m y) := by
  have := hdual (ql cd.μ (x0 m).1 + cd.pu y.1) y.2
  rw [map_add (ql cd.κ), add_assoc] at this
  exact this.symm

theorem inF_analytic_comp_qe_zeta (hTT : ZilberPinkModular.GL.TT cd.T) (hdec : ∀ z, ql cd.κ (ql cd.μ z) + ql cd.κ' (ql cd.μ' z) = z)
    (S : Seq cd.ChartFrameIndexCard cd.ℓ) (hbase : Base cd.T S) (𝔉 : Set (Fin M.K → ℂ))
    (h𝔉 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im) (hx0F : ∀ᶠ m in Hy, (x0 m).1 ∈ 𝔉) (P : Fin M.K → Prop)
    (h1 : ∀ j, ¬ P j → cd.κ' j = 0)
    (h2 : ∀ j, P j → (∀ᶠ m in Hy, LogSquaredSeq cd.T m < ((x0 m).1 j).im) ∧
      EventuallyForAllInSeq S (fun m y => LogSquaredSeq cd.T m < (cd.zeta x0 m y j).im))
    (φ : (Fin M.K → ℂ) → ℂ) (hφ : ∀ q ∈ closure (qe '' 𝔉), AnalyticAt ℂ φ q) :
    InF cd.T S (fun m y => φ (qe (cd.zeta x0 m y))) := by
  obtain ⟨qs, hqs⟩ : ∃ qs, Tendsto (fun m => qe (x0 m).1) Hy (𝓝 qs) := by
    have hev : ∀ᶠ m in Hy, qe (x0 m).1 ∈ Metric.closedBall (0 : Fin M.K → ℂ) 1 := by
      filter_upwards [hx0F] with m hm
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      show ‖ee ((x0 m).1 j)‖ ≤ 1
      rw [norm_expTwoPiI_eq_exp, Real.exp_le_one_iff]
      have := mul_nonneg Real.pi_pos.le (h𝔉 _ hm j)
      linarith
    obtain ⟨qs, -, hlim⟩ := (isCompact_closedBall (0 : Fin M.K → ℂ) 1).ultrafilter_le_nhds
      (Ultrafilter.map (fun m => qe (x0 m).1) (hyperfilter ℕ))
      (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr hev))
    rw [Ultrafilter.coe_map] at hlim
    exact ⟨qs, hlim⟩
  have hqc : qs ∈ closure (qe '' 𝔉) :=
    mem_closure_of_tendsto hqs (hx0F.mono fun m hm => ⟨_, hm, rfl⟩)
  refine inF_analytic_comp_qe hTT hbase (cd.zeta0 x0) ((ql cd.κ).comp cd.pu) cd.κ' φ qs (hφ qs hqc) P
    (fun j hj => ?_) (fun j hj => ⟨?_, (h2 j hj).2⟩)
  · have hk := h1 j hj
    refine ⟨hk, (tendsto_pi_nhds.1 hqs j).congr fun m => ?_⟩
    have := congrFun (hdec (x0 m).1) j
    rw [Pi.add_apply, coordinate_linear_map_apply cd.κ', hk] at this
    simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at this
    show ee ((x0 m).1 j) = ee (ql cd.κ (ql cd.μ (x0 m).1) j)
    rw [this]
  · refine tendsto_nhds_unique (tendsto_pi_nhds.1 hqs j) ?_
    have hlog : Tendsto (fun m => LogSquaredSeq cd.T m) Hy atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (Real.tendsto_log_atTop.comp hTT.1)
    refine squeeze_zero_norm' ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlog)
    filter_upwards [(h2 j hj).1] with m h3
    show ‖ee ((x0 m).1 j)‖ ≤ Real.exp (-LogSquaredSeq cd.T m)
    rw [norm_expTwoPiI_eq_exp, Real.exp_le_exp]
    nlinarith [Lg_nonneg_seq cd.T m, Real.pi_gt_three]

end ChartFrameData

theorem loc_cell {K : ℕ} {T : ℕ → ℝ} (hT1 : ∀ m, 1 ≤ T m) {S : Seq K 0} {c : ℝ}
    (hre : EventuallyForAllInSeq S (fun _ x => ∀ j, |(x.1 j).re| ≤ c)) (μ : Fin K → ℚ) (hμ : μ ∈ ZilberPinkModular.GL.Loc T S)
    (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, ∀ᶠ m in Hy, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖∑ j, ((μ j : ℚ) : ℂ) * x.1 j - c0‖ ≤ C * T m ^ η := by
  have hTη : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (hT1 m) hη.le
  have hL : μ ∈ ZilberPinkModular.GL.locSet T S := hμ
  obtain ⟨C, hC⟩ := hL η hη
  refine ⟨(∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|, ?_⟩
  filter_upwards [hC, hre] with m hc hr
  obtain ⟨c0, hc0⟩ := hc
  refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
  set w : ℂ := ∑ j, ((μ j : ℚ) : ℂ) * x.1 j with hw
  have hre : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re := by
    simp [hw, Complex.re_sum, Complex.mul_re]
  have him : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).im - c0 := by
    simp [hw, Complex.im_sum, Complex.mul_im]
  have h1 : |∑ j, ((μ j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hr x hx j).trans (le_abs_self c)) (abs_nonneg _)
  have h2 := hc0 x hx
  have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [hTη m])
  calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
        |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C| * T m ^ η := by
        rw [hre, him]
        exact add_le_add h1 (h2.trans h3)
    _ ≤ ((∑ j, |((μ j : ℚ) : ℝ)| * |c|) + |C|) * T m ^ η := by
        have := hTη m
        have hB : 0 ≤ ∑ j, |((μ j : ℚ) : ℝ)| * |c| := Finset.sum_nonneg fun _ _ => by positivity
        nlinarith

theorem deep_part {K : ℕ} {T : ℕ → ℝ} (hT : ZilberPinkModular.GL.TT T) {S : Seq K 0} (hBig : Big T S)
    (hMax : ZilberPinkModular.GL.HasStableLocalForms T S) (him : EventuallyForAllInSeq S (fun _ x => ∀ j, 0 ≤ (x.1 j).im)) :
    ∃ S' : Seq K 0, IsSubsequenceOfSets S' S ∧ Big T S' ∧ ∀ j : Fin K,
      (Pi.single j (1 : ℚ) : Fin K → ℚ) ∉ ZilberPinkModular.GL.Loc T S →
        EventuallyForAllInSeq S' (fun m x => LogSquaredSeq T m < (x.1 j).im) := by
  classical
  let pat : ℕ → X K 0 → Fin K → Bool := fun m x j => decide (LogSquaredSeq T m < (x.1 j).im)
  obtain ⟨P, S', hs, hb, hsF⟩ := ZilberPinkModular.F.PigeonholeHelpers.pigeonholeFinite_holds (X K 0) T hT.1 S (Fin K → Bool)
    (fun P m => (S m).filter (fun x => pat m x = P)) hBig
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, pat m x = P := fun m x hx => (Finset.mem_filter.mp (hsF m hx)).2
  refine ⟨S', hs, hb, fun j hj => ?_⟩
  have hP : P j = true := by
    by_contra h2
    apply hj
    rw [← hMax S' hs hb]
    show _ ∈ ZilberPinkModular.GL.locSet T S'
    intro η hη
    refine ⟨4 / η ^ 2, ?_⟩
    filter_upwards [him] with m hm
    refine ⟨0, fun y hy => ?_⟩
    have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin K → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
        (y.1 j).im := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb'
        simp [Pi.single_eq_of_ne hb']
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
    rw [← hpat m y hy] at h2
    have h3 : (y.1 j).im ≤ LogSquaredSeq T m := by simpa [pat] using h2
    rw [hsum, sub_zero, abs_of_nonneg (hm y (hs m hy) j)]
    exact h3.trans (log_sq_le' η hη (T m) (hT.2 m))
  refine Filter.Eventually.of_forall fun m x hx => ?_
  rw [← hpat m x hx] at hP
  simpa [pat] using hP

def Links {K : ℕ} {ι L : Type} (T : ℕ → ℝ) (S : Seq K 0) (Rp : ℕ → L → MvPolynomial (ι ⊕ Fin K) ℂ)
    (Q : Prop) : Prop :=
  ∀ (s' ℓ : ℕ) (μ : Fin s' → Fin K → ℚ) (μ' : Fin ℓ → Fin K → ℚ) (κ : Fin K → Fin s' → ℚ)
    (κ' : Fin K → Fin ℓ → ℚ), (∀ z, ql κ (ql μ z) + ql κ' (ql μ' z) = z) →
    (∃ C : ℝ, ∀ᶠ m in Hy, ∃ c0, ∀ x ∈ S m, ‖ql μ x.1 - c0‖ ≤ C * T m) →
    ∃ (r : ℕ) (B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)) (ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)),
      r ≤ ℓ ∧ (∀ᶠ m in Hy, ∃ c0, ∀ x ∈ S m, ‖B m (ql μ' x.1) - c0‖ ≤ 1) ∧
      (∀ᶠ m in Hy, ∀ d ζ E, Rel (Rp m) d ζ → Rel (Rp m) d (ζ + ql κ' (E - ρ m (B m E)))) ∧
      (Q → r = ℓ → ∃ C : ℝ, ∀ᶠ m in Hy, ∀ E, ‖E‖ ≤ T m ^ C * ‖B m E‖)

theorem frame_core (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M) (hTT : ZilberPinkModular.GL.TT T)
    (hBig : Big T S) (hMax : ZilberPinkModular.GL.HasStableLocalForms T S) {α β L : Type} [Fintype α] [Fintype β] [Fintype L]
    (F : α → (Fin M.K → ℂ) → ℂ) (a : ℕ → β → α → ℂ) (𝔉 : Set (Fin M.K → ℂ)) (c : ℝ)
    (Rp : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ) (δR : ℕ)
    (h𝔉 : ∀ ζ ∈ 𝔉, ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c)
    (hF : ∀ q ∈ closure (qe '' 𝔉), ∀ i, AnalyticAt ℂ (F i) q)
    (hRdeg : ∀ m l, (Rp m l).totalDegree ≤ δR)
    (hRl : ∀ m d ζ, M.Rl m d ζ ↔ ExponentialLinearRelations F (a m) ζ ∧ Rel (Rp m) d ζ)
    (hS : EventuallyForAllInSeq S (fun m x => x.1 ∈ 𝔉 ∧ M.Rl m (cZ (g m x)) x.1 ∧ ∀ e, |((g m x e : ℤ) : ℝ)| ≤ T m))
    (Q : Prop) (hlink : Links T S Rp Q)
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ) (hdeg : ∀ e m, (Pm e m).totalDegree ≤ δ)
    (hPm : ∀ e, EventuallyForAllInSeq S (fun m x => MvPolynomial.eval (cZ (g m x)) (Pm e m) = 0)) :
    ∃ (S' : Seq M.K 0) (Fr : Frm M), IsSubsequenceOfSets S' S ∧ Big T S' ∧
      D.WeakFrameProperties Fr T S' g (ZilberPinkModular.GL.Loc T S) Pm ∧
      (Q → Fr.ℓ1 = Fr.ℓ → ∃ C : ℝ, ∀ᶠ m in Hy, ∀ x x' : X Fr.Nt Fr.ℓ,
        ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖Fr.h m x - Fr.h m x'‖)) := by
  classical
  obtain ⟨s', ℓ, μ, μ', κ, κ', hsl, hli, hsp, hdec0, hkap, hcomp, hinjB⟩ :=
    ZilberPinkModular.GL.G3Cells.subspaceBasisComplement_holds M.K (ZilberPinkModular.GL.Loc T S)
  have hT1 : ∀ m, 1 ≤ T m := hTT.2
  have hTt : Tendsto T Hy atTop := hTT.1
  have hμ : ∀ i, μ i ∈ ZilberPinkModular.GL.Loc T S := fun i => hsp ▸ Submodule.subset_span ⟨i, rfl⟩
  have hdec : ∀ z, ql κ (ql μ z) + ql κ' (ql μ' z) = z := fun z =>
    funext fun j => coordinate_decomposition_complex μ μ' κ κ' hdec0 z j
  have hinj : ∀ u E u' E', ql κ u + ql κ' E = ql κ u' + ql κ' E' → u = u' ∧ E = E' := by
    intro u E u' E' h
    have := @hinjB 0 (u, E) (u', E') (by
      funext j
      have := congrFun h j
      simpa [coordinate_linear_map_apply] using this)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hdual : ∀ u E, ql μ' (ql κ u + ql κ' E) = E := fun u E => (hinj _ _ _ _ (hdec _)).2
  have hre : EventuallyForAllInSeq S (fun _ x => ∀ j, |(x.1 j).re| ≤ c) :=
    on_mono hS fun m x h j => (h𝔉 _ h.1 j).2
  obtain ⟨r, B, ρ, hr, hBb, hinv, hQ⟩ := hlink s' ℓ μ μ' κ κ' hdec (by
    choose C hC using fun i => loc_cell hT1 hre (μ i) (hμ i) 1 one_pos
    refine ⟨∑ i, |C i|, ?_⟩
    filter_upwards [Filter.eventually_all.2 hC] with m hm
    choose c0 hc0 using hm
    have hT0 : 0 ≤ T m := by linarith [hT1 m]
    refine ⟨c0, fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
    refine (hc0 i x hx).trans ?_
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) hT0)
  obtain ⟨S1, hs1, hb1, hLg⟩ := deep_part hTT hBig hMax (on_mono hS fun m x h j => (h𝔉 _ h.1 j).1)
  let cd : ChartFrameData M β L := ⟨T, g, fun m k ζ => ∑ i, a m k i * F i (qe ζ), Rp, s', ℓ, r, μ, μ', κ, κ', B, ρ, Pm⟩
  obtain ⟨S', x0, η', hsub1, hbig', hη', hx0, hcb⟩ := ZilberPinkModular.GL.G3Cells.G3cell_holds
    ZilberPinkModular.F.PigeonholeHelpers.pigeonholeFinite_holds ZilberPinkModular.F.PigeonholeHelpers.pigeonholeCover_holds (X M.K 0) T hTT S1 cd.ChartFrameIndexCard
    (fun q => cd.ph (cd.sx.symm q)) (by
      intro q η hη
      have hTη : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (hT1 m) hη.le
      generalize cd.sx.symm q = p
      rcases p with e | i | l
      · refine ⟨1, ?_⟩
        filter_upwards [hS] with m hm
        refine ⟨0, fun x hx => ?_⟩
        have hb := (hm x (hs1 m hx)).2.2 e
        have hTp : 0 < T m := by linarith [hT1 m]
        show ‖((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ) - 0‖ ≤ _
        rw [sub_zero, one_mul, norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hTp]
        exact ((div_le_one hTp).2 hb).trans (hTη m)
      · obtain ⟨C, hC⟩ := loc_cell hT1 hre (μ i) (hμ i) η hη
        exact ⟨C, hC.mono fun m ⟨c0, h⟩ => ⟨c0, fun x hx => h x (hs1 m hx)⟩⟩
      · refine ⟨1, hBb.mono fun m ⟨c0, h⟩ => ⟨c0 l, fun x hx => ?_⟩⟩
        rw [one_mul]
        exact ((norm_le_pi_norm (B m (ql μ' x.1) - c0) l).trans (h x (hs1 m hx))).trans (hTη m))
    hb1
  have hsub : IsSubsequenceOfSets S' S := fun m => (hsub1 m).trans (hs1 m)
  have hS' := on_sub hS hsub
  have memSx : ∀ {m : ℕ} {y : X cd.ChartFrameIndexCard cd.ℓ}, y ∈ (cd.Fr x0).ModelFrameCoordinatePoints S' m ↔ ∃ x ∈ S' m, cd.emb x0 m x = y :=
    fun {m y} => ZilberPinkModular.MixedModularTorusCount.DescUses.mem_frame_image_iff (Fr := cd.Fr x0)
  have onSx : ∀ {P : ℕ → X cd.ChartFrameIndexCard cd.ℓ → Prop}, EventuallyForAllInSeq S' (fun m x => P m (cd.emb x0 m x)) →
      EventuallyForAllInSeq ((cd.Fr x0).ModelFrameCoordinatePoints S') P := fun h => h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := memSx.1 hy
    exact hm x hx
  have hbase : Base T ((cd.Fr x0).ModelFrameCoordinatePoints S') := by
    refine ⟨η', hη', onSx ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [hT1 m]) _)).2
      fun q => hm q x hx
  have hx0F : ∀ᶠ m in Hy, (x0 m).1 ∈ 𝔉 := by
    filter_upwards [hx0, hS'] with m h1 h2 using (h2 _ h1).1
  have aF : ∀ G, InF T ((cd.Fr x0).ModelFrameCoordinatePoints S') (cd.fG x0 G) := by
    rintro (e | k | l)
    · exact inF_mvPolynomial_eval F1a_holds F1b_holds F1c_holds F1e_holds hTt _ (cd.inF_dOf x0 hTt _) (Pm e) δ
        (hdeg e)
    · refine inF_sum' F1a_holds F1c_holds F1e_holds hTt Finset.univ
        (fun i m y => a m k i * F i (qe (cd.zeta x0 m y)))
        fun i _ => inF_smul' F1c_holds hTt (fun m => a m k i) ?_
      refine cd.inF_analytic_comp_qe_zeta x0 hTT hdec _ hbase 𝔉 (fun ζ h j => (h𝔉 ζ h j).1) hx0F
        (fun j => (Pi.single j (1 : ℚ) : Fin M.K → ℚ) ∉ ZilberPinkModular.GL.Loc T S)
        (fun j hj => (hkap j).1 (not_not.1 hj)) (fun j hj => ⟨?_, onSx ?_⟩) (F i)
        (fun q hq => hF q hq i)
      · filter_upwards [hx0, hLg j hj] with m h1 h2 using h2 _ (hsub1 m h1)
      · filter_upwards [hLg j hj] with m hm x hx
        rw [cd.zeta_emb x0 hdec]
        exact hm x (hsub1 m hx)
    · exact cd.inF_fG_of_totalDegree_le x0 hTt _ δR hRdeg l
  have zF : ∀ G, EventuallyForAllInSeq S' (fun m x => cd.fG x0 G m (cd.emb x0 m x) = 0) := by
    intro G
    filter_upwards [hS', Filter.eventually_all.2 hPm, hinv] with m h1 h2 h3 x hx
    have h4 := (hRl _ _ _).1 (h1 x hx).2.1
    rcases G with e | i | l
    · show MvPolynomial.eval (cd.dOf x0 m _) _ = 0
      rw [cd.dOf_emb x0 hT1]
      exact h2 e x (hsub m hx)
    · show cd.G m i (cd.zeta x0 m _) = 0
      rw [cd.zeta_emb x0 hdec]
      exact h4.1 i
    · show MvPolynomial.eval (Sum.elim (cd.dOf x0 m _) (cd.chartAffineMap x0 m _)) (Rp m l) = 0
      obtain ⟨E, e2⟩ := cd.exists_zfl_emb_eq x0 hdec m x
      rw [cd.dOf_emb x0 hT1, e2]
      exact h3 _ _ _ h4.2 l
  have hfG : ∀ {m : ℕ} {y : X cd.ChartFrameIndexCard cd.ℓ}, (∀ i, (cd.Fr x0).f i m y = 0) →
      ∀ G, cd.fG x0 G m y = 0 := by
    intro m y hf G
    have := hf (Fintype.equivFin (M.ι ⊕ β ⊕ L) G)
    simpa [ChartFrameData.Fr] using this
  refine ⟨S', cd.Fr x0, hsub, hbig', ?_, ?_⟩
  · exact {
      inj := fun m x _ x' _ h => by
        have h' : cd.emb x0 m x = cd.emb x0 m x' := h
        have h1 : x.1 = x'.1 := by
          rw [← cd.zeta_emb x0 hdec m x, ← cd.zeta_emb x0 hdec m x', h']
        exact Prod.ext h1 (Subsingleton.elim _ _)
      base := hbase
      gen_inF := fun q => aF _
      gen_zero := fun q => onSx (zF _)
      gen_poly := fun e => ⟨Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e), fun m x => by
        show cd.fG x0 ((Fintype.equivFin (M.ι ⊕ β ⊕ L)).symm
          (Fintype.equivFin (M.ι ⊕ β ⊕ L) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      g_at := fun m x _ => cd.dOf_emb x0 hT1 m x
      z_at := fun m x _ => cd.zeta_emb x0 hdec m x
      indexMap_injective := fun e e' h => Sum.inl_injective (cd.sx.injective h)
      g_aff := fun m x e => rfl
      zeta_aff := cd.aff x0 hTt
      E_eq := fun m x => cd.hE x0 hdual m x
      ell_eq := by
        show ℓ + Module.finrank ℚ (ZilberPinkModular.GL.Loc T S) = M.K
        rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      Mp_indep := fun κ0 hκ hm => hκ (hcomp κ0 hm)
      ℓ1_le := hr
      h_const := Filter.Eventually.of_forall fun m y hy y' hy' => by
        obtain ⟨x, -, rfl⟩ := memSx.1 hy
        obtain ⟨x', -, rfl⟩ := memSx.1 hy'
        exact (cd.linearLink_embedding x0 m x).trans (cd.linearLink_embedding x0 m x').symm
      encode := by
        filter_upwards [hinv] with m h3 y0 hy0
        obtain ⟨x, -, rfl⟩ := memSx.1 hy0
        refine Filter.Eventually.of_forall fun y hf hh => ?_
        have hh' : cd.hlin m y = cd.h0 x0 m := hh.trans (cd.linearLink_embedding x0 m x)
        refine (hRl _ _ _).2 ⟨fun i => hfG hf (Sum.inr (Sum.inl i)), ?_⟩
        show Rel (Rp m) (cd.dOf x0 m y) (cd.zeta x0 m y)
        rw [cd.zeta_eq_zfl_add_of_hlin_eq x0 m y hh']
        exact h3 _ _ _ fun l => hfG hf (Sum.inr (Sum.inr l))
      rigid := Filter.Eventually.of_forall fun m y₀ _ =>
        Filter.Eventually.of_forall fun y _ hh hg hz => cd.rigid x0 hT1 hinj m y y₀ hh hg hz }
  · intro hq hl
    obtain ⟨C, hC⟩ := hQ hq hl
    refine ⟨C, hC.mono fun m hm y y' => (hm _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (cd.hb m y y') (Real.rpow_nonneg (by linarith [hT1 m]) _)

end

end SiegelZilberPink.Count.SiegelChartFrame
