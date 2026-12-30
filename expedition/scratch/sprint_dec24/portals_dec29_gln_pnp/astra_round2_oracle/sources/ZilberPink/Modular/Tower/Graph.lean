import ZilberPink.Modular.Tower.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.F

namespace Graph

noncomputable section

open Filter Topology
open scoped ContDiff

theorem analyticAt_arg {N ℓ : ℕ} (π : Par ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (fun y' : X N ℓ => π.arg m y') y := by
  unfold Par.arg Par.nu ee
  have hcoord : ∀ i : Fin ℓ, AnalyticAt ℂ (fun y' : X N ℓ => y'.2 i) y := fun i =>
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℂ (Fin N → ℂ) (Fin ℓ → ℂ))).analyticAt y
  refine analyticAt_const.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_fst)
  refine analyticAt_const.mul (AnalyticAt.cexp' (analyticAt_const.mul ?_))
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hcoord i)

theorem differentiableAt_arg {N ℓ : ℕ} (π : Par ℓ) (m : ℕ) (y : X N ℓ) :
    DifferentiableAt ℂ (fun y' : X N ℓ => π.arg m y') y :=
  (analyticAt_arg π m y).differentiableAt

def xi {N ℓ : ℕ} (π : Par ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (w : π.W N) : ℂ :=
  fderiv ℂ Q w ((0 : Fin π.r → ℂ),
    (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1)

theorem hasDerivAt_arg_line {N ℓ : ℕ} (π : Par ℓ) (m : ℕ) (y v : X N ℓ) :
    HasDerivAt (fun u : ℂ => π.arg m (y + u • v))
      (((0 : Fin π.r → ℂ), (fun j => π.nu m y.2 j *
        (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1) : π.W N) 0 := by
  show HasDerivAt (fun u : ℂ => (π.lam m, π.nu m (y + u • v).2, (y + u • v).1)) _ 0
  refine (hasDerivAt_const (0 : ℂ) (π.lam m)).prodMk (HasDerivAt.prodMk ?_ ?_)
  · rw [hasDerivAt_pi]
    intro j
    have hlin : ∀ u : ℂ, π.nu m (y + u • v).2 j =
        π.c m j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l)
          + u * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)) := by
      intro u
      simp only [Par.nu, ee, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 2
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h := ((((hasDerivAt_id (0 : ℂ)).mul_const
      (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)).const_add
      (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l))).cexp).const_mul
      (π.c m j)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall hlin)
    simp [Par.nu, ee]
    ring
  · simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v.1).const_add y.1

theorem fderiv_comp_arg_eq_xi {N ℓ : ℕ} (π : Par ℓ) (m : ℕ) (Q : π.W N → ℂ) (y v : X N ℓ)
    (hQ : DifferentiableAt ℂ Q (π.arg m y)) :
    fderiv ℂ (fun y' => Q (π.arg m y')) y v = xi π Q v (π.arg m y) := by
  have hd : DifferentiableAt ℂ (fun y' => Q (π.arg m y')) y :=
    hQ.comp y (differentiableAt_arg π m y)
  have hline : HasDerivAt (fun u : ℂ => y + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have h2 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_arg_line π m y v) (by simp)
  exact h1.unique h2

theorem xi_snd_zero {N ℓ : ℕ} (π : Par ℓ) (Q : π.W N → ℂ) (v1 : Fin N → ℂ) (w : π.W N) :
    xi π Q (v1, 0) w = fderiv ℂ Q w (0, 0, v1) := by
  unfold xi
  congr 1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rfl

theorem analyticAt_xi {N ℓ : ℕ} (π : Par ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (hQ : AnalyticAt ℂ Q 0) :
    AnalyticAt ℂ (xi π Q v) 0 := by
  have h1 : AnalyticAt ℂ (fderiv ℂ Q) 0 := hQ.fderiv
  have h2 : AnalyticAt ℂ (fun w : π.W N => ((0 : Fin π.r → ℂ),
      (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1)) 0 := by
    refine analyticAt_const.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_const)
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin π.p => ℂ) j).comp
      ((ContinuousLinearMap.fst ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin π.r → ℂ) ((Fin π.p → ℂ) × (Fin N → ℂ))))).analyticAt _).mul
        analyticAt_const
  have h3 := (ContinuousLinearMap.id ℂ (π.W N →L[ℂ] ℂ)).analyticAt_bilinear
    (fderiv ℂ Q 0, ((0 : Fin π.r → ℂ),
      (fun j => (0 : π.W N).2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1))
  exact AnalyticAt.comp (f := fun w : π.W N => (fderiv ℂ Q w, ((0 : Fin π.r → ℂ),
      (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1))) h3 (h1.prod h2)

theorem on_arg_mem {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T Hy atTop) (S : Seq N ℓ) (π : Par ℓ)
    (hB : Base T S) (hA : Adm T π S) {U : Set (π.W N)} (hU : U ∈ 𝓝 (0 : π.W N)) :
    EventuallyForAllInSeq S (fun m x => π.arg m x ∈ U) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨η, hη, hBη⟩ := hB
  have hT1 : Tendsto (fun m => T m ^ (-η)) Hy (𝓝 0) := (tendsto_rpow_neg_atTop hη).comp hT
  have hT2 : Tendsto (fun m => T m ^ (-(1 : ℝ))) Hy (𝓝 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp hT
  filter_upwards [hBη, hA 1, π.lam_tendsto (Metric.ball_mem_nhds 0 hε), hT1 (Iio_mem_nhds hε),
    hT2 (Iio_mem_nhds hε)] with m hm1 hm2 hm3 hm4 hm5 x hx
  have h3 : ‖π.lam m‖ < ε := by simpa using hm3
  have h4 : T m ^ (-η) < ε := hm4
  have h5 : T m ^ (-(1 : ℝ)) < ε := hm5
  apply hball
  rw [mem_ball_zero_iff]
  simp only [Par.arg, Prod.norm_def]
  exact max_lt h3 (max_lt ((hm2 x hx).trans_lt h5) ((hm1 x hx).trans_lt h4))

theorem fderiv_dep_zero {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j k : ℕ) (hkj : k < j)
    (Q : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (hdep : ∀ᶠ w' in 𝓝 w, Q w' = Q (w'.1, w'.2.1, A.symm (zeroInitialCoords j (A w'.2.2))))
    (hQ : DifferentiableAt ℂ Q w) :
    fderiv ℂ Q w (0, 0, A.symm (ej N k)) = 0 := by
  set v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) := (0, 0, A.symm (ej N k)) with hv
  have hline : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have h1 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hkey : ∀ u : ℂ, zeroInitialCoords j (A (w + u • v).2.2) = zeroInitialCoords j (A w.2.2) := by
    intro u
    funext i
    simp only [zeroInitialCoords, hv, Prod.snd_add, Prod.smul_snd, map_add, map_smul,
      LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, ej, smul_eq_mul]
    split_ifs with h1 h2 <;> first | rfl | omega | simp
  have hc : Tendsto (fun u : ℂ => w + u • v) (𝓝 0) (𝓝 w) := by
    simpa using hline.continuousAt.tendsto
  have hev : (fun u : ℂ => Q (w + u • v)) =ᶠ[𝓝 0] fun _ => Q w := by
    filter_upwards [hc.eventually hdep] with u hu
    rw [hu, hkey u, hdep.self_of_nhds]
    simp [hv]
  have h2 : HasDerivAt (fun u : ℂ => Q (w + u • v)) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (Q w)).congr_of_eventuallyEq hev
  exact h1.unique h2

theorem jac_eq_prod {N ℓ s : ℕ} (π : Par ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hd : ∀ j, DifferentiableAt ℂ (P j) (π.arg m x))
    (hdep : ∀ j : Fin s, ∀ᶠ w' in 𝓝 (π.arg m x),
      P j w' = P j (w'.1, w'.2.1, A.symm (zeroInitialCoords (j : ℕ) (A w'.2.2)))) :
    Jac π A P m x = ∏ j, fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (ej N j)) := by
  have hent : ∀ j k : Fin s, fderiv ℂ (RelationAtPoint π P m j) x (coordinateDirection A k) =
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (ej N k)) := by
    intro j k
    rw [show RelationAtPoint π P m j = fun y => P j (π.arg m y) from rfl, fderiv_comp_arg_eq_xi π m (P j) x _ (hd j)]
    exact xi_snd_zero π (P j) _ _
  unfold Jac
  rw [Matrix.det_of_isUpperTriangular]
  · simp only [Matrix.of_apply, hent]
  · intro j k hkj
    simp only [Matrix.of_apply, hent]
    exact fderiv_dep_zero A j k (by simpa using hkj) (P j) _ (hdep j) (hd j)

def baseCoordinatesLinearMap {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) :
    X N ℓ →ₗ[ℂ] (BaseCoordinateIndex N s ℓ → ℂ) where
  toFun := baseCoordinates A s
  map_add' z z' := by funext i; cases i <;> simp [baseCoordinates]
  map_smul' c z := by funext i; cases i <;> simp [baseCoordinates]

theorem baseCoordinatesLinearMap_apply {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) :
    baseCoordinatesLinearMap A s z = baseCoordinates A s z := rfl

theorem baseCoordinates_sub {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z z' : X N ℓ) :
    baseCoordinates A s (z - z') = baseCoordinates A s z - baseCoordinates A s z' :=
  map_sub (baseCoordinatesLinearMap A s) z z'

theorem baseCoordinates_baseDirection {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : BaseCoordinateIndex N s ℓ) :
    baseCoordinates A s (dirB A s i) = Pi.single i 1 := by
  funext i'
  cases i with
  | inl k =>
    cases i' with
    | inl k' =>
      simp only [baseCoordinates, dirB, Sum.elim_inl, LinearEquiv.apply_symm_apply, ej, Pi.single_apply,
        Sum.inl.injEq]
      by_cases hk : k' = k
      · subst hk; simp
      · rw [if_neg hk, if_neg]
        intro h
        apply hk
        ext
        omega
    | inr l => simp [baseCoordinates, dirB]
  | inr l =>
    cases i' with
    | inl k' => simp [baseCoordinates, dirB]
    | inr l' => simp [baseCoordinates, dirB, ej, Pi.single_apply, Fin.ext_iff]

theorem decomp {N ℓ s : ℕ} (hs : s ≤ N) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (d : X N ℓ)
    (hd : baseCoordinates A s d = 0) : ∃ c : Fin s → ℂ, d = ∑ k : Fin s, c k • coordinateDirection (ℓ := ℓ) A k := by
  have h2 : d.2 = 0 := by funext l; exact congrFun hd (Sum.inr l)
  have h1 : ∀ i : Fin N, s ≤ (i : ℕ) → A d.1 i = 0 := by
    intro i hi
    have := congrFun hd (Sum.inl ⟨i - s, by omega⟩)
    simp only [baseCoordinates, Sum.elim_inl, Pi.zero_apply] at this
    convert this using 2
    ext
    simp only
    omega
  refine ⟨fun k => A d.1 ⟨k, by omega⟩, ?_⟩
  ext1
  · apply A.injective
    simp only [Prod.fst_sum, Prod.smul_fst, coordinateDirection, map_sum, map_smul, LinearEquiv.apply_symm_apply]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, ej, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hi : (i : ℕ) < s
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro k _ hk
        rw [if_neg]
        intro h
        exact hk (Fin.ext h.symm)
      · simp
    · rw [h1 i (by omega), Finset.sum_eq_zero]
      intro k _
      rw [if_neg]
      have := k.isLt
      omega
  · simp [h2, coordinateDirection, Prod.snd_sum]

theorem det_aux {V : Type} [AddCommGroup V] [Module ℂ V] {s : ℕ} (h : V →ₗ[ℂ] ℂ)
    (L : Fin s → V →ₗ[ℂ] ℂ) (u : Fin s → V) (v0 w : V) (c : Fin s → ℂ)
    (hv : v0 = w - ∑ k, c k • u k) (hw : ∀ j, L j w = 0) :
    (Matrix.of fun a b : Option (Fin s) =>
      a.elim (h (b.elim v0 u)) fun j => L j (b.elim v0 u)).det =
      h w * (Matrix.of fun j k : Fin s => L j (u k)).det := by
  classical
  let M₀ : Matrix (Option (Fin s)) (Option (Fin s)) ℂ :=
    Matrix.of fun a b => a.elim (h (b.elim w u)) fun j => L j (b.elim w u)
  let B : Matrix (Option (Fin s)) (Option (Fin s)) ℂ :=
    Matrix.of fun b' b => b.elim (b'.elim 1 fun k => -c k) fun k => if b' = some k then 1 else 0
  have hM : (Matrix.of fun a b : Option (Fin s) =>
      a.elim (h (b.elim v0 u)) fun j => L j (b.elim v0 u)) = M₀ * B := by
    ext a b
    simp only [Matrix.mul_apply, M₀, B, Matrix.of_apply, Fintype.sum_option]
    cases a <;> cases b <;>
      simp [hv, map_sum, map_smul, Finset.sum_neg_distrib, mul_comm, sub_eq_add_neg]
  have hB : B.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) B, Matrix.det_succ_row_zero,
      Fin.sum_univ_succ]
    have hsub : ((B.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix Fin.succ
        (Fin.succAbove 0)) = 1 := by
      ext i j
      simp [B, Matrix.one_apply]
    rw [hsub]
    simp [B]
  have hM₀ : M₀.det = h w * (Matrix.of fun j k : Fin s => L j (u k)).det := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) M₀, Matrix.det_succ_column_zero,
      Fin.sum_univ_succ]
    have hsub : ((M₀.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix (Fin.succAbove 0)
        Fin.succ) = Matrix.of fun j k : Fin s => L j (u k) := by
      ext i j
      simp [M₀]
    rw [hsub]
    simp [M₀, hw]
  rw [hM, Matrix.det_mul, hB, mul_one, hM₀]

theorem graph_at {N ℓ s : ℕ} (π : Par ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (hs : s ≤ N) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) (hZ : ∀ j, P j (π.arg m x) = 0)
    (hJ : Jac π A P m x ≠ 0) :
    ∃ Ψ : (BaseCoordinateIndex N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ TowerCommonZeros π P m ∧ baseCoordinates A s (Ψ y) = baseCoordinates A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : BaseCoordinateIndex N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * Jac π A P m (Ψ y) =
            JacobianDeterminantOperator π A P h m i (Ψ y) := by
  classical
  have hPX : ∀ j, AnalyticAt ℂ (RelationAtPoint π P m j) x := fun j => (hP j).comp (analyticAt_arg π m x)
  let bC : X N ℓ →L[ℂ] (BaseCoordinateIndex N s ℓ → ℂ) := LinearMap.toContinuousLinearMap (baseCoordinatesLinearMap A s)
  have hbC : ∀ z, bC z = baseCoordinates A s z := fun z => rfl
  let F : X N ℓ → (Fin s → ℂ) × (BaseCoordinateIndex N s ℓ → ℂ) := fun z => (fun j => RelationAtPoint π P m j z, bC z)
  have hFdef : ∀ z, F z = (fun j => RelationAtPoint π P m j z, baseCoordinates A s z) := fun z => rfl
  have hFa : AnalyticAt ℂ F x := (AnalyticAt.pi hPX).prod (bC.analyticAt x)
  let F' : X N ℓ →L[ℂ] (Fin s → ℂ) × (BaseCoordinateIndex N s ℓ → ℂ) :=
    (ContinuousLinearMap.pi fun j => fderiv ℂ (RelationAtPoint π P m j) x).prod bC
  have hF' : HasFDerivAt F F' x :=
    (hasFDerivAt_pi.2 fun j => (hPX j).differentiableAt.hasFDerivAt).prodMk bC.hasFDerivAt
  have hMat : ∀ v : X N ℓ, baseCoordinates A s v = 0 → (∀ j, fderiv ℂ (RelationAtPoint π P m j) x v = 0) → v = 0 := by
    intro v hb hj
    obtain ⟨c, hd⟩ := decomp hs A v hb
    have hmv : Matrix.mulVec (Matrix.of fun j k : Fin s => fderiv ℂ (RelationAtPoint π P m j) x (coordinateDirection A k)) c = 0 := by
      funext j
      have := hj j
      rw [hd] at this
      simp only [map_sum, map_smul, smul_eq_mul] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hc0 := Matrix.eq_zero_of_mulVec_eq_zero hJ hmv
    rw [hd, hc0]
    simp
  have hinj : Function.Injective (F' : X N ℓ →ₗ[ℂ] (Fin s → ℂ) × (BaseCoordinateIndex N s ℓ → ℂ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    simp only [ContinuousLinearMap.coe_coe, F', ContinuousLinearMap.prod_apply,
      Prod.mk_eq_zero] at hv
    exact hMat v hv.2 fun j => congrFun hv.1 j
  have hdim : Module.finrank ℂ (X N ℓ) =
      Module.finrank ℂ ((Fin s → ℂ) × (BaseCoordinateIndex N s ℓ → ℂ)) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_sum]
    omega
  let e : X N ℓ ≃L[ℂ] (Fin s → ℂ) × (BaseCoordinateIndex N s ℓ → ℂ) :=
    (LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv
  have he : (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (BaseCoordinateIndex N s ℓ → ℂ)) = F' := by
    exact ContinuousLinearMap.ext fun v => rfl
  have hFe : HasFDerivAt F (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (BaseCoordinateIndex N s ℓ → ℂ)) x := he ▸ hF'
  have hFc : ContDiffAt ℂ ω F x := hFa.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let G := hFc.localInverse hFe hn
  have hGa : AnalyticAt ℂ G (F x) := (hFc.to_localInverse hFe hn).analyticAt
  have hGx : G (F x) = x := hFc.localInverse_apply_image hFe hn
  have hGr : ∀ᶠ q in 𝓝 (F x), F (G q) = q :=
    (hFc.hasStrictFDerivAt' hFe hn).eventually_right_inverse
  let Ψ : (BaseCoordinateIndex N s ℓ → ℂ) → X N ℓ := fun y => G (F x + ((0 : Fin s → ℂ), y))
  have hFx : F x = ((0 : Fin s → ℂ), baseCoordinates A s x) := by
    rw [hFdef]
    congr 1
    funext j
    exact hZ j
  have hcurve : Tendsto (fun y : BaseCoordinateIndex N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) (𝓝 0) (𝓝 (F x)) := by
    have : Continuous (fun y : BaseCoordinateIndex N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) := by fun_prop
    have h := this.tendsto 0
    rwa [Prod.mk_zero_zero, add_zero] at h
  have hΨa : AnalyticAt ℂ Ψ 0 := by
    have hc : AnalyticAt ℂ (fun y : BaseCoordinateIndex N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) 0 :=
      analyticAt_const.add (analyticAt_const.prod analyticAt_id)
    exact AnalyticAt.comp_of_eq hGa hc (by simp)
  have hΨ0 : Ψ 0 = x := by
    show G (F x + ((0 : Fin s → ℂ), (0 : BaseCoordinateIndex N s ℓ → ℂ))) = x
    rw [Prod.mk_zero_zero, add_zero]
    exact hGx
  have hΨeq : ∀ᶠ y in 𝓝 (0 : BaseCoordinateIndex N s ℓ → ℂ), F (Ψ y) = ((0 : Fin s → ℂ), baseCoordinates A s x + y) := by
    filter_upwards [hcurve.eventually hGr] with y hy
    show F (G (F x + ((0 : Fin s → ℂ), y))) = _
    rw [hy, hFx]
    simp
  have hFan : ∀ᶠ z in 𝓝 x, ∀ j, AnalyticAt ℂ (RelationAtPoint π P m j) z :=
    eventually_all.2 fun j => (hPX j).eventually_analyticAt
  have hΨcont : Tendsto Ψ (𝓝 0) (𝓝 x) := by
    have := hΨa.continuousAt.tendsto
    rwa [hΨ0] at this
  have hder : ∀ᶠ y in 𝓝 (0 : BaseCoordinateIndex N s ℓ → ℂ), ∀ v, baseCoordinates A s (fderiv ℂ Ψ y v) = v ∧
      ∀ j, fderiv ℂ (RelationAtPoint π P m j) (Ψ y) (fderiv ℂ Ψ y v) = 0 := by
    filter_upwards [hΨeq.eventually_nhds, hΨa.eventually_analyticAt, hΨcont.eventually hFan]
      with y hy hya hyF v
    have hyd := hya.differentiableAt
    constructor
    · have h1 : (fun y' => bC (Ψ y')) =ᶠ[𝓝 y] fun y' => baseCoordinates A s x + y' := by
        filter_upwards [hy] with y' hy'
        rw [hFdef] at hy'
        exact congrArg Prod.snd hy'
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => bC (Ψ y')) (bC.comp (fderiv ℂ Ψ y)) y :=
        bC.hasFDerivAt.comp y hyd.hasFDerivAt
      rw [h3.fderiv, fderiv_const_add, fderiv_fun_id] at h2
      simpa [hbC] using congrArg (fun L => L v) h2
    · intro j
      have h1 : (fun y' => RelationAtPoint π P m j (Ψ y')) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hy] with y' hy'
        rw [hFdef] at hy'
        exact congrFun (congrArg Prod.fst hy') j
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => RelationAtPoint π P m j (Ψ y'))
          ((fderiv ℂ (RelationAtPoint π P m j) (Ψ y)).comp (fderiv ℂ Ψ y)) y :=
        (hyF j).differentiableAt.hasFDerivAt.comp y hyd.hasFDerivAt
      rw [h3.fderiv, fderiv_const_apply] at h2
      simpa using congrArg (fun L => L v) h2
  refine ⟨Ψ, hΨa, hΨ0, ?_, ?_, ?_⟩
  · intro v v' hvv
    have h1 := (hder.self_of_nhds v).1
    have h2 := (hder.self_of_nhds v').1
    rw [← h1, ← h2, hvv]
  · filter_upwards [hΨeq] with y hy
    rw [hFdef] at hy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
    exact ⟨fun j => congrFun h1 j, h2⟩
  · intro h i
    filter_upwards [hder, hΨa.eventually_analyticAt] with y hy hya
    have hb := (hy (Pi.single i 1)).1
    have hP0 := (hy (Pi.single i 1)).2
    have hL : fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) = h (fderiv ℂ Ψ y (Pi.single i 1)) := by
      have h3 : HasFDerivAt (fun y' => h (Ψ y'))
          ((LinearMap.toContinuousLinearMap h).comp (fderiv ℂ Ψ y)) y :=
        (LinearMap.toContinuousLinearMap h).hasFDerivAt.comp y hya.differentiableAt.hasFDerivAt
      rw [h3.fderiv]
      rfl
    obtain ⟨c, hc⟩ := decomp hs A (fderiv ℂ Ψ y (Pi.single i 1) - dirB A s i)
      (by rw [baseCoordinates_sub, hb, baseCoordinates_baseDirection, sub_self])
    rw [hL]
    exact (det_aux h (fun j => (fderiv ℂ (RelationAtPoint π P m j) (Ψ y) : X N ℓ →ₗ[ℂ] ℂ))
      (fun k => coordinateDirection A k) (dirB A s i) (fderiv ℂ Ψ y (Pi.single i 1)) c
      (by rw [← hc, sub_sub_cancel]) hP0).symm

end

end Graph

open Filter Topology

theorem towerZeroSetContainsGraph_holds : TowerZeroSetContainsGraph := by
  intro N ℓ s T hT S π A P hB hTw
  obtain ⟨hs, hAdm, hP⟩ := hTw
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w ∧ ∀ᶠ w' in 𝓝 w,
      P j w' = P j (w'.1, w'.2.1, A.symm (zeroInitialCoords (j : ℕ) (A w'.2.2)))} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j =>
      ((hP j).1.eventually_analyticAt).and (Filter.Eventually.eventually_nhds (hP j).2.1)
  have hOn := Graph.on_arg_mem T hT S π hB hAdm hU
  have hT4 : EventuallyForAllInSeq S (fun m x => ∀ j, P j (π.arg m x) = 0 ∧
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (ej N j)) ≠ 0) := by
    filter_upwards [eventually_all.2 fun j => (hP j).2.2.2] with m hm x hx j using hm j x hx
  filter_upwards [hOn, hT4] with m hm1 hm2 x hx
  have hgood := hm1 x hx
  have hJ : Jac π A P m x ≠ 0 := by
    rw [Graph.jac_eq_prod π A P m x (fun j => (hgood j).1.differentiableAt) (fun j => (hgood j).2)]
    exact Finset.prod_ne_zero_iff.2 fun j _ => (hm2 x hx j).2
  exact ⟨hJ, Graph.graph_at π A P hs m x (fun j => (hgood j).1) (fun j => (hm2 x hx j).1) hJ⟩

namespace Graph

noncomputable section

def parExt {ℓ : ℕ} (π : Par ℓ) (n : ℕ) (μ : ℕ → Fin n → ℂ) (hμ : Tendsto μ Hy (𝓝 0)) :
    Par ℓ where
  r := π.r + n
  p := π.p
  lam m := Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  c_ne := π.c_ne
  lam_tendsto := by
    refine tendsto_pi_nhds.2 fun q => ?_
    induction q using Fin.addCases with
    | left q => simpa using tendsto_pi_nhds.1 π.lam_tendsto q
    | right q => simpa using tendsto_pi_nhds.1 hμ q

def columnDirection {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : BaseCoordinateIndex N s ℓ) (b : Option (Fin s)) :
    X N ℓ :=
  b.elim (dirB A s i) fun k => coordinateDirection A k

def GraphDerivativeSeries {N ℓ s : ℕ} (π : Par ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (i : BaseCoordinateIndex N s ℓ) (ρ0 : Option (Fin s) → ℂ)
    (w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (w.1 (Fin.natAdd π.r ((finSuccEquiv s).symm b)) + ρ0 b) fun j =>
      xi π (P j) (columnDirection A i b) ((fun q => w.1 (Fin.castAdd (s + 1) q)), w.2.1, w.2.2)).det

theorem analyticAt_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : Type}
    [Fintype n] [DecidableEq n] (M : E → Matrix n n ℂ) (w0 : E)
    (hM : ∀ a b, AnalyticAt ℂ (fun w => M w a b) w0) :
    AnalyticAt ℂ (fun w => (M w).det) w0 := by
  simp only [Matrix.det_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun a _ => hM _ _)

theorem analyticAt_graphDerivativeSeries {N ℓ s : ℕ} (π : Par ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (i : BaseCoordinateIndex N s ℓ) (ρ0 : Option (Fin s) → ℂ)
    (hP : ∀ j, AnalyticAt ℂ (P j) 0) : AnalyticAt ℂ (GraphDerivativeSeries π A P i ρ0) 0 := by
  classical
  have hproj : AnalyticAt ℂ (fun w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ) =>
      (((fun q => w.1 (Fin.castAdd (s + 1) q)), w.2.1, w.2.2) : π.W N)) 0 := by
    refine (AnalyticAt.pi fun q => ?_).prod (AnalyticAt.prod ?_ ?_)
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (π.r + (s + 1)) => ℂ)
        (Fin.castAdd (s + 1) q)).comp (ContinuousLinearMap.fst ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
    · exact ((ContinuousLinearMap.fst ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
    · exact ((ContinuousLinearMap.snd ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
  unfold GraphDerivativeSeries
  refine analyticAt_det _ 0 fun a b => ?_
  cases a with
  | none =>
    simp only [Matrix.of_apply, Option.elim_none]
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (π.r + (s + 1)) => ℂ)
      (Fin.natAdd π.r ((finSuccEquiv s).symm b))).comp
        (ContinuousLinearMap.fst ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0).add analyticAt_const
  | some j =>
    simp only [Matrix.of_apply, Option.elim_some]
    exact AnalyticAt.comp_of_eq (analyticAt_xi π (P j) (columnDirection A i b) (hP j)) hproj rfl

theorem exists_tendsto_hyperfilter_of_norm_le_one {ι : Type} [Fintype ι] (ρ : ℕ → ι → ℂ) (hρ : ∀ m, ‖ρ m‖ ≤ 1) :
    ∃ ρ0, Tendsto ρ Hy (𝓝 ρ0) := by
  obtain ⟨ρ0, -, h⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff]
      exact Filter.mem_map.2 (Filter.univ_mem' fun m => by simpa using hρ m))
  refine ⟨ρ0, ?_⟩
  rw [Ultrafilter.coe_map] at h
  exact h

end

end Graph

theorem derivationOfLinearMem_holds : DerivationOfLinearMem := by
  intro N ℓ s T hT S π A P hB hTw h i
  classical
  obtain ⟨hs, hAdm, hP⟩ := hTw
  obtain ⟨γ, hγ0, ρ, hρ, hρb⟩ : ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧ ∃ ρ : ℕ → Option (Fin s) → ℂ,
      (∀ m b, h m (Graph.columnDirection A i b) = γ m * ρ m b) ∧ ∀ m, ‖ρ m‖ ≤ 1 := by
    let a : ℕ → Option (Fin s) → ℂ := fun m b => h m (Graph.columnDirection A i b)
    have hne : ∀ m, (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ)) ≠ 0 := by
      intro m
      split_ifs with hz
      · exact one_ne_zero
      · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    refine ⟨fun m => if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ), hne,
      fun m => (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m, fun m b => ?_, fun m => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ (hne m)]
    · by_cases hz : a m = 0
      · simp [hz]
      · show ‖(if a m = 0 then (1 : ℂ) else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m‖ ≤ 1
        rw [if_neg hz, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  obtain ⟨ρ0, hρt⟩ := Graph.exists_tendsto_hyperfilter_of_norm_le_one ρ hρb
  let μ : ℕ → Fin (s + 1) → ℂ := fun m q => ρ m (finSuccEquiv s q) - ρ0 (finSuccEquiv s q)
  have hμ : Tendsto μ Hy (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun q => ?_
    have := (tendsto_pi_nhds.1 hρt (finSuccEquiv s q)).sub_const (ρ0 (finSuccEquiv s q))
    simpa using this
  let π2 := Graph.parExt π (s + 1) μ hμ
  refine ⟨π2, Graph.GraphDerivativeSeries π A P i ρ0, hAdm,
    Graph.analyticAt_graphDerivativeSeries π A P i ρ0 (fun j => (hP j).1), γ, hγ0, ?_⟩
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j => (hP j).1.eventually_analyticAt
  filter_upwards [Graph.on_arg_mem T hT S π hB hAdm hU] with m hm x hx
  have hy : ∀ᶠ y in 𝓝 x, ∀ j, AnalyticAt ℂ (P j) (π.arg m y) :=
    (Graph.analyticAt_arg π m x).continuousAt.tendsto.eventually
      (eventually_all.2 fun j => (hm x hx j).eventually_analyticAt)
  filter_upwards [hy] with y hy'
  let Mρ : Matrix (Option (Fin s)) (Option (Fin s)) ℂ := Matrix.of fun a b =>
    a.elim (ρ m b) fun j => Graph.xi π (P j) (Graph.columnDirection A i b) (π.arg m y)
  have hΦ : Graph.GraphDerivativeSeries π A P i ρ0 (π2.arg m y) = Mρ.det := by
    rw [show π2.arg m y = (Fin.append (π.lam m) (μ m), π.nu m y.2, y.1) from rfl]
    unfold Graph.GraphDerivativeSeries
    congr 1
    ext a b
    cases a with
    | none => simp [Mρ, μ]
    | some j => simp [Mρ, Par.arg]
  have hD : JacobianDeterminantOperator π A P (h m) m i y = (Mρ.updateRow none (γ m • Mρ none)).det := by
    unfold JacobianDeterminantOperator
    congr 1
    ext a b
    cases a with
    | none =>
      simp only [Matrix.of_apply, Option.elim_none, Matrix.updateRow_self, Pi.smul_apply,
        smul_eq_mul, Mρ]
      exact hρ m b
    | some j =>
      rw [Matrix.updateRow_ne (by simp)]
      simp only [Matrix.of_apply, Option.elim_some, Mρ]
      exact Graph.fderiv_comp_arg_eq_xi π m (P j) y (Graph.columnDirection A i b) (hy' j).differentiableAt
  rw [hD, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hΦ]

end ZilberPinkModular.F
