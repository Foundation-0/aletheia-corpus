module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NormalizedForm
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionField
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.ThetaAnalytic
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsHeight.ThetaRelationsHomogeneous

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private lemma mem_thetaRelations_iff' {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (Characteristic g M) L) :
    P ∈ thetaRelations L i τ M ↔ ∀ z, eval₂ i (fun c => thetaFunction M τ z c) P = 0 := by
  rw [thetaRelations, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
    (fun c z => thetaFunction M τ z c) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
      (fun c z => thetaFunction M τ z c) P) z = eval₂ i (fun c => thetaFunction M τ z c) P := h
  rw [Pi.zero_apply, h']

private lemma exists_homogenization {L : Type} [Field L] (p : MvPolynomial (Fin g) L) :
    ∃ (H : MvPolynomial (Option (Fin g)) L) (D : ℕ), ∀ (K : Type) [Field K] (φ : L →+* K)
      (u : Option (Fin g) → K), u none ≠ 0 →
        eval₂ φ u H = u none ^ D * eval₂ φ (fun j => u (some j) / u none) p := by
  refine ⟨∑ m ∈ p.support, C (p.coeff m) * X none ^ (p.totalDegree - ∑ j, m j) *
      ∏ j, X (some j) ^ m j, p.totalDegree, fun K _ φ u hu => ?_⟩
  rw [eval₂_eq' φ _ p, Finset.mul_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : ∑ j, m j ≤ p.totalDegree := by
    have := le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod, div_pow,
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  field_simp

private lemma clm_apply_eq_sum {n : ℕ} (T : (Fin n → ℂ) →L[ℂ] ℂ) (v : Fin n → ℂ) :
    T v = ∑ k, v k * T (Pi.single k 1) := by
  conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : Fin n → ℂ) by
    ext j; simp [Pi.single_apply]]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma eq_zero_of_eval_eq_zero_on_open {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ w ∈ U, eval w p = 0) :
    p = 0 := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hinf : ∀ j : Fin n, (Metric.ball (a j) ε).Infinite := fun j =>
    infinite_of_mem_nhds (a j) (Metric.ball_mem_nhds (a j) hε)
  refine MvPolynomial.funext_set (fun j => Metric.ball (a j) ε) hinf fun x hx => ?_
  rw [map_zero]
  exact h x (hball (by rwa [ball_pi a hε]))

private lemma continuous_zJacobian {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (I : Option (Fin g) → Characteristic g M) : Continuous fun z => zJacobian M τ z I := by
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => thetaFunction M τ z c) Set.univ :=
    fun c => thetaAnalytic_holds g M τ hτ c
  unfold zJacobian
  refine Continuous.matrix_det ?_
  refine continuous_pi fun s => continuous_pi fun t => ?_
  cases t with
  | none => simpa using continuousOn_univ.mp (hA (I s)).continuousOn
  | some j =>
    simpa using (continuousOn_univ.mp (hA (I s)).fderiv.continuousOn).clm_apply continuous_const

private lemma eq_zero_of_eval_ratios {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ)
    (I : Option (Fin g) → Characteristic g M) (hW : ∃ z, zJacobian M τ z I ≠ 0)
    (p : MvPolynomial (Fin g) ℂ)
    (hp : ∀ z, thetaFunction M τ z (I none) ≠ 0 →
      eval (fun j => thetaFunction M τ z (I (some j)) / thetaFunction M τ z (I none)) p = 0) :
    p = 0 := by
  classical
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => thetaFunction M τ z c) Set.univ :=
    fun c => thetaAnalytic_holds g M τ hτ c
  have hcont : ∀ c, Continuous fun z => thetaFunction M τ z c :=
    fun c => continuousOn_univ.mp (hA c).continuousOn
  obtain ⟨z0, hz0⟩ := hW
  have hopen : IsOpen {z | zJacobian M τ z I ≠ 0} :=
    isOpen_ne_fun (continuous_zJacobian hτ I) continuous_const
  obtain ⟨z1, hW1, h01⟩ :
      ∃ z1, zJacobian M τ z1 I ≠ 0 ∧ thetaFunction M τ z1 (I none) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hev : (fun z => thetaFunction M τ z (I none)) =ᶠ[nhds z0] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hz0] with z hz using hcon z hz
    apply hz0
    unfold zJacobian
    apply Matrix.det_eq_zero_of_row_eq_zero none
    intro t
    cases t with
    | none => simpa using hev.eq_of_nhds
    | some k => simp [hev.fderiv_eq]
  set θ₀ : (Fin g → ℂ) → ℂ := fun z => thetaFunction M τ z (I none) with hθ₀
  set R : (Fin g → ℂ) → Fin g → ℂ := fun z j =>
    thetaFunction M τ z (I (some j)) / thetaFunction M τ z (I none) with hR
  have hRan : AnalyticAt ℂ R z1 :=
    AnalyticAt.pi fun j => ((hA _) z1 (Set.mem_univ _)).div ((hA _) z1 (Set.mem_univ _)) h01
  set D := fderiv ℂ R z1 with hD
  have hRd : HasFDerivAt R D z1 := hRan.differentiableAt.hasFDerivAt
  have hDinj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hvne
    have hrow : ∀ j : Fin g, θ₀ z1 * fderiv ℂ (fun w => thetaFunction M τ w (I (some j))) z1 v =
        thetaFunction M τ z1 (I (some j)) * fderiv ℂ θ₀ z1 v := by
      intro j
      have hRj : HasFDerivAt (fun w => R w j) ((ContinuousLinearMap.proj j).comp D) z1 :=
        hasFDerivAt_pi'.1 hRd j
      have h0d : HasFDerivAt θ₀ (fderiv ℂ θ₀ z1) z1 :=
        ((hA _) z1 (Set.mem_univ _)).differentiableAt.hasFDerivAt
      have hprod : HasFDerivAt (fun w => R w j * θ₀ w)
          (R z1 j • fderiv ℂ θ₀ z1 + θ₀ z1 • (ContinuousLinearMap.proj j).comp D) z1 :=
        hRj.mul h0d
      have heq : (fun w => R w j * θ₀ w) =ᶠ[nhds z1]
          fun w => thetaFunction M τ w (I (some j)) := by
        filter_upwards [(isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds h01]
          with w hw
        simp only [hR, hθ₀]
        exact div_mul_cancel₀ _ hw
      rw [← heq.fderiv_eq, hprod.fderiv]
      have hvj : (D v) j = 0 := by rw [hv]; rfl
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hvj, smul_eq_mul,
        mul_zero, add_zero]
      simp only [hR, hθ₀]
      field_simp
    apply hW1
    unfold zJacobian
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun t => t.elim (-(fderiv ℂ θ₀ z1 v)) fun k => θ₀ z1 * v k, ?_, ?_⟩
    · intro h0
      apply hvne
      funext k
      have := congr_fun h0 (some k)
      simpa [h01, hθ₀] using this
    · funext s
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_option,
        Option.elim, Pi.zero_apply]
      have hsum : ∑ k : Fin g, fderiv ℂ (fun w => thetaFunction M τ w (I s)) z1 (Pi.single k 1) *
          (θ₀ z1 * v k) = θ₀ z1 * fderiv ℂ (fun w => thetaFunction M τ w (I s)) z1 v := by
        rw [clm_apply_eq_sum _ v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      cases s with
      | none => simp only [hθ₀]; ring
      | some j => rw [hrow j]; ring
  have hDsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := (D : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ))).mp hDinj
  let E := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hDinj)
    (LinearMap.range_eq_top.mpr hDsurj)
  have hstrict : HasStrictFDerivAt R (E : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) z1 := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hRan.hasStrictFDerivAt
  have hV : {z | θ₀ z ≠ 0} ∈ nhds z1 :=
    (isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds h01
  have himg : R '' {z | θ₀ z ≠ 0} ∈ nhds (R z1) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map hV
  obtain ⟨U, hUsub, hUo, hz1U⟩ := mem_nhds_iff.mp himg
  refine eq_zero_of_eval_eq_zero_on_open p U hUo ⟨_, hz1U⟩ fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := hUsub hw
  exact hp z hz

private def mapCoeffs {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ) :
    MvPolynomial σ L :=
  ∑ m ∈ p.support, monomial m (φ (p.coeff m))

private lemma coeff_mapCoeffs {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ)
    (n : σ →₀ ℕ) : (mapCoeffs φ p).coeff n = φ (p.coeff n) := by
  classical
  unfold mapCoeffs
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]

private lemma mapCoeffs_add {L σ : Type} [Field L] (φ : ℂ →+ L) (p q : MvPolynomial σ ℂ) :
    mapCoeffs φ (p + q) = mapCoeffs φ p + mapCoeffs φ q := by
  ext n
  simp [coeff_mapCoeffs]

private lemma mapCoeffs_monomial {L σ : Type} [Field L] (φ : ℂ →+ L) (m : σ →₀ ℕ) (a : ℂ) :
    mapCoeffs φ (monomial m a) = monomial m (φ a) := by
  classical
  ext n
  rw [coeff_mapCoeffs, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private lemma mapCoeffs_mul_map {L σ : Type} [Field L] (i : L →+* ℂ) (φ : ℂ →+ L)
    (hφ : ∀ a l, φ (a * i l) = φ a * l) (h : MvPolynomial σ ℂ) (q : MvPolynomial σ L) :
    mapCoeffs φ (h * MvPolynomial.map i q) = mapCoeffs φ h * q := by
  classical
  ext n
  rw [coeff_mapCoeffs, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MvPolynomial.coeff_map, hφ, coeff_mapCoeffs]

private lemma mapCoeffs_rename {L σ ι : Type} [Field L] (φ : ℂ →+ L) (f : σ → ι)
    (p : MvPolynomial σ ℂ) : mapCoeffs φ (rename f p) = rename f (mapCoeffs φ p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a => rw [rename_monomial, mapCoeffs_monomial, mapCoeffs_monomial, rename_monomial]
  | add p q hp hq => rw [map_add, mapCoeffs_add, mapCoeffs_add, hp, hq, map_add]

private lemma exists_relation_of_map {L : Type} [Field L] (i : L →+* ℂ) {σ ι : Type}
    (f : σ → ι) (J : Ideal (MvPolynomial ι L)) (G : MvPolynomial σ ℂ) (hG : G ≠ 0)
    (hmem : rename f G ∈ Ideal.map (MvPolynomial.map i) J) :
    ∃ G' : MvPolynomial σ L, G' ≠ 0 ∧ rename f G' ∈ J := by
  classical
  let _ : Algebra L ℂ := i.toAlgebra
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hG
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual L ℂ, ψ (G.coeff m) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hm ((Module.forall_dual_apply_eq_zero_iff L (G.coeff m)).mp hcon)
  set φ : ℂ →+ L := ψ.toAddMonoidHom with hφdef
  have hφ : ∀ a l, φ (a * i l) = φ a * l := by
    intro a l
    have hal : a * i l = l • a := by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
    simp only [hφdef, LinearMap.toAddMonoidHom_coe, hal, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ x ∈ Ideal.map (MvPolynomial.map i) J, ∀ h, mapCoeffs φ (h * x) ∈ J := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      intro h
      rw [mapCoeffs_mul_map i φ hφ]
      exact J.mul_mem_left _ hq
    | zero =>
      intro h
      have : mapCoeffs φ (h * 0) = 0 := by
        ext n
        simp [coeff_mapCoeffs]
      rw [this]
      exact J.zero_mem
    | add x y _ _ hx hy =>
      intro h
      rw [mul_add, mapCoeffs_add]
      exact J.add_mem (hx h) (hy h)
    | smul a x _ hx =>
      intro h
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (h * a)
  refine ⟨mapCoeffs φ G, fun h0 => hψ ?_, ?_⟩
  · have := congrArg (fun p => p.coeff m) h0
    simpa [coeff_mapCoeffs, hφdef] using this
  · rw [← mapCoeffs_rename]
    simpa using key _ hmem 1

private lemma homogeneousComponent_rename' {R : Type} [CommSemiring R] {σ ι : Type} (f : σ → ι)
    (P : MvPolynomial σ R) (d : ℕ) :
    homogeneousComponent d (rename f P) = rename f (homogeneousComponent d P) :=
  (rename_homogeneousComponent d P).symm

private lemma aeval_mul_of_isHomogeneous {L K σ : Type} [Field L] [Field K] [Algebra L K]
    {H : MvPolynomial σ L} {d : ℕ} (hH : H.IsHomogeneous d) (t : K) (u : σ → K) :
    aeval (fun o => t * u o) H = t ^ d * aeval u H := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i ∈ m.support, m i = d := by
    have := hH (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at this
    simpa [Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private lemma aeval_dehomogenize {L K ι : Type} [Field L] [Field K] [Algebra L K]
    {H : MvPolynomial (Option ι) L} {d : ℕ} (hH : H.IsHomogeneous d) (u : Option ι → K)
    (hu : u none ≠ 0) :
    aeval (fun j => u (some j) / u none)
        (aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H) =
      (u none)⁻¹ ^ d * aeval u H := by
  have hcomp : aeval (fun j => u (some j) / u none)
      (aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H) =
      aeval (fun o => (u none)⁻¹ * u o) H := by
    change aeval _ (bind₁ _ H) = _
    rw [aeval_bind₁]
    congr 2
    funext o
    cases o <;> simp [div_eq_inv_mul, hu]
  rw [hcomp, aeval_mul_of_isHomogeneous hH]

private lemma exists_ratio_relation {L : Type} [Field L] [Infinite L] {ι K : Type} [Field K]
    [Algebra L K] (H : MvPolynomial (Option ι) L) (d : ℕ) (hH : H.IsHomogeneous d)
    (hne : H ≠ 0) (u : Option ι → K) (hu : u none ≠ 0) (h : aeval u H = 0) :
    ∃ p : MvPolynomial ι L, p ≠ 0 ∧ aeval (fun j => u (some j) / u none) p = 0 := by
  refine ⟨aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H, fun hp => hne ?_,
    by rw [aeval_dehomogenize hH u hu, h, mul_zero]⟩
  have hX : (X none : MvPolynomial (Option ι) L) * H = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [map_zero, map_mul, eval_X]
    by_cases hv : v none = 0
    · rw [hv, zero_mul]
    · have h1 := aeval_dehomogenize (K := L) hH v hv
      rw [hp, map_zero] at h1
      have h2 : aeval v H = 0 := by
        have := h1.symm
        rwa [mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hv))] at this
      have h3 : eval v H = 0 := h2
      rw [h3, mul_zero]
  exact (mul_eq_zero.mp hX).resolve_left (X_ne_zero _)

private def doubleCharacteristic (c : Characteristic g M) : Characteristic g (2 * M) :=
  (fun j => ⟨2 * (c.1 j : ℕ), by have := (c.1 j).2; omega⟩,
    fun j => ⟨2 * (c.2 j : ℕ), by have := (c.2 j).2; omega⟩)

private lemma thetaFunction_doubleCharacteristic (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : Characteristic g M) :
    thetaFunction (2 * M) τ z (doubleCharacteristic c) = thetaFunction M τ z c := by
  unfold thetaFunction doubleCharacteristic
  refine tsum_congr fun n => ?_
  simp only [Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]

private lemma ne_zero_of_zJacobian {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F} (hcone : IsThetaCone L i τ M F ρ)
    (I : Option (Fin g) → Characteristic g M) (hW : ∃ z, zJacobian M τ z I ≠ 0) :
    ρ (X (I none)) ≠ 0 := by
  obtain ⟨z, hz⟩ := hW
  intro h0
  have hrel : X (I none) ∈ thetaRelations L i τ M := by
    rw [← hcone]; exact RingHom.mem_ker.mpr h0
  rw [mem_thetaRelations_iff'] at hrel
  have hθ : (fun w => thetaFunction M τ w (I none)) = fun _ => 0 :=
    funext fun w => by simpa using hrel w
  apply hz
  apply Matrix.det_eq_zero_of_row_eq_zero none
  intro t
  cases t with
  | none => simpa using hrel z
  | some k => simp [hθ]

theorem ratiosTranscendenceBasis_of (h : TwistedRelationsTrdeg) : RatiosTranscendenceBasis := by
  intro g M hM τ hτ L _ _ i F _ _ ρ hcone hX0 hgen I hW
  have : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have hc0 : ρ (X (I none)) ≠ 0 := ne_zero_of_zJacobian hcone I hW
  have hρ : ∀ P, ρ P = aeval (fun c => ρ (X c)) P := fun P => by
    conv_lhs => rw [MvPolynomial.aeval_unique ρ]
    rfl
  have hmem : ∀ c, ρ (X c) / ρ (X (I none)) ∈ thetaFunctionField hM ρ := by
    intro c
    have e : ρ (X c) / ρ (X (I none)) = (ρ (X c) / ρ (X (zeroCharacteristic hM))) /
        (ρ (X (I none)) / ρ (X (zeroCharacteristic hM))) := by
      field_simp
    rw [e]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨I none, rfl⟩)
  let s : Characteristic g M → thetaFunctionField hM ρ := fun c => ⟨_, hmem c⟩
  let x : Fin g → thetaFunctionField hM ρ := fun j => s (I (some j))
  refine ⟨x, fun j => rfl, ?_⟩
  have hindF : AlgebraicIndependent L
      (fun j : Fin g => ρ (X (I (some j))) / ρ (X (I none))) := by
    rw [algebraicIndependent_iff]
    intro p hp
    obtain ⟨H, D, hH⟩ := exists_homogenization p
    have hrel : rename I H ∈ thetaRelations L i τ M := by
      rw [← hcone, RingHom.mem_ker, hρ, aeval_rename, aeval_def]
      rw [hH F (algebraMap L F) ((fun c => ρ (X c)) ∘ I) hc0]
      rw [aeval_def] at hp
      simp only [Function.comp_apply]
      rw [hp, mul_zero]
    rw [mem_thetaRelations_iff'] at hrel
    have hpi : p.map i = 0 := by
      refine eq_zero_of_eval_ratios hτ I hW _ fun z hz => ?_
      have h1 := hrel z
      rw [eval₂_rename, hH ℂ i _ hz] at h1
      rw [eval_map]
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hz)
    exact (MvPolynomial.map_injective i i.injective) (by rw [hpi, map_zero])
  have hind : AlgebraicIndependent L x :=
    AlgebraicIndependent.of_comp (thetaFunctionField hM ρ).val hindF
  have halg : ∀ c, IsAlgebraic (IntermediateField.adjoin L (Set.range x)) (s c) := by
    intro c
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_cases hcc : c = I none
    · subst hcc
      have : s (I none) = 1 := Subtype.ext (div_self hc0)
      rw [this]; exact isAlgebraic_one
    by_contra hc
    have hopt : AlgebraicIndependent L (fun o : Option (Fin g) => o.elim (s c) x) :=
      AlgebraicIndependent.option_iff.mpr ⟨hind, hc⟩
    have hF := hopt.map' (f := (thetaFunctionField hM ρ).val) Subtype.val_injective
    let cs : Option (Option (Fin g)) → Characteristic g M :=
      fun o => o.elim (I none) fun o' => o'.elim c fun j => I (some j)
    have hg : 1 ≤ g := by
      rcases Nat.eq_zero_or_pos g with rfl | hg
      · exact absurd (Subsingleton.elim _ _) hcc
      · exact hg
    set J := twistedThetaRelations ℂ (RingHom.id ℂ) τ (2 * M) (Equiv.refl _) (fun _ => 1)
      with hJdef
    have hJ : J = thetaRelations ℂ (RingHom.id ℂ) τ (2 * M) := by
      simp only [hJdef, twistedThetaRelations, thetaRelations, Equiv.refl_apply, one_mul]
    let e : Fin (g + 2) ≃ Option (Option (Fin g)) :=
      (_root_.finSuccEquiv (g + 1)).trans (Equiv.optionCongr (_root_.finSuccEquiv g))
    let f2 : Option (Option (Fin g)) → Characteristic g (2 * M) :=
      fun o => doubleCharacteristic (cs o)
    let v : Option (Option (Fin g)) → MvPolynomial (Characteristic g (2 * M)) ℂ ⧸ J :=
      fun o => Ideal.Quotient.mk J (X (f2 o))
    have hdep := (h g (2 * M) τ (Equiv.refl _) (fun _ => 1) hg (by omega) (dvd_mul_right 2 M)
      hτ fun _ => one_ne_zero).2 (v ∘ e)
    rw [algebraicIndependent_equiv, algebraicIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨G, hGv, hG⟩ := hdep
    have hv : aeval v G = Ideal.Quotient.mkₐ ℂ J (rename f2 G) := by
      rw [MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ ℂ J), aeval_rename]
      rfl
    have hGJ2 : rename f2 G ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, ← hv, hGv]
    rw [hJ, mem_thetaRelations_iff'] at hGJ2
    have hGJ : rename cs G ∈ thetaRelations ℂ (RingHom.id ℂ) τ M := by
      rw [mem_thetaRelations_iff']
      intro z
      have := hGJ2 z
      rw [eval₂_rename] at this ⊢
      simpa only [f2, Function.comp_def, thetaFunction_doubleCharacteristic] using this
    obtain ⟨G', hG', hG'rel⟩ := exists_relation_of_map i cs _ G hG (hgen hGJ)
    obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d G' ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hG'
      rw [← sum_homogeneousComponent G']
      exact Finset.sum_eq_zero fun d _ => hall d
    have hHrel := thetaRelationsHomogeneous_holds g M hg L i τ hτ _ hG'rel d
    rw [homogeneousComponent_rename', ← hcone, RingHom.mem_ker, hρ, aeval_rename] at hHrel
    obtain ⟨p, hp, hp0⟩ := exists_ratio_relation _ d (homogeneousComponent_isHomogeneous d G')
      hd ((fun c => ρ (X c)) ∘ cs) hc0 hHrel
    rw [algebraicIndependent_iff] at hF
    apply hp
    apply hF
    have hfun : (⇑(thetaFunctionField hM ρ).val ∘ fun o : Option (Fin g) => o.elim (s c) x) =
        fun j => ((fun c => ρ (X c)) ∘ cs) (some j) / ((fun c => ρ (X c)) ∘ cs) none := by
      funext o
      cases o <;> rfl
    rw [hfun]
    exact hp0
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨hind, ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin L (Set.range x)
  have hall : ∀ k : thetaFunctionField hM ρ, k ∈ algebraicClosure E (thetaFunctionField hM ρ) := by
    intro k
    have hgen' : ∀ c, (⟨ρ (X c) / ρ (X (zeroCharacteristic hM)),
        IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : thetaFunctionField hM ρ) ∈
          algebraicClosure E (thetaFunctionField hM ρ) := by
      intro c
      have e : (⟨ρ (X c) / ρ (X (zeroCharacteristic hM)),
          IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : thetaFunctionField hM ρ) =
            s c / s (zeroCharacteristic hM) := by
        apply Subtype.ext
        simp only [s, IntermediateField.coe_div]
        field_simp
      rw [e]
      exact div_mem (mem_algebraicClosure_iff.mpr (halg c))
        (mem_algebraicClosure_iff.mpr (halg _))
    let T := ((algebraicClosure E (thetaFunctionField hM ρ)).restrictScalars L).map
      (thetaFunctionField hM ρ).val
    have hle : thetaFunctionField hM ρ ≤ T := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨c, rfl⟩
      exact ⟨_, hgen' c, rfl⟩
    obtain ⟨y, hy, hyk⟩ := hle k.2
    have : y = k := Subtype.ext hyk
    exact this ▸ hy
  exact ⟨fun k => mem_algebraicClosure_iff.mp (hall k)⟩

end AbcNumberFields.ThetaHeights
