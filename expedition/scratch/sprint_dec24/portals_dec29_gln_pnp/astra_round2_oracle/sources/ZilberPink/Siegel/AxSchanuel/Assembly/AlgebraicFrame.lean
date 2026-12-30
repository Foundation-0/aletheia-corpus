import Mathlib
import ZilberPink.Siegel.AxSchanuel.Assembly.SymmetricCoordinates
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ} {m : Type} [Fintype m] {U : Unif g m} {f : UpperTriangleIndex g → m} {𝓜 : Subalgebra ℂ (SymmetricCoordinateSpace g → ℂ)}

theorem DifferentialFunctionAlgebra.field (h : DifferentialFunctionAlgebra U f 𝓜) {X : SymmetricCoordinateSpace g → SymmetricCoordinateSpace g} (hX : ∀ q, (fun v => X v q) ∈ 𝓜) {φ : SymmetricCoordinateSpace g → ℂ}
    (hφ : φ ∈ 𝓜) : (fun v => fderiv ℂ φ v (X v)) ∈ 𝓜 := by
  have : (fun v => fderiv ℂ φ v (X v)) = fun v => ∑ q, X v q * fderiv ℂ φ v (Pi.single q 1) := by
    funext v
    conv_lhs => rw [pi_eq_sum_univ' (X v)]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [this]
  exact fun_finsetSum_mem _ fun q => 𝓜.mul_mem (hX q) (h.der φ hφ _)

theorem matrixDeriv_actV_eq_mul (j2g : J2g) {k l n : Type} [Fintype k] {F : SymmetricCoordinateSpace g → Matrix k n ℂ} {F' : SymmetricCoordinateSpace g → Matrix l n ℂ}
    (hF : MatrixAnalyticOnNhd ℂ F U.Ω) (hF' : MatrixAnalyticOnNhd ℂ F' U.Ω) {γ : Sp g} (hγ : γ ∈ U.Γ) (A : Matrix l k ℂ)
    (h : ∀ v ∈ U.Ω, F' (actV γ v) = A * F v) {v : SymmetricCoordinateSpace g} (hv : v ∈ U.Ω) (z : SymmetricCoordinateSpace g) :
    entrywiseDirectionalDeriv ℂ F' (actV γ v) (fderiv ℂ (actV γ) v z) = A * entrywiseDirectionalDeriv ℂ F v z := by
  rw [← matrixDeriv_comp (fun i j => (hF' i j _ (U.stable γ hγ v hv).1).differentiableAt)
    ((j2g g v).2 γ (U.detDenominatorNeZero γ hγ v hv)).1.differentiableAt,
    matrixDeriv_congr (Filter.mem_of_superset (U.isOpen.mem_nhds hv) h), matrixDeriv_const_mul _ fun i j => hF i j v hv]

theorem M6b_of_holds : M6b_of := by
  intro _ _ j2g m6a g m _ U f 𝓜 hM v1 hv1 W ι n hn hW hι hd hι1 hlaw
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let W' : SymmetricCoordinateSpace g → Pt g := fun v => (ι v * (W v).det ^ n) • (W v).adjugate
  have hW' : HasEntryFunctionsIn 𝓜 W' := (HasEntryFunctionsIn.adj hW).smul (𝓜.mul_mem hι (𝓜.pow_mem (HasEntryFunctionsIn.det hW) n))
  have hWW : ∀ v, W' v * W v = (ι v * (W v).det ^ (n + 1)) • (1 : Pt g) := fun v => by
    simp only [W', Matrix.smul_mul, adjugate_mul, smul_smul]
    rw [pow_succ, mul_assoc]
  let L : SymmetricCoordinateSpace g → SymmetricCoordinateSpace g →ₗ[ℂ] SymmetricCoordinateSpace g := fun v =>
    symmetricCoordsLinearMap ∘ₗ LinearMap.mulRight ℂ (W' v) ∘ₗ LinearMap.mulLeft ℂ (W' v)ᵀ ∘ₗ symL
  have hL : ∀ v z, sym (L v z) = (W' v)ᵀ * sym z * W' v := fun v z =>
    sym_crd (A := (W' v)ᵀ * sym z * W' v) (by simp only [transpose_mul, sym_transpose, transpose_transpose, Matrix.mul_assoc])
  let X : UpperTriangleIndex g → SymmetricCoordinateSpace g → SymmetricCoordinateSpace g := fun p v => L v (Pi.single p 1)
  have hX : ∀ p q, (fun v => X p v q) ∈ 𝓜 := fun p q =>
    ((hW'.tr.mul (HasEntryFunctionsIn.const (sym (Pi.single p 1)))).mul hW') q.1.1 q.1.2
  have hsym : HasEntryFunctionsIn 𝓜 (sym (g := g)) := fun i j => by
    simp only [sym_apply]
    exact (hM.co _).1
  let PW : SymmetricCoordinateSpace g → Matrix (NN g) (Fin g) ℂ := fun v => fromRows (sym v * W v) (W v)
  have hPW : HasEntryFunctionsIn 𝓜 PW := by
    rintro (i | i) j
    exacts [hsym.mul hW i j, hW i j]
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (actV γ) v (X p v) = X p (actV γ v) := by
    intro γ hγ v hv p
    obtain ⟨ε, hε, hl⟩ := hlaw γ hγ
    obtain ⟨h1, h2⟩ := hl v hv
    have hj := U.detDenominatorNeZero γ hγ v hv
    set j := den γ.1 (sym v) with hjd
    have h3 : W' (actV γ v) * j = (ε ^ (g * n + (g - 1))) • W' v := by
      simp only [W']
      rw [h1, adjugate_smul, adjugate_mul_distrib, det_smul, det_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul, smul_smul, ← h2,
        Fintype.card_fin]
      congr 1
      ring
    have h4 : jᵀ * sym (X p (actV γ v)) * j = sym (X p v) := by
      rw [hL, hL]
      calc _ = (W' (actV γ v) * j)ᵀ * sym (Pi.single p 1) * (W' (actV γ v) * j) := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by
            rw [h3, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, ← sq,
              hε, one_pow, one_smul]
    have h5 := m6a g γ v (X p v) hj
    rw [← h4] at h5
    have hu : IsUnit j := (isUnit_iff_isUnit_det j).2 hj.isUnit
    have hu' : IsUnit jᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hj.isUnit)
    exact sym_inj (hu'.mul_left_cancel (hu.mul_right_cancel h5))
  have hφ : ι v1 * (W v1).det ^ (n + 1) ≠ 0 := mul_ne_zero hι1 (pow_ne_zero _ hd)
  have hd' : (W' v1).det ≠ 0 := fun h0 => by
    have := congrArg det (hWW v1)
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ hφ this.symm
  refine ⟨X, fun v => fromCols (of fun i a => entrywiseDirectionalDeriv ℂ PW v (X ⟨(a, a), le_rfl⟩ v) i a) (PW v), hX, ?_, hinv,
    fun γ hγ => ?_, fun v _ => rfl, ?_, ?_⟩
  · rintro i (a | a)
    exacts [hM.field (hX _) (hPW i a), hPW i a]
  · obtain ⟨ε, hε, hl⟩ := hlaw γ hγ
    have h1 : ∀ v ∈ U.Ω, PW (actV γ v) = (ε • spR ℂ γ) * PW v := fun v hv => by
      have h2 : ∀ y, PW y = fromRows (sym y) (1 : Pt g) * W y := fun y => by
        rw [fromRows_mul, Matrix.one_mul]
      rw [h2, h2, (hl v hv).1, Matrix.smul_mul, ← Matrix.mul_assoc (spR ℂ γ),
        ((j2g g v).2 γ (U.detDenominatorNeZero γ hγ v hv)).2.2.1, Matrix.mul_smul, Matrix.mul_assoc]
    have han : MatrixAnalyticOnNhd ℂ PW U.Ω := fun i j => hM.an _ (hPW i j)
    refine ⟨ε, hε, fun v hv => ?_⟩
    rw [← Matrix.smul_mul, mul_fromCols, h1 v hv]
    congr 1
    ext i a
    rw [of_apply, ← hinv γ hγ v hv, matrixDeriv_actV_eq_mul j2g han han hγ _ h1 hv]
    rfl
  · have hu : IsUnit (W' v1) := (isUnit_iff_isUnit_det _).2 hd'.isUnit
    have hu' : IsUnit (W' v1)ᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hd'.isUnit)
    have := (Pi.basisFun ℂ (UpperTriangleIndex g)).linearIndependent.map' (L v1) (LinearMap.ker_eq_bot.2 fun z z' h => by
      have h2 := congrArg sym h
      rw [hL, hL] at h2
      exact sym_inj (hu'.mul_left_cancel (hu.mul_right_cancel h2)))
    simpa [Function.comp_def] using this
  · have hG : fromCols (of fun i a => entrywiseDirectionalDeriv ℂ PW v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (PW v1) =
        fromBlocks 1 (sym v1) 0 1 * fromBlocks ((ι v1 * (W v1).det ^ (n + 1)) • (W' v1)ᵀ) 0
          (of fun i a => entrywiseDirectionalDeriv ℂ W v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (W v1) := by
      rw [fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
      ext (i | i) (a | a)
      · show entrywiseDirectionalDeriv ℂ (fun v => sym v * W v) v1 (X ⟨(a, a), le_rfl⟩ v1) i a = _
        rw [dM_mul₂ (f := sym) (analyticAt_sym_entry analyticAt_id) (fun i j => hM.an _ (hW i j) v1 hv1)]
        have h1 := matrixDeriv_sym_comp (g := g) (differentiableAt_id (x := v1)) (X ⟨(a, a), le_rfl⟩ v1)
        rw [fderiv_id] at h1
        rw [show entrywiseDirectionalDeriv ℂ sym v1 _ = sym (X ⟨(a, a), le_rfl⟩ v1) from h1, hL, sym_single_diag, Matrix.mul_assoc,
          hWW, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, mul_single_apply_same,
          mul_one]
        rfl
      all_goals rfl
    rw [hG, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul, det_transpose, det_one]
    exact mul_ne_zero (by simp) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hφ) hd') hd)

theorem AlgOn.mono {E d : Type} {D D' : Set E} {a : E → d → ℂ} {φ : E → ℂ} (h : AlgOn D a φ) (hD : D' ⊆ D) :
    AlgOn D' a φ := h.imp fun _ hP => ⟨hP.1, fun w hw => hP.2 w (hD hw)⟩

theorem M6c_of_holds : M6c_of := by
  intro _ j2g n0 g m _ U f 𝓜 hM v1 hv1 hch X G hF
  let x : SymmetricCoordinateSpace g → UpperTriangleIndex g → ℂ := fun v p => U.x v (f p)
  have hx : ∀ v ∈ U.Ω, ∀ z k, fderiv ℂ x v z k = fderiv ℂ (fun y => U.x y (f k)) v z := fun v hv z k => by
    rw [(hasFDerivAt_pi'.1 (analyticAt_pi_iff.2 fun p => hM.an _ (hM.co p).2 v hv :
      AnalyticAt ℂ x v).differentiableAt.hasFDerivAt k).fderiv]
    rfl
  let Ξ : SymmetricCoordinateSpace g → Matrix (UpperTriangleIndex g) (UpperTriangleIndex g) ℂ := fun v => of fun p k => fderiv ℂ (fun y => U.x y (f k)) v (X p v)
  let N : SymmetricCoordinateSpace g → Mat g ℂ := fun v => (G v)ᵀ * Matrix.J (Fin g) ℂ * G v
  let Y : UpperTriangleIndex g → SymmetricCoordinateSpace g → Mat g ℂ := fun p v => (G v)ᵀ * Matrix.J (Fin g) ℂ * entrywiseDirectionalDeriv ℂ G v (X p v)
  have hG : HasEntryFunctionsIn 𝓜 G := hF.memG
  have hΞ : HasEntryFunctionsIn 𝓜 Ξ := fun p k => hM.field (hF.memX p) (hM.co k).2
  have hN : HasEntryFunctionsIn 𝓜 N := (hG.tr.mul (HasEntryFunctionsIn.const _)).mul hG
  have hY : ∀ p, HasEntryFunctionsIn 𝓜 (Y p) := fun p =>
    (hG.tr.mul (HasEntryFunctionsIn.const _)).mul fun i j => hM.field (hF.memX p) (hG i j)
  have han : MatrixAnalyticOnNhd ℂ G U.Ω := fun i j => hM.an _ (hG i j)
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, Ξ (actV γ v) = Ξ v ∧ N (actV γ v) = N v ∧ ∀ p, Y p (actV γ v) = Y p v := by
    intro γ hγ v hv
    obtain ⟨ε, hε, hl⟩ := hF.equi γ hγ
    have h1 : ∀ A B : Mat g ℂ, (ε • (spR ℂ γ * A))ᵀ * Matrix.J (Fin g) ℂ * (ε • (spR ℂ γ * B)) =
        Aᵀ * Matrix.J (Fin g) ℂ * B := fun A B => by
      conv_rhs => rw [← symplectic_transpose_mul_J_mul ℂ γ]
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hε, one_smul, transpose_mul,
        Matrix.mul_assoc]
    refine ⟨?_, by simp only [N, hl v hv, h1], fun p => ?_⟩
    · ext p k
      have hk : MatrixAnalyticOnNhd ℂ (fun y => of fun (_ _ : Unit) => U.x y (f k)) U.Ω := fun _ _ => hM.an _ (hM.co k).2
      have := matrixDeriv_actV_eq_mul j2g hk hk hγ 1 (fun y hy => by rw [Matrix.one_mul, (U.stable γ hγ y hy).2]) hv (X p v)
      rw [Matrix.one_mul, hF.invX γ hγ v hv] at this
      exact congrFun (congrFun this ()) ()
    · simp only [Y]
      rw [← hF.invX γ hγ v hv, matrixDeriv_actV_eq_mul j2g han han hγ (ε • spR ℂ γ)
        (fun y hy => by rw [hl y hy, Matrix.smul_mul]) hv, hl v hv, Matrix.smul_mul (a := ε) (spR ℂ γ), h1]
  have hL : ∀ v ∈ U.Ω, ∀ t : UpperTriangleIndex g → ℂ, fderiv ℂ x v (∑ p, t p • X p v) = t ᵥ* Ξ v := fun v hv t => by
    funext k
    rw [hx v hv]
    simp only [map_sum, map_smul, smul_eq_mul, vecMul, dotProduct, Ξ, of_apply]
  let W : Set (SymmetricCoordinateSpace g) := {v | v ∈ U.Ω ∧ (Ξ v).det ≠ 0 ∧ (G v).det ≠ 0}
  have hWo : IsOpen W := isOpen_iff_mem_nhds.2 fun v hv =>
    Filter.Eventually.and (U.isOpen.mem_nhds hv.1)
      (((hM.an _ hΞ.det v hv.1).continuousAt.eventually_ne hv.2.1).and
        ((hM.an _ hG.det v hv.1).continuousAt.eventually_ne hv.2.2))
  have hsur : ∀ v ∈ W, ∀ y, fderiv ℂ x v (∑ p, (y ᵥ* (Ξ v)⁻¹) p • X p v) = y := fun v hv y => by
    rw [hL v hv.1, vecMul_vecMul, nonsing_inv_mul _ hv.2.1.isUnit, vecMul_one]
  have hinj : ∀ v ∈ W, Function.Injective (fderiv ℂ x v) := fun v hv =>
    (LinearMap.injective_iff_surjective (f := (fderiv ℂ x v).toLinearMap)).2 fun y => ⟨_, hsur v hv y⟩
  have hNd : ∀ v ∈ W, (N v).det ≠ 0 := fun v hv => by
    simp only [N, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hv.2.2 (isUnit_det_J (Fin g) ℂ).ne_zero) hv.2.2
  obtain ⟨-, polarization_condition, hring, hiv, -⟩ := n0 _ _ W x
  let 𝓐 : Subalgebra ℂ (SymmetricCoordinateSpace g → ℂ) :=
    { carrier := {φ | AnalyticOnNhd ℂ φ W ∧ AlgOn W x φ}
      mul_mem' := fun h h' => ⟨h.1.mul h'.1, (hring _ _ h.2 h'.2).2⟩
      add_mem' := fun h h' => ⟨h.1.add h'.1, (hring _ _ h.2 h'.2).1⟩
      algebraMap_mem' := fun c => ⟨analyticOnNhd_const, by
        show AlgOn W x fun _ => c
        simpa using polarization_condition (MvPolynomial.C c)⟩ }
  have hA : ∀ {n : Type} {F : SymmetricCoordinateSpace g → Matrix n n ℂ}, HasEntryFunctionsIn 𝓜 F →
      (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, F (actV γ v) = F v) → HasEntryFunctionsIn 𝓐 F := fun h h' i j =>
    ⟨(hM.an _ (h i j)).mono fun _ hv => hv.1,
      (hM.alg _ (h i j) fun γ hγ v hv => by simp only [h' γ hγ v hv]).mono fun _ hv => hv.1⟩
  have hI : ∀ φ ∈ 𝓐, (∀ v ∈ W, φ v ≠ 0) → (fun v => (φ v)⁻¹) ∈ 𝓐 := fun φ h h0 =>
    ⟨fun v hv => (h.1 v hv).inv (h0 v hv), hiv φ h.2 h0⟩
  have aΞ := hA hΞ fun γ hγ v hv => (hinv γ hγ v hv).1
  have aN := hA hN fun γ hγ v hv => (hinv γ hγ v hv).2.1
  have hB : ∀ k, HasEntryFunctionsIn 𝓐 fun v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v) := fun k i j => by
    simp only [Matrix.sum_apply]
    exact fun_finsetSum_mem _ fun p => ((aN.inv (hI _ aN.det hNd)).mul
      (hA (hY p) fun γ hγ v hv => (hinv γ hγ v hv).2.2 p)).smul
        (aΞ.inv (hI _ aΞ.det fun v hv => hv.2.1) k p) i j
  refine ⟨⟨G, 1, f, W, fun k v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v), han, fun γ hγ v hv => ?_, hF.flag, hWo,
    ⟨hv1, fun h0 => ?_, hF.det⟩, fun _ hv => hv.1, hinj, analyticOnNhd_const,
    fun v hv => ⟨one_ne_zero, hv.2.2⟩, fun k i j => (hB k i j).1, fun v hv w => ?_,
    fun j => (hM.coordinatesAlgebraicOnDomain j).mono fun _ hv => hv.1, fun k i j => (hB k i j).2⟩, rfl, rfl, rfl⟩
  · obtain ⟨ε, hε, hl⟩ := hF.equi γ hγ
    exact ⟨ε, fun h => by simp [h] at hε, hl v hv⟩
  · obtain ⟨t, ht, h1⟩ := exists_vecMul_eq_zero_iff.2 h0
    rw [← hL v1 hv1, ← map_zero (fderiv ℂ x v1)] at h1
    exact ht (funext (Fintype.linearIndependent_iff.1 hF.ind t (hch h1)))
  · simp only [Pi.one_apply, inv_one, one_smul]
    have h1 : G v * ((N v)⁻¹ * ((G v)ᵀ * Matrix.J (Fin g) ℂ)) = 1 :=
      mul_eq_one_comm.1 (by rw [Matrix.mul_assoc]; exact nonsing_inv_mul _ (hNd v hv).isUnit)
    have h2 : ∀ p, G v * ((N v)⁻¹ * Y p v) = entrywiseDirectionalDeriv ℂ G v (X p v) := fun p => by
      simp only [Y]
      rw [← Matrix.mul_assoc (N v)⁻¹, ← Matrix.mul_assoc (G v), h1, Matrix.one_mul]
    conv_lhs => rw [← hinj v hv (hsur v hv (fderiv ℂ x v w)), matrixDeriv_sum_smul]
    simp only [Finset.mul_sum, Finset.smul_sum, Matrix.mul_smul, h2, smul_smul, ← hx v hv.1]
    rw [Finset.sum_comm]
    simp only [vecMul, dotProduct, Finset.sum_smul]

end SiegelZilberPink.AxSchanuelOnArc
