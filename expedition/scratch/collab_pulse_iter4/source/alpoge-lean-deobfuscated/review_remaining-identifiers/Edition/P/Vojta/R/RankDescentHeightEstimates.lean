/- Reading edition
Shows tangent derivative rows are independent with unit valued determinant, proves size
and cut-weight inequalities, rules out gap conditions under rank descent, and bounds
heights of inverted log derivative systems.
-/

module
public import P.Vojta.C.ContactFrameAtlasStatements
public import P.Vojta.C.CutWeightAndSizedElementBasics

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.AtlasAssemblyReduction
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open Fintype (card)

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem matrix_bound_antitone2 {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ} {V : Matrix κ ι ℚ}
    {U : Matrix β ι ℚ} {G G' : ℝ} (h : DeterminantDecayBound x V U G) (hG : G' ≤ G) : DeterminantDecayBound x V U G' := by
  obtain ⟨o, ho, hG₀, hw⟩ := h
  exact ⟨o, ho, hG.trans hG₀, hw⟩

namespace RankDescentHeightBounds

theorem val_sum_mul_of_mem {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {σ : Type} [Fintype σ] (p q : σ → K)
    (hp : ∀ i, p i ∈ z.A) (hq : ∀ i, q i ∈ z.A) :
    z.val (∑ i, p i * q i) = ∑ i, z.val (p i) * z.val (q i) := by
  have hmem : ∑ i, p i * q i ∈ z.A := z.A.sum_mem fun i _ => z.A.mul_mem (hp i) (hq i)
  have e : (⟨∑ i, p i * q i, hmem⟩ : z.A) = ∑ i, ⟨p i, hp i⟩ * ⟨q i, hq i⟩ := by
    ext
    simp
  have key : ∀ (y : K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => by simp [RationalPoint2.val, h]
  rw [key _ hmem, e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, key _ (hp i), key _ (hq i)]

theorem sum_derivation_apply9 {K : Type} [Field K] [CharZero K] {σ : Type} (t : Finset σ) (d : σ → Derivation ℚ K K) (y : K) :
    (∑ i ∈ t, d i) y = ∑ i ∈ t, d i y := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) d t) y
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] at this
  exact this

theorem tangent_rows_independent (hGermBasic3 : GermBasicProperties) {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]
    {w : κ → Derivation ℚ 𝒢.K 𝒢.K} (hw : LinearIndependent 𝒢.K w) :
    LinearIndependent 𝒢.K (Matrix.of fun c i => w c (𝒢.T i)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine Fintype.linearIndependent_iff.1 hw g (CutWeightBasics.derivation_eq_zero_of_vanishes_on_basis hGermBasic3 𝒢 _ fun j => ?_)
  have := congrFun hg j
  simpa [sum_derivation_apply9, Derivation.smul_apply, Finset.sum_apply] using this

omit [Fintype ι] in
theorem derivation_matrix_eq_val_mul_basis_matrix (hGermBasic3 : GermBasicProperties) {𝒢 : Germ ℚ} {a X L : ℕ} (hX : 2 ≤ X) (hR : 𝒢.Admissible4 a X L 2) {κ : Type}
    [Fintype κ] {f : ι → 𝒢.K} (hf : ∀ l, 𝒢.weightedSimplex X L (f l)) {w : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (hw : ∀ c i, 𝒢.weightedSimplex X L (w c (𝒢.T i))) :
    𝒢.derivationEvalMatrix w f = (Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val * 𝒢.derivationEvalMatrix 𝒢.D f := by
  ext c l
  have hDf : ∀ i, 𝒢.D i (f l) ∈ 𝒢.z.A := fun i =>
    ((hGermBasic3 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) hR (hf l) fun j => (CutWeightBasics.basis_derivations_bounded hGermBasic3 𝒢 hX).2 i j).1
  have h1 : w c (f l) = ∑ i, w c (𝒢.T i) * 𝒢.D i (f l) := by
    conv_lhs => rw [(hGermBasic3 ℚ 𝒢 a X L).2.2.1 (w c)]
    rw [sum_derivation_apply9]
    simp [Derivation.smul_apply]
  simp only [Germ.derivationEvalMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, h1]
  exact val_sum_mul_of_mem _ _ _ (fun i => (hw c i).1) hDf

theorem tangent_matrix_det_isUnit (hGermBasic3 : GermBasicProperties) (hChainRule3 : PerturbationStabilityStatement) {𝒢 : Germ ℚ} {a X L : ℕ} (hR : 𝒢.Admissible4 a X L 2)
    {w : Fin 𝒢.s → Derivation ℚ 𝒢.K 𝒢.K} (hw : 𝒢.GridBoundary X L w) :
    IsUnit ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).det := by
  have hN := tangent_rows_independent hGermBasic3 hw.1
  have hrank := (hChainRule3 ℚ 𝒢 a X L hR).1 (Fin 𝒢.s) (Fin 𝒢.s) (Matrix.of fun c i => w c (𝒢.T i))
    (by simpa using hR.1) fun c i => hw.2 c i
  have hind : LinearIndependent ℚ ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_row, hrank,
      hN.rank_matrix]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hind)

theorem eight_succ_sq_le_two_pow_size {n : ℕ} (hn : 2 ≤ n) : 8 * (n + 1) ^ 2 ≤ 2 ^ size n := by
  unfold size
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have h3 : n + 2 ≤ 2 ^ n := by omega
  have h4 : 2 ^ (n + 2) ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h3
  have h5 : 2 * n + 3 ≤ 2 ^ (n + 2) := by rw [pow_add]; norm_num; omega
  calc 8 * (n + 1) ^ 2 ≤ 8 * (2 ^ n) ^ 2 := by gcongr
    _ = 2 ^ (2 * n + 3) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (h5.trans h4)

theorem add_cut_weight_le_mul {a L : ℕ} (hL : 0 < L) : L + endpointCutWeight a 2 ≤ endpointCutWeight a 9 * L := by
  have hCutMul : endpointCutWeight a 9 = endpointCutWeight a 2 * endpointCutWeight a 7 := CutWeightBasics.endpoint_cut_weight_add a 2 7
  have h7 : 7 ≤ endpointCutWeight a 7 := CutWeightBasics.le_endpointCutWeight a 7
  have h2 : 1 ≤ endpointCutWeight a 2 := CutWeightBasics.one_le_endpoint_cut_weight a 2
  rw [hCutMul]
  generalize endpointCutWeight a 2 = c2 at h2 ⊢
  generalize endpointCutWeight a 7 = hLowerBound6 at h7 ⊢
  nlinarith [Nat.mul_le_mul_right L (Nat.mul_le_mul_left c2 h7), Nat.mul_le_mul_left c2 hL,
    Nat.mul_le_mul_right L h2]

omit [Fintype ι] in
theorem gap_prepend_empty_rows (hTangentTransfer : RelativeTangentHeightTransfer) {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {W : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G : ℝ} (h : DeterminantDecayBound x W U G) :
    DeterminantDecayBound x (Matrix.fromRows (emptyRowMatrix ι) W) U G := by
  classical
  exact hTangentTransfer.1 ι ι κ (Empty ⊕ κ) β β x id W U (Matrix.fromRows (emptyRowMatrix ι) W) U (Matrix.fromRows 0 1) 0 1
    (Equiv.refl β) G G le_rfl (by simp [Matrix.fromRows_mul, emptyRowMatrix]) (by simp) (by simp) h

end RankDescentHeightBounds

open RankDescentHeightBounds in
theorem not_gap_of_rank_descent (hTransfer13 : TransferCertificate) (hAdditivity : RelativeTangentHeightAdditivityBound) (hTangentTransfer : RelativeTangentHeightTransfer) (hGermBasic3 : GermBasicProperties) (hChainRule3 : PerturbationStabilityStatement)
    {𝒢 : Germ ℚ} {a X L : ℕ} {J G : ℝ} {β : Type} [Fintype β] [DecidableEq β] {r : ℕ} {f : ι → 𝒢.K}
    {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (ha : 0 < a)
    (hD : 𝒢.StronglyAdmissible a X L (endpointCutWeight a 9 * L) J) (hF : 𝒢.RankDescentHypotheses a X L J f v u) (hG : 0 ≤ G)
    (hQ : 𝒢.HasVolumeExcess f v u G) : ¬ DeterminantDecayBound (𝒢.z.val ∘ f) (emptyRowMatrix ι) (𝒢.derivationEvalMatrix v f) (2 * J) := by
  classical
  intro hDef
  obtain ⟨rescaledFiber, hFiberSpec, hTorsionProd, -⟩ := hF
  obtain ⟨hs, hLimitEq, hLBound, hX, -⟩ := id hD
  have hsr : r + card β = 𝒢.s := by simpa using hTorsionProd.2
  have hCutSpec := (hGermBasic3 ℚ 𝒢 a X L).2.2.2.2.2.2 (endpointCutWeight a 9 * L) J hD
  have hL' : L ≤ endpointCutWeight a 9 * L := Nat.le_mul_of_pos_left L (CutWeightBasics.endpoint_cut_weight_pos2 a 9)
  have hNineLeCut : 9 ≤ endpointCutWeight a 9 := CutWeightBasics.le_endpointCutWeight a 9
  have hL2 : 2 ≤ endpointCutWeight a 9 * L := by nlinarith
  have hJLower : (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ J := by
    have hN : 8 * (𝒢.s + 1) ^ 2 ≤ 2 ^ size (endpointCutWeight a 9 * L) :=
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)).trans (eight_succ_sq_le_two_pow_size hL2)
    have hPowBound : (8 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (endpointCutWeight a 9 * L) : ℕ) : ℝ) := by exact_mod_cast hN
    have hLogXGt : (1 / 2 : ℝ) < Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have := Real.log_two_gt_d9
      linarith
    have hpos : (0 : ℝ) ≤ ((2 ^ size (endpointCutWeight a 9 * L) : ℕ) : ℝ) := by positivity
    calc (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (endpointCutWeight a 9 * L) : ℕ) : ℝ) * (1 / 2) := by linarith
      _ ≤ ((2 ^ size (endpointCutWeight a 9 * L) : ℕ) : ℝ) * Real.log X := mul_le_mul_of_nonneg_left hLogXGt.le hpos
      _ ≤ J := hCutSpec.1
  have hIndexJ : 0 ≤ J := le_trans (by positivity) hJLower
  have hk : L + endpointCutWeight a 2 ≤ endpointCutWeight a 9 * L := add_cut_weight_le_mul hLBound
  have hLevelTwo : 𝒢.Admissible4 a X L 2 := (hCutSpec.2 a L 0 hs hLimitEq hLBound).2.1 2 hk
  have hcard : card (Fin 𝒢.s) = card (Fin r ⊕ β) := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsr]
  let e : Fin 𝒢.s ≃ Fin r ⊕ β := Fintype.equivOfCardEq hcard
  have hw : 𝒢.GridBoundary X L fun c => Sum.elim v u (e c) := CutWeightBasics.grid_boundary_comp_injective hTorsionProd.1 e e.injective
  have hrows := derivation_matrix_eq_val_mul_basis_matrix hGermBasic3 (by omega) hLevelTwo (fun l => (rescaledFiber.1.2 l).1) hw.2
  have hunit := tangent_matrix_det_isUnit hGermBasic3 hChainRule3 hLevelTwo hw
  set evalMatrix := (Matrix.of fun c i => Sum.elim v u (e c) (𝒢.T i)).map 𝒢.z.val with hAbsNLe
  have hRowsIndep2 : LinearIndependent ℚ (𝒢.derivationEvalMatrix (fun c => Sum.elim v u (e c)) f).row := by
    rw [hrows, ← Matrix.vecMul_injective_iff]
    rw [← Matrix.vecMul_injective_iff] at hFiberSpec
    have hVecMulInj : Function.Injective evalMatrix.vecMul :=
      Matrix.vecMul_injective_iff.2 (Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hunit))
    intro y y' h
    simp only [← Matrix.vecMul_vecMul] at h
    exact hVecMulInj (hFiberSpec h)
  have hsub : (Matrix.fromRows (𝒢.derivationEvalMatrix v f) (𝒢.derivationEvalMatrix u f)).submatrix e id =
      𝒢.derivationEvalMatrix (fun c => Sum.elim v u (e c)) f := by
    ext c l
    rcases h : e c with b | b <;> simp [Germ.derivationEvalMatrix, h]
  have hx : ∀ l, (𝒢.z.val ∘ f) l ≠ 0 := fun l => (rescaledFiber.1.2 l).2
  let σ : (Empty ⊕ Fin r) ⊕ β ≃ Fin 𝒢.s :=
    (Equiv.sumCongr (Equiv.emptySum Empty (Fin r)) (Equiv.refl β)).trans e.symm
  have hRowsIndep : LinearIndependent ℚ (Matrix.fromRows (Matrix.fromRows (emptyRowMatrix ι) (𝒢.derivationEvalMatrix v f)) (𝒢.derivationEvalMatrix u f)).row := by
    convert hRowsIndep2.comp σ σ.injective using 1
    funext k l
    rcases k with (k | k) | k
    · exact k.elim
    · simp [σ, Germ.derivationEvalMatrix]
    · simp [σ, Germ.derivationEvalMatrix]
  have hAuxBound := hAdditivity ι Empty (Fin r) β (𝒢.z.val ∘ f) (emptyRowMatrix ι) (𝒢.derivationEvalMatrix v f) (𝒢.derivationEvalMatrix u f) G (2 * J) hx hRowsIndep
    (gap_prepend_empty_rows hTangentTransfer hQ) hDef
  have hDerivCond : 𝒢.CompleteDerivationFrame X L (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D := by
    refine ⟨?_, by simp⟩
    have heq : (Sum.elim (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D) = 𝒢.D ∘ Equiv.emptySum Empty (Fin 𝒢.s) := by
      funext k
      rcases k with k | k
      · exact k.elim
      · rfl
    rw [heq]
    exact CutWeightBasics.grid_boundary_comp_injective (CutWeightBasics.basis_derivations_bounded hGermBasic3 𝒢 (by omega)) _ (Equiv.injective _)
  refine hTransfer13 𝒢 a X L J ι Empty (Fin 𝒢.s) f Empty.elim 𝒢.D ha hD rescaledFiber hDerivCond (fun i => i.elim) hFiberSpec ?_
  refine hTangentTransfer.1 ι ι Empty Empty (Fin r ⊕ β) (Fin 𝒢.s) (𝒢.z.val ∘ f) id (emptyRowMatrix ι)
    (Matrix.fromRows (𝒢.derivationEvalMatrix v f) (𝒢.derivationEvalMatrix u f)) (emptyRowMatrix ι) (𝒢.derivationEvalMatrix 𝒢.D f) 0 0 evalMatrix⁻¹ e _ _ ?_
    (Subsingleton.elim _ _) ?_ (Matrix.isUnit_nonsing_inv_det evalMatrix hunit).ne_zero hAuxBound
  · have hc : (card Empty + card (Fin r) + card β + 1 : ℕ) = 𝒢.s + 1 := by simp; omega
    have hJDivLe : J / a ≤ J := div_le_self hIndexJ (by exact_mod_cast ha)
    rw [hc]
    push_cast
    linarith
  · rw [hsub, Matrix.submatrix_id_id, Matrix.zero_mul, zero_add, hrows, Matrix.nonsing_inv_mul_cancel_left _ _ hunit]

theorem exists_log_minor_inv_mul_vec_bound (hPL : stages2.ProductFormulaProperties) (hTangentBounds : RationalLogTangentMatrixBounds) (hValJacobian : ValuationAdaptedLogJacobian) {κ : Type} [Fintype κ]
    [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ) (ε : ℝ) (hx : ∀ l, x l ≠ 0)
    (hV : LinearIndependent ℚ V.row) (hS : IsBoundedTangentFunctional x V ε θ) (w : Option Nat.Primes) :
    ∃ I, (ratioMinorMatrix x V I).det ≠ 0 ∧ ∀ i, placeNorm w (((ratioMinorMatrix x V I)⁻¹ *ᵥ θ) i) ≤ w.elim ε fun _ => 1 := by
  classical
  obtain ⟨I, hI, hb⟩ := hValJacobian ℚ ι κ (stages2.stageFactor w) x V hx hV
  refine ⟨I, hI, fun i => ?_⟩
  have hball : WittCoeffFiltrationBound2 w 1 x ((ratioMinorMatrix x V I)⁻¹ i ᵥ* V) := by
    refine ((hTangentBounds ι x hx).2 w 1 _).2 fun l => ?_
    rw [← hPL.1 w]
    exact hb i l
  exact hS w _ hball

theorem inverse_logDeriv_height_le (hFH : TangentFunctionalHeightBound) {r a : ℕ} {J Λ : ℝ} (x : ι → ℚ) (V : Matrix (Fin r) ι ℚ)
    (θ : Fin r → ℚ) (hx : ∀ l, x l ≠ 0) (hHeightSum5 : ∑ l, logHeight₁ (x l) ≤ a * J) (hr : ((r ^ 2 : ℕ) : ℝ) ≤ J)
    (hΛ : -J ≤ Λ) (hS : IsBoundedTangentFunctional x V (Real.exp (-Λ)) θ) (hng : ¬ DeterminantDecayBound x (emptyRowMatrix ι) V (2 * J)) (I : Fin r → ι)
    (hI : (ratioMinorMatrix x V I).det ≠ 0) : logHeight ((ratioMinorMatrix x V I)⁻¹ *ᵥ θ) ≤ (2 * a + 4) * J := by
  have hIndexJ : 0 ≤ J := le_trans (by positivity) hr
  have hS' : IsBoundedTangentFunctional x V (Real.exp (max 0 (-Λ))) θ := by
    intro w c hc
    have := hS w c hc
    cases w with
    | none => exact this.trans (Real.exp_le_exp.2 (le_max_right _ _))
    | some q => exact this
  have h := hFH ι (Fin r) x V θ (2 * J) (max 0 (-Λ)) hx (le_max_left _ _) hS' hng I hI
  have hm : max 0 (-Λ) ≤ J := max_le hIndexJ (by linarith)
  simp only [Fintype.card_fin] at h
  push_cast at hr
  linarith

end ArithmeticCore.V.AtlasAssembly.AtlasAssemblyReduction
