/- Reading edition
Proves comparison inequalities between products and sums of parameters and iterates of a
growth function, used to assemble an algebraicity step for label heights from family,
cover and count data.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedRelationsFromTowerPlaceSums
public import P.Vojta.S.SelectedPlacePositiveLogBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField Module StatementData Height ArithmeticCore.V.PeriodRepresentation ArithmeticCore.V.AuxiliaryTower ArithmeticCore.V.WittConstruction
open ArithmeticCore.UniformSelection.Core (ImportedModel)

namespace labelHeightAlgebraicityStep

theorem bounded_mono99 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem univariateCoefficientBound_mono9 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : UnivariateCoefficientBound g q)
    (hg : g ≤ g') : UnivariateCoefficientBound g' q :=
  ⟨h.1.trans hg, fun k => bounded_mono99 (h.2 k) hg⟩

theorem importedModelSize_mono4 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : ImportedModel γ s Φ B}
    {g g' : ℕ} (h : ImportedModelSize g 𝓜) (hg : g ≤ g') : ImportedModelSize g' 𝓜 :=
  ⟨h.1.trans hg, bounded_mono99 h.2.1 hg, univariateCoefficientBound_mono9 h.2.2.1 hg, fun f => univariateCoefficientBound_mono9 (h.2.2.2.1 f) hg,
    fun β => bounded_mono99 (h.2.2.2.2 β) hg⟩

theorem periodRepresentationBound_mono2 {γ ι ζ φ : Type} {𝒜 : PeriodRepresentation γ ι ζ φ} {g g' : ℕ} (h : periodRepresentationBound g 𝒜) (hg : g ≤ g') :
    periodRepresentationBound g' 𝒜 :=
  ⟨bounded_mono99 h.1 hg, univariateCoefficientBound_mono9 h.2.1 hg, fun f i => univariateCoefficientBound_mono9 (h.2.2.1 f i) hg,
    fun f => univariateCoefficientBound_mono9 (h.2.2.2 f) hg⟩

variable {G : ℕ → ℕ}

theorem mul_add_one_le_iterate_five (hG : Good G) {g n D' φ : ℕ} (hn : n ≤ g) (hD : D' ≤ G (g + n)) (hφ : φ ≤ g) :
    D' * φ * g + 1 ≤ G^[5] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g + n ≤ G^[1] g := hG.val_add_le h0 (hn.trans h0)
  have h2 : D' ≤ G^[2] g := hD.trans (hG.growth_le_step h1)
  have h3 : D' * φ ≤ G^[3] g := hG.val_prod_le_add h2 (hG.up (hφ.trans h0) (by norm_num))
  have h4 : D' * φ * g ≤ G^[4] g := hG.val_prod_le_add h3 (hG.up h0 (by norm_num))
  exact hG.val_add_le h4 (by have := hG.add_le_iterate 4 g; omega)

theorem le_iterate_seven_of_le (hG : Good G) {g n k a e : ℕ} (hnk : n + k ≤ g) (ha : a ≤ G^[5] g) (he : e ≤ G (g + n + k + a)) :
    e ≤ G^[7] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g + n ≤ G^[1] g := hG.val_add_le h0 (by omega)
  have h2 : g + n + k ≤ G^[2] g := hG.val_add_le h1 (hG.up (show k ≤ G^[0] g by omega) (by norm_num))
  have h6 : g + n + k + a ≤ G^[6] g := hG.val_add_le (hG.up h2 (by norm_num)) ha
  exact he.trans (hG.growth_le_step h6)

theorem combo_le_eighth_iterate (hG : Good G) {g' a D' : ℕ} (ha : a ≤ G^[5] g') (hD : D' ≤ G^[2] g') :
    a * g' + D' + G g' ≤ G^[8] g' := by
  have h6 : a * g' ≤ G^[6] g' := hG.val_prod_le_add ha (hG.le_growth_iterate 5 g')
  have h7 : a * g' + D' ≤ G^[7] g' := hG.val_add_le (hG.up h6 (by norm_num)) (hG.up hD (by norm_num))
  exact hG.val_add_le h7 (hG.up (hG.growth_le_step (show g' ≤ G^[0] g' from le_rfl)) (by norm_num))

theorem growth_sum_le_twelfth_iterate (hG : Good G) {g' h e : ℕ} (hh : h ≤ G^[8] g') (he : e ≤ G^[7] g') :
    G h + 8 * (g' + e + G g' + 1) ≤ G^[12] g' := by
  have hSumLeIter8 : g' + e ≤ G^[8] g' := hG.val_add_le (hG.le_growth_iterate 7 g') he
  have hSumGLeIter9 : g' + e + G g' ≤ G^[9] g' :=
    hG.val_add_le hSumLeIter8 (hG.up (hG.growth_le_step (show g' ≤ G^[0] g' from le_rfl)) (by norm_num))
  have hSumSuccLeIter10 : g' + e + G g' + 1 ≤ G^[10] g' := hG.val_add_le hSumGLeIter9 (by have := hG.add_le_iterate 9 g'; omega)
  have hEightSumLeIter11 : 8 * (g' + e + G g' + 1) ≤ G^[11] g' :=
    hG.val_prod_le_add (by have := hG.add_le_iterate 10 g'; omega) hSumSuccLeIter10
  exact hG.val_add_le (hG.up (hG.growth_le_step hh) (by norm_num)) hEightSumLeIter11

end labelHeightAlgebraicityStep

open labelHeightAlgebraicityStep in
theorem label_height_algebraicity_step : labelHeightAlgebraicityStep := by
  intro G G' hL family cover count product γ Φ B _ _ _ s 𝓜 I n k g C fiberSumTensor hcomp hDetProd hn hnk hGBound
  have hG : Good G := hL.1
  obtain ⟨D', hDegBound, hD'⟩ := family γ Φ B s 𝓜 I g fiberSumTensor hcomp hDetProd n hn
  set tensorPow : ℕ := D' * Fintype.card Φ * g + 1 with hNDef7
  have hTensorPowLe : tensorPow ≤ G^[5] g := mul_add_one_le_iterate_five hG (by omega) hDegBound (by have := hDetProd.1; omega)
  obtain ⟨e, heBound, he⟩ := hD' k tensorPow
  have heG : e ≤ G^[7] g := le_iterate_seven_of_le hG hnk hTensorPowLe heBound
  refine ⟨e, hL.le heG (by norm_num), fun 𝒞 l D p₀ d g' C' r hg' hC' hr hMemHeight hCSpec => ?_⟩
  have hgg' : g ≤ g' := by omega
  have hcard := hDetProd.1
  obtain ⟨hfin, hCountLe⟩ := count Φ B s g' (by omega)
  have hSubset : 𝒞 ⊆ {κ : FrameExponentData Φ B s | labelBoundedBy g' κ} := fun κ hκ => hMemHeight κ hκ
  have h𝒞 : 𝒞.Finite := hfin.subset hSubset
  have : Fintype 𝒞 := h𝒞.fintype
  have hCardLe : Fintype.card 𝒞 ≤ G g' := by
    rw [Set.fintypeCard_eq_ncard]
    exact (Set.ncard_le_ncard hSubset hfin).trans hCountLe
  have hTensorPowPos : 1 ≤ tensorPow := by omega
  set g'' : ℕ := tensorPow * g' + D' + G g' with hGDoublePrimeDef
  have hgLe : g' ≤ g'' := (Nat.le_mul_of_pos_left g' hTensorPowPos).trans (by omega)
  have hg2LeIter8 : g'' ≤ G^[8] g' :=
    combo_le_eighth_iterate hG (hTensorPowLe.trans (hG.iterate_growth_le_tower le_rfl hgg')) (hDegBound.trans ((hG.growth_le_step
      (hG.val_add_le (show g ≤ G^[0] g from le_rfl) ((show n ≤ g by omega).trans le_rfl))).trans (hG.iterate_growth_le_tower le_rfl hgg')))
  have hSumLeG2 : tensorPow * l + (tensorPow * D + D') + Fintype.card 𝒞 ≤ g'' := by
    have : tensorPow * l + tensorPow * D ≤ tensorPow * g' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hsize : ∀ f : 𝒞, labelBoundedBy g'' { f.1 with N := tensorPow * f.1.N } := fun f =>
    ⟨fun i => ((hMemHeight f.1 f.2).1 i).trans hgLe, by
      have h1 := (hMemHeight f.1 f.2).2
      show f.1.ε + tensorPow * f.1.N ≤ g''
      have h2 : f.1.ε + tensorPow * f.1.N ≤ tensorPow * g' := by nlinarith
      omega⟩
  obtain ⟨𝒜, hCoverData, hLimit, formHeight, hPAux⟩ := cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := tensorPow * f.1.N }) (tensorPow * l)
    (tensorPow * D + D') g'' (importedModelSize_mono4 hDetProd (hgg'.trans hgLe)) hSumLeG2 hsize
  have hForms2 : 𝒜.HasBoundedCoordDualDecomposition I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, hQ, hQZeroSpec, hR₀⟩ := hCSpec p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, hWeight, hQSpec, hA⟩ := he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ hQ hQZeroSpec
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ weightAtMost p _ _ 1 e ∧
        FrameExponentData.CoordDual 𝓜 { f.1 with N := tensorPow * f.1.N } (tensorPow * l) (tensorPow * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, hR0Mem, hRZeroRefines⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ hR0Mem hRZeroRefines
    choose R hQMem15 hRDeg using hR
    refine ⟨m, Q, A, R, h, hh, hWeight, hQSpec, fun i => ⟨mem_weight_at_most_of_le12 (hA i).1 ?_, fun f => ⟨mem_weight_at_most_of_le12 (hQMem15 i f) ?_,
      formHeight p n c f (Q i) (R i f) (hRDeg i f)⟩⟩⟩ <;> exact Nat.cast_le.2 (le_max_left _ _)
  set totalBound : ℕ := G g'' + 8 * (g' + e + G g' + 1) with hCoverBoundDef
  have hTotalLeIter12 : totalBound ≤ G^[12] g' := growth_sum_le_twelfth_iterate hG hg2LeIter8 (heG.trans (hG.iterate_growth_le_tower le_rfl hgg'))
  have hgLeTotal : g' ≤ totalBound := by omega
  have hsum : n + max e p₀ + e + d + Fintype.card γ + Fintype.card (Fin s) + Fintype.card Bool +
      Fintype.card (TowerConstants2 Φ s) + Fintype.card 𝒞 ≤ totalBound := by
    have hmax : max e p₀ ≤ e + p₀ := max_le (by omega) (by omega)
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    omega
  have hr0 : 0 < r := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h0)
    linarith
  have hMaxCLeTotal : max (max C C') 0 ≤ (totalBound : ℝ) := by
    have h1 : (g : ℝ) ≤ totalBound := Nat.cast_le.2 (hgg'.trans hgLeTotal)
    have h2 : (g' : ℝ) ≤ totalBound := Nat.cast_le.2 hgLeTotal
    exact max_le (max_le (by linarith) (by linarith)) (Nat.cast_nonneg _)
  have hOneLeTotalR : 1 ≤ (totalBound : ℝ) * r := hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgLeTotal) hr0.le)
  obtain ⟨ρ, hRhoSpec, hRhoBound⟩ := product γ (Fin s) Bool (TowerConstants2 Φ s) 𝒞 𝒜 I n (max e p₀) e d totalBound 1 (max (max C C') 0) r
    trivial hn (hLimit I fiberSumTensor) hForms2 hsum (periodRepresentationBound_mono2 hCoverData (by omega)) (by rw [mul_one]; exact_mod_cast
      (show 1 ≤ totalBound by omega)) hMaxCLeTotal hOneLeTotalR
  have hρ : 0 < ρ := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G totalBound) : (0 : ℝ) ≤ G totalBound) (not_lt.1 h0)
    linarith
  have hGG' : (G totalBound : ℝ) ≤ G' g' := Nat.cast_le.2 (hL.le (hG.growth_le_step hTotalLeIter12) (by norm_num))
  refine ⟨ρ, hRhoSpec.trans (mul_le_mul_of_nonneg_right hGG' hρ.le), ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg hComparisonStep hv hu hdl hW heAux ha hb horder
  have hJNonneg : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have hDPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, hWSpec, -, -⟩ := fiberSumTensor F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW heAux
  have hVNe : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hNonzero : ∀ (κ : FrameExponentData Φ B s) (l₀ D₀ : ℕ), κ.evalFrameMonomial 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hVNe _)) (pow_ne_zero _ (hVNe _))) (Units.ne_zero _)
  obtain ⟨hD0, hHt, hz, hβ⟩ := hPAux F c t ϑ v u hdl hW heAux
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx hJNonneg
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b w, (hb w).1⟩
  have hRatio : (fun f : 𝒞 => evalCoeffPoly c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      evaluationHom2 c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.evalFrameMonomial 𝓜 l D v u ^ tensorPow * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [FrameExponentData.evalFrameMonomial, Units.val_pow_eq_pow_val]
    ring
  have hCombined := negative_local_log_sum_pow_mul_pow (fun f : 𝒞 => f.1.evalFrameMonomial 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => hNonzero _ _ _) (fun f => hVNe _) tensorPow D' a' b'
  have hS : negativeLocalLogSum (fun f : 𝒞 => f.1.evalFrameMonomial 𝓜 l D v u) a' b' =
      negativeLocalLogSum (fun κ : FrameExponentData Φ B s => κ.evalFrameMonomial 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ negativeLocalLogSum (fun f : 𝒞 => v f.1.top) a' b' := by
    have := selected_local_log_sum_le_sum_log_height selected_place_height_bound v hVNe (fun w => (a w).top) (fun w => (b w).top)
    show -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w).top)) +
      ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := hv g
      rw [StatementData.ht, hd, div_le_iff₀ hDPos] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) hJNonneg
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 hDPos.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) := Finset.sum_le_sum fun g _ => hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hTensorPowGe : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ tensorPow := by
    have h1 : max C 0 ≤ (g : ℝ) := max_le hGBound (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * Fintype.card Φ * max C 0 ≤ D' * Fintype.card Φ * g :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [hNDef7]
    push_cast
    linarith
  have hJLe : 1 * J ≤ negativeLocalLogSum (fun f : 𝒞 => evalCoeffPoly c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      evaluationHom2 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [hRatio, hCombined, hS]
    have hDJNonneg : 0 ≤ (d : ℝ) * J := mul_nonneg hDPos.le hJNonneg
    have h1 : (tensorPow : ℝ) * (d * J) ≤ tensorPow * negativeLocalLogSum (fun κ : FrameExponentData Φ B s => κ.evalFrameMonomial 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * negativeLocalLogSum (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ tensorPow * (d * J) :=
      mul_le_mul_of_nonneg_right hTensorPowGe hDJNonneg
    have hdn : 0 < d := by exact_mod_cast hDPos
    have hDGeOne : (1 : ℝ) ≤ d := by exact_mod_cast hdn
    have h5 : J ≤ d * J := le_mul_of_one_le_left hJNonneg hDGeOne
    linarith
  exact hRhoBound F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        show ht (t i) ≤ _
        rw [← hWSpec i]
        exact (hv _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (hComparisonStep.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 hHt
    (fun f h0 => hNonzero _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i) (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) hJLe

end ArithmeticCore.V.Vojta.TransferCertificate
