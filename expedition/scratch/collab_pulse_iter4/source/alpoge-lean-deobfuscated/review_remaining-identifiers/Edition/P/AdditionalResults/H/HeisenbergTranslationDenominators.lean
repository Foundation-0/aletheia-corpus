/- Reading edition
Uses Heisenberg-type commutation of translation operators on a subspace to show that
vanishing linear relations among shifted theta functions force a bounded integer
denominator for the pairing of dual vectors.
-/

import Mathlib
import P.AdditionalResults.T.ThetaTranscendenceProofStatements
set_option autoImplicit false

noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex Cardinal

variable {ι : Type} [Fintype ι]

private lemma expTwoPiI_add (a b : ℝ) : hIdem4 (a + b) = hIdem4 a * hIdem4 b := by
  unfold hIdem4; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma expTwoPiI_zero : hIdem4 0 = 1 := by simp [hIdem4]

private lemma expTwoPiI_nat_mul (n : ℕ) (t : ℝ) : hIdem4 (n * t) = hIdem4 t ^ n := by
  unfold hIdem4; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma int_of_expTwoPiI_eq_one {t : ℝ} (h : hIdem4 t = 1) : ∃ n : ℤ, t = n := by
  unfold hIdem4 at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have : (t : ℂ) = n := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hn]; ring
  exact_mod_cast this

private lemma blockVector_add_left2 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    logDeriv2 E (x + y) z = logDeriv2 E x z + logDeriv2 E y z := by
  simp [logDeriv2, add_dotProduct]

private lemma blockVector_add_right2 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    logDeriv2 E x (y + z) = logDeriv2 E x y + logDeriv2 E x z := by
  simp [logDeriv2, mulVec_add, dotProduct_add]

private lemma pairing_neg_left2 (E : Matrix ι ι ℤ) (x z : ι → ℝ) : logDeriv2 E (-x) z = -logDeriv2 E x z := by
  simp [logDeriv2]

private lemma blockVector_antisymm2 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : logDeriv2 E x y = -logDeriv2 E y x := by
  have hA : (E.map (Int.cast : ℤ → ℝ))ᵀ = -(E.map (Int.cast : ℤ → ℝ)) := by
    ext i j
    have h := congrFun (congrFun hE j) i
    simp only [transpose_apply, neg_apply] at h
    simp [h]
  unfold logDeriv2
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hA, neg_mulVec, dotProduct_neg]

private lemma pairing_self_eq_zero2 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x : ι → ℝ) : logDeriv2 E x x = 0 := by
  have := blockVector_antisymm2 hE x x; linarith

private lemma dual_add {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y z : ι → ℝ}
    (hy : Dual E L y) (hz : Dual E L z) : Dual E L (y + z) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  obtain ⟨n, hn⟩ := hz a ha
  exact ⟨m + n, by rw [blockVector_add_left2, hm, hn]; push_cast; ring⟩

private lemma dual_neg {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y : ι → ℝ}
    (hy : Dual E L y) : Dual E L (-y) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  exact ⟨-m, by rw [pairing_neg_left2, hm]; push_cast; ring⟩

private def twistedTranslation (E : Matrix ι ι ℤ) (W : Submodule ℝ (ι → ℝ)) (w : W) :
    (W → ℂ) →ₗ[ℂ] (W → ℂ) where
  toFun F p := hIdem4 (logDeriv2 E w p / 2) * F (p + w)
  map_add' F G := by funext p; simp only [Pi.add_apply]; ring
  map_smul' c F := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma translationOp_comm {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w w' : W) :
    (twistedTranslation E W w).comp (twistedTranslation E W w') = hIdem4 (logDeriv2 E w' w) • (twistedTranslation E W w').comp (twistedTranslation E W w) := by
  ext F p
  simp only [twistedTranslation, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add]
  have key : hIdem4 (logDeriv2 E w p / 2) * hIdem4 (logDeriv2 E w' (p + w) / 2) =
      hIdem4 (logDeriv2 E w' w) * (hIdem4 (logDeriv2 E w' p / 2) * hIdem4 (logDeriv2 E w (p + w') / 2)) := by
    rw [← expTwoPiI_add, ← expTwoPiI_add, ← expTwoPiI_add]
    congr 1
    rw [blockVector_add_right2, blockVector_add_right2, blockVector_antisymm2 hE w w']
    ring
  rw [add_right_comm p w' w, ← mul_assoc, key]
  ring

private lemma twistedTranslation_comp_neg {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w : W) :
    (twistedTranslation E W w).comp (twistedTranslation E W (-w)) = LinearMap.id := by
  ext F p
  simp only [twistedTranslation, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.id_coe, id_eq, Submodule.coe_add, Submodule.coe_neg, add_neg_cancel_right]
  rw [← mul_assoc, ← expTwoPiI_add, pairing_neg_left2, blockVector_add_right2, pairing_self_eq_zero2 hE]
  have : logDeriv2 E w p / 2 + -(logDeriv2 E w p + 0) / 2 = 0 := by ring
  rw [this, expTwoPiI_zero, one_mul]

private lemma translationOp_apply_shifted {E : Matrix ι ι ℤ} {W : Submodule ℝ (ι → ℝ)}
    (hShiftComp : ∀ y z (f : (ι → ℝ) → ℂ), twistedTranslate E y (twistedTranslate E z f) = hIdem4 (logDeriv2 E z y / 2) • twistedTranslate E (y + z) f)
    (θ : (ι → ℝ) → ℂ) (w : W) (y : ι → ℝ) :
    twistedTranslation E W w (fun x : W => twistedTranslate E y θ x) = hIdem4 (logDeriv2 E y w / 2) • fun x : W => twistedTranslate E (w + y) θ x := by
  funext p
  have h := congrFun (hShiftComp w y θ) p
  simp only [twistedTranslation, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Pi.smul_apply]
  exact h

theorem implies2 : FirstAuxIndex → ValuativeCertificate := by
  intro hA1 ι _ _ E θ L W r hE ⟨y₀, hy₀, hθ⟩ hRadius
  have hShiftComp := (hA1 ι E 0).1
  let family : {y : ι → ℝ // Dual E L y} → (W → ℂ) := fun y x => twistedTranslate E y.1 θ x
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (W → ℂ), V = Submodule.span ℂ (Set.range family) := ⟨_, rfl⟩
  obtain ⟨b, hBasisSubset, hSpanEq, hLinearIndependent⟩ := exists_linearIndependent ℂ (Set.range family)
  have hcard : #b < r := by
    by_contra h
    rw [not_lt] at h
    rw [← Cardinal.mk_fin r] at h
    obtain ⟨g⟩ := (Cardinal.le_def _ _).1 h
    choose y hy using fun i => hBasisSubset (g i).2
    obtain ⟨ξ, hξ, hsum⟩ := hRadius (fun i => (y i).1) (fun i => (y i).2)
    apply hξ
    funext i
    refine Fintype.linearIndependent_iff.1 (hLinearIndependent.comp g g.injective) ξ ?_ i
    funext x
    have := hsum x x.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← hy]
    exact this
  have hrank : Module.rank ℂ V < r := by
    rw [hV, ← hSpanEq, rank_span_set hLinearIndependent]
    exact hcard
  have : FiniteDimensional ℂ V :=
    Module.rank_lt_aleph0_iff.1 (hrank.trans (Cardinal.natCast_lt_aleph0))
  have hpos : 0 < Module.finrank ℂ V := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨family ⟨y₀, hy₀⟩, hV ▸ Submodule.subset_span ⟨_, rfl⟩⟩, fun h0 => hθ ?_⟩
    have h := congrFun (congrArg Subtype.val h0) 0
    simpa [family, twistedTranslate, logDeriv2, hIdem4] using h
  refine ⟨Module.finrank ℂ V, hpos, Module.finrank_lt_of_rank_lt hrank, ?_⟩
  intro w hw w' hw' haDual haPrimeAux2
  have hmaps : ∀ u : W, Dual E L u → ∀ F ∈ V, twistedTranslation E W u F ∈ V := by
    intro u hu F hF
    have hle : V ≤ V.comap (twistedTranslation E W u) := by
      rw [hV, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, translationOp_apply_shifted hShiftComp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, dual_add hu y.2⟩, rfl⟩)
    exact hle hF
  have hRestrictDetNeZero : ∀ (u : W) (hu : Dual E L u), LinearMap.det ((twistedTranslation E W u).restrict (hmaps u hu)) ≠ 0 := by
    intro u hu
    have hNegDual : Dual E L ((-u : W) : ι → ℝ) := by
      rw [Submodule.coe_neg]; exact dual_neg hu
    have h : ((twistedTranslation E W u).restrict (hmaps u hu)).comp ((twistedTranslation E W (-u)).restrict (hmaps (-u) hNegDual))
        = LinearMap.id := by
      refine LinearMap.ext fun F => Subtype.ext ?_
      simpa using LinearMap.congr_fun (twistedTranslation_comp_neg hE u) F
    have h' := congrArg LinearMap.det h
    rw [LinearMap.det_comp, LinearMap.det_id] at h'
    exact left_ne_zero_of_mul_eq_one h'
  set a : W := ⟨w, hw⟩
  set a' : W := ⟨w', hw'⟩
  have hcomm : ((twistedTranslation E W a).restrict (hmaps a haDual)).comp ((twistedTranslation E W a').restrict (hmaps a' haPrimeAux2))
      = hIdem4 (logDeriv2 E w' w) • ((twistedTranslation E W a').restrict (hmaps a' haPrimeAux2)).comp
        ((twistedTranslation E W a).restrict (hmaps a haDual)) := by
    refine LinearMap.ext fun F => Subtype.ext ?_
    simpa using LinearMap.congr_fun (translationOp_comm hE a a') F
  have hExpPowFinrankEqOne : hIdem4 (logDeriv2 E w' w) ^ Module.finrank ℂ V = 1 := by
    have h := congrArg LinearMap.det hcomm
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_comp] at h
    have hDetProductNeZero := mul_ne_zero (hRestrictDetNeZero a haDual) (hRestrictDetNeZero a' haPrimeAux2)
    refine mul_right_cancel₀ hDetProductNeZero ?_
    linear_combination -h
  obtain ⟨n, hn⟩ := int_of_expTwoPiI_eq_one ((expTwoPiI_nat_mul _ _).trans hExpPowFinrankEqOne)
  refine ⟨-n, ?_⟩
  rw [blockVector_antisymm2 hE w w', mul_neg, hn]
  push_cast
  ring

end ThetaMatrixArithmetic
