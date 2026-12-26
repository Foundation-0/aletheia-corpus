/- Reading edition
Studies projectors onto lower weight filtrations of a semisimple element, minimal
valuation bounds and contraction arguments, then combines reduction, exponential and
unipotent inputs to obtain modular realizations.
-/

import Mathlib
import P.PureShimura.P.PadicLieGroupUnipotentApproximationFramework
import P.PureShimura.U.UnipotentWordsInWeightFiltrations

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix

section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem exists_min_bound (x : Vec2 n K) : ∃ s, 0 ≤ s ∧ logT v s x ∧ ∀ t, 0 ≤ t → logT v t x → s ≤ t := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨0, le_rfl, fun i => isEmptyElim i, fun t ht _ => ht⟩
  · obtain ⟨k, hk⟩ := Finite.exists_max (fun i => v.ν (x i))
    exact ⟨v.ν (x k), v.ν.nonneg _, hk, fun t _ h => h k⟩

theorem eq_zero_of_contracting_bound {z : Vec2 n K} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1) (h : ∀ s, 0 ≤ s → logT v s z → logT v (ε * s) z) :
    z = 0 := by
  obtain ⟨s, s0, hs, hSpec49⟩ := exists_min_bound v z
  have hs0 : s = 0 := by
    have := hSpec49 _ (mul_nonneg hε0 s0) (h s s0 hs); nlinarith
  funext i
  have := hs i
  rw [hs0] at this
  exact v.ν.eq_zero.1 (le_antisymm this (v.ν.nonneg _))

theorem lowerProj_fix_lo {h : Vec2 n K} {π : SquareMatrix n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    {y : Vec2 n K} (hy : y ∈ lo L h i) : π *ᵥ y = y := by
  have key : lo L h i ≤ LinearMap.ker (π.mulVecLin - LinearMap.id) :=
    iSup₂_le fun j hj x hx => by simp [LinearMap.mem_ker, sub_eq_zero, (hπ j x hx).1 hj]
  have := key hy
  simpa [sub_eq_zero] using this

theorem lowerProj_mem_lo {c : ℕ} {h : Vec2 n K} {π : SquareMatrix n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    (hz : residualTerm2 L c h) (x : Vec2 n K) : π *ᵥ x ∈ lo L h i := by
  have key : (⊤ : Submodule K (Vec2 n K)) ≤ (lo L h i).comap π.mulVecLin := by
    refine hz.symm.le.trans (iSup₂_le fun j _ y hy => ?_)
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    by_cases hj : j ≤ i
    · rw [(hπ j y hy).1 hj]; exact lo_mono L h hj (wt_le_lo L h j hy)
    · rw [(hπ j y hy).2 hj]; exact Submodule.zero_mem _
  exact key Submodule.mem_top

theorem sub_lowerProj_mem_lo_neg {c : ℕ} {h : Vec2 n K} {π : SquareMatrix n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    (hz : residualTerm2 L c h) (x : Vec2 n K) : x - π *ᵥ x ∈ lo L (-h) (-i - 1) := by
  have key : (⊤ : Submodule K (Vec2 n K)) ≤ (lo L (-h) (-i - 1)).comap (LinearMap.id - π.mulVecLin) := by
    refine hz.symm.le.trans (iSup₂_le fun j _ y hy => ?_)
    simp only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply, Matrix.mulVecLin_apply]
    by_cases hj : j ≤ i
    · rw [(hπ j y hy).1 hj, sub_self]; exact Submodule.zero_mem _
    · rw [(hπ j y hy).2 hj, sub_zero]
      have : y ∈ wt L (-h) (-j) := by rw [wt_neg_eq, neg_neg]; exact hy
      exact lo_mono L (-h) (by omega) (wt_le_lo L (-h) _ this)
  have := key (Submodule.mem_top (x := x))
  simpa using this

theorem lowerProj_idem {c : ℕ} {h : Vec2 n K} {π : SquareMatrix n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    (hz : residualTerm2 L c h) (x : Vec2 n K) : π *ᵥ (π *ᵥ x) = π *ᵥ x := lowerProj_fix_lo L hπ (lowerProj_mem_lo L hπ hz x)

omit [CharZero K] in
theorem matBound_one_sub {π : SquareMatrix n K} {B : ℝ} (hb : RationalPeriodMap v B π) (hB : 1 ≤ B) : RationalPeriodMap v B (1 - π) := by
  rw [sub_eq_add_neg]
  exact RationalPeriodMap.add (matrix_bound_mono v entryBound_one hB) (fun j k => by simpa [AbsoluteValue.map_neg] using hb j k)

theorem eq_zero_of_proj_zero_close {h : Vec2 n K} {π : SquareMatrix n K} {i : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ Set.Iic i → π *ᵥ y = y) ∧ (j ∉ Set.Iic i → π *ᵥ y = 0))
    {B : ℝ} (hb : RationalPeriodMap v B π) (hB : 1 ≤ B) {z : Vec2 n K} (hKernel9 : π *ᵥ z = 0) {ρ : ℝ} (hRhoNonneg10 : 0 ≤ ρ) (hρ : B * ρ < 1)
    (hn : ∀ s, 0 ≤ s → logT v s z → ∃ y ∈ lo L h i, logT v (ρ * s) (z - y)) : z = 0 :=
  eq_zero_of_contracting_bound v (mul_nonneg (by linarith) hRhoNonneg10) hρ fun s s0 hs => by
    obtain ⟨y, hy, h2⟩ := hn s s0 hs
    have e : (1 - π) *ᵥ (z - y) = z := by
      rw [sub_mulVec, one_mulVec, mulVec_sub, hKernel9, lowerProj_fix_lo L hπ hy]; abel
    have := (matBound_one_sub v hb hB).mul_vec_eq_of_cm_fixed_torsion h2 (by linarith) (mul_nonneg hRhoNonneg10 s0)
    rw [e, ← mul_assoc] at this; exact this

omit [CharZero K] in
theorem matBound_one_of_near_one {u : SquareMatrix n K} {δ : ℝ} (h : RationalPeriodMap v δ (u - 1)) (hδ : δ ≤ 1) : RationalPeriodMap v 1 u := by
  have : u = (u - 1) + 1 := by abel
  rw [this]; exact RationalPeriodMap.add (matrix_bound_mono v h hδ) entryBound_one

theorem unipotentProduct_mono {c : ℕ} {V : Submodule K (Vec2 n K)} {h : Vec2 n K} {r r' : ℝ} {u : GL (Fin n) K}
    (hu : UniformResiduesBelowDepth L v c V h r u) (hr : r ≤ r') : UniformResiduesBelowDepth L v c V h r' u := by
  obtain ⟨s, h1, h2, h3⟩ := hu; exact ⟨s, h1, h2, word_bound_mono L v h3 hr⟩
end

theorem modular_realizations_of_inputs2 (hG : GoodReductionBound2) (hE : NilpotentExpEstimates) (hU : UnipotentWordTranslation) : hasModularRealizations := by
  intro c
  obtain ⟨gBound, hGBound⟩ := hG c
  obtain ⟨eBound, hCE⟩ := hE c
  obtain ⟨uBound, hUBound2⟩ := hU c
  refine ⟨2 * uBound + 2 * gBound + 2, ?_⟩
  intro n L K _ _ v b hValid V h r Q I hz hh hV hHMemV h0 hIndexCondition hZeroMem hQ
  have hb := one_le_of_within_bounds L v hValid
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hle : ∀ k ≤ 2 * uBound + 2 * gBound + 2, b ^ k * r < 1 := fun k hk =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) h0) hIndexCondition
  have hGEstimate := hGBound n L K v b hValid h hz hh
  obtain ⟨hGroupUnits, -, -⟩ := hCE n L K v b hValid
  have hAdPreservesV : ∀ x ∈ V, ad L K h *ᵥ x ∈ V := fun x hx => hV h hHMemV x hx
  obtain ⟨piZero, hPiZeroImage, hPiZeroKernel, hPiZeroMap⟩ := hGEstimate (Set.Iic 0)
  obtain ⟨hQZeroLeV, -, hQZeroApprox, hQZeroFinrank⟩ := hQ 0 hZeroMem
  let f : Q 0 →ₗ[K] (V ⊓ lo L h 0 : Submodule K (Vec2 n K)) :=
    { toFun := fun x => ⟨piZero *ᵥ x.1, adjoin_mulVec_mem hAdPreservesV hPiZeroImage (hQZeroLeV x.2), lowerProj_mem_lo L hPiZeroMap hz _⟩
      map_add' := fun x y => by ext1; simp [mulVec_add]
      map_smul' := fun a x => by ext1; simp [mulVec_smul] }
  have finj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : piZero *ᵥ x.1 = 0 := congrArg Subtype.val hx
    have : x.1 = 0 := eq_zero_of_proj_zero_close L v hPiZeroMap hPiZeroKernel (hp gBound) hx' h0 (hle gBound (by omega))
      (fun s s0 hs => by obtain ⟨y, hy, -, hy2⟩ := hQZeroApprox x.1 x.2 s s0 hs; exact ⟨y, hy, hy2⟩)
    exact Subtype.ext this
  have hFSurjective : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective finj) hQZeroFinrank)).1 finj
  have hHMemInf : h ∈ V ⊓ lo L h 0 := ⟨hHMemV, wt_le_lo L h 0 ((mem_wt_iff4 L).2 (by rw [PureShimura2.L.ad_mulVec_self]; simp))⟩
  obtain ⟨q0, hFQZero⟩ := hFSurjective ⟨h, hHMemInf⟩
  have hPiZeroQEqH : piZero *ᵥ q0.1 = h := congrArg Subtype.val hFQZero
  set m := q0.1 - h with hm
  have hMMemV : m ∈ V := V.sub_mem (hQZeroLeV q0.2) hHMemV
  have hMMemLo : m ∈ lo L (-h) (-1) := by
    have := sub_lowerProj_mem_lo_neg L hPiZeroMap hz q0.1; rw [hPiZeroQEqH] at this; simpa using this
  have hmb : logT v (b ^ (gBound + 1) * r) m := by
    obtain ⟨s, s0, hs, hSpec49⟩ := exists_min_bound v q0.1
    obtain ⟨y, hy, -, hy2⟩ := hQZeroApprox q0.1 q0.2 s s0 hs
    have hMComplement : m = (1 - piZero) *ᵥ (q0.1 - y) := by
      rw [sub_mulVec, one_mulVec, mulVec_sub, hPiZeroQEqH, lowerProj_fix_lo L hPiZeroMap hy, hm]; abel
    have hm1 : logT v (b ^ gBound * (r * s)) m := by
      rw [hMComplement]; exact (matBound_one_sub v hPiZeroKernel (hp gBound)).mul_vec_eq_of_cm_fixed_torsion hy2 (hp0 _) (mul_nonneg h0 s0)
    have hSLeB : s ≤ b := by
      have hq : logT v (max b (b ^ gBound * (r * s))) q0.1 := by
        have : q0.1 = h + m := by rw [hm]; abel
        rw [this]
        exact logT.add (vec_bound_mono v hh (le_max_left _ _)) (vec_bound_mono v hm1 (le_max_right _ _))
      have := hSpec49 _ (le_trans (by linarith) (le_max_left _ _)) hq
      rcases le_total b (b ^ gBound * (r * s)) with hc | hc
      · rw [max_eq_right hc] at this
        have hlt := hle gBound (by omega)
        nlinarith
      · rw [max_eq_left hc] at this; exact this
    refine vec_bound_mono v hm1 ?_
    calc b ^ gBound * (r * s) ≤ b ^ gBound * (r * b) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSLeB h0) (hp0 gBound)
      _ = b ^ (gBound + 1) * r := by ring
  set scaledRadius := b ^ (gBound + 1) * r with hrm
  have hScaledRadiusNonneg : 0 ≤ scaledRadius := mul_nonneg (hp0 _) h0
  have hScaledRadiusBound : ∀ k ≤ 2 * uBound + gBound + 1, b ^ k * scaledRadius ≤ b := by
    intro k hk
    have : b ^ k * scaledRadius = b ^ (k + gBound + 1) * r := by rw [hrm]; ring
    rw [this]; linarith [hle (k + gBound + 1) (by omega)]
  obtain ⟨hA, -⟩ := hUBound2 n L K v b hValid V h scaledRadius hz hh hV hHMemV hScaledRadiusNonneg (by simpa using hScaledRadiusBound 0 (by omega))
  obtain ⟨u, hu1, hu2⟩ := hA m ⟨hMMemV, hMMemLo⟩ hmb
  have hB := (hUBound2 n L K v b hValid V h (b ^ uBound * scaledRadius) hz hh hV hHMemV (mul_nonneg (hp0 _) hScaledRadiusNonneg) (hScaledRadiusBound uBound (by omega))).2
  obtain ⟨huG, hUBound, hInvUMemB, -, -, -⟩ := hB u hu1
  obtain ⟨-, hInvUBound, -, hInvUAux, -, -⟩ := hB u⁻¹ hInvUMemB
  set δ := b ^ uBound * (b ^ uBound * scaledRadius) with hδ
  have hDeltaEq : δ = b ^ (2 * uBound + gBound + 1) * r := by rw [hδ, hrm]; ring
  have hDeltaNonneg : 0 ≤ δ := by rw [hDeltaEq]; exact mul_nonneg (hp0 _) h0
  have hδ1 : δ ≤ 1 := by rw [hDeltaEq]; linarith [hle (2 * uBound + gBound + 1) (by omega)]
  have hRLeDelta : r ≤ δ := by rw [hDeltaEq]; nlinarith [hp (2 * uBound + gBound + 1)]
  have hPowMulDeltaLtOne : b ^ gBound * δ < 1 := by
    rw [hDeltaEq, ← mul_assoc, ← pow_add]; exact hle _ (by omega)
  have hUUnitBound : RationalPeriodMap v 1 u.1 := matBound_one_of_near_one v hUBound hδ1
  have hInvUUnitBound : RationalPeriodMap v 1 (u⁻¹).1 := matBound_one_of_near_one v hInvUBound hδ1
  have hInvUProperty : PureShimura2.L.harm L (u⁻¹).1 := ((Submonoid.mem_units_iff _ _).1 (hGroupUnits ((generatedGroup L K).inv_mem huG)).1).1
  refine ⟨u, unipotentProduct_mono L v hu1 ?_, fun i hi => ?_⟩
  · have : b ^ uBound * scaledRadius = b ^ (uBound + gBound + 1) * r := by rw [hrm]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀        hb (by omega)) h0
  obtain ⟨hQiLeV, hQiAux, hQiApprox, hQiFinrank⟩ := hQ i hi
  obtain ⟨πi, hPiImage, hPiKernel, hPiMap⟩ := hGEstimate (Set.Iic i)
  set W := (Q i).map (u⁻¹).1.mulVecLin with hW
  have hMemWIff : ∀ x, x ∈ W ↔ u.1 *ᵥ x ∈ Q i := by
    intro x; constructor
    · rintro ⟨q, hq, rfl⟩; simpa [mulVec_mulVec] using hq
    · intro hx; exact ⟨u.1 *ᵥ x, hx, by simp [mulVec_mulVec]⟩
  have hWV : W ≤ V := by
    intro x hx
    rw [hMemWIff] at hx
    have : x = (u⁻¹).1 *ᵥ (u.1 *ᵥ x) := by simp [mulVec_mulVec]
    rw [this, ← hInvUAux]
    exact Submodule.mem_map_of_mem (hQiLeV hx)
  have hInvUQEqH : (u⁻¹).1 *ᵥ q0.1 = h := by
    have : q0.1 = u.1 *ᵥ h := by rw [hu2, hm]; abel
    rw [this, mulVec_mulVec]; simp
  have hAdPreservesW : ∀ x ∈ W, ad L K h *ᵥ x ∈ W := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hx
    refine ⟨ad L K q0.1 *ᵥ q, hQiAux q0.1 q0.2 q hq, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [← hInvUQEqH, mulVec_mulVec, hInvUProperty q0.1, ← mulVec_mulVec]
  have hWLeLo : W ≤ lo L h i := by
    intro x hx
    have hpx : πi *ᵥ x ∈ W := adjoin_mulVec_mem hAdPreservesW hPiImage hx
    have hDiffMemW : x - πi *ᵥ x ∈ W := W.sub_mem hx hpx
    have hKernel9 : πi *ᵥ (x - πi *ᵥ x) = 0 := by rw [mulVec_sub, lowerProj_idem L hPiMap hz, sub_self]
    have hDiffZero : x - πi *ᵥ x = 0 := by
      refine eq_zero_of_proj_zero_close L v hPiMap hPiKernel (hp gBound) hKernel9 hDeltaNonneg hPowMulDeltaLtOne (fun s s0 hs => ?_)
      have hq := (hMemWIff _).1 hDiffMemW
      have hsq : logT v s (u.1 *ᵥ (x - πi *ᵥ x)) := by simpa using hUUnitBound.mul_vec_eq_of_cm_fixed_torsion hs zero_le_one s0
      obtain ⟨y, hy, hYAux, hy2⟩ := hQiApprox _ hq s s0 hsq
      refine ⟨y, hy, ?_⟩
      have e : x - πi *ᵥ x - y = (u⁻¹).1 *ᵥ (u.1 *ᵥ (x - πi *ᵥ x) - y) + ((u⁻¹).1 - 1) *ᵥ y := by
        rw [mulVec_sub, mulVec_mulVec, sub_mulVec, one_mulVec]
        simp only [Units.inv_mul, one_mulVec]; abel
      rw [e]
      refine logT.add (vec_bound_mono v (hInvUUnitBound.mul_vec_eq_of_cm_fixed_torsion hy2 zero_le_one (mul_nonneg h0 s0)) ?_) (hInvUBound.mul_vec_eq_of_cm_fixed_torsion hYAux hDeltaNonneg s0)
      nlinarith
    have : x = πi *ᵥ x := by rw [← sub_eq_zero]; exact hDiffZero
    rw [this]; exact lowerProj_mem_lo L hPiMap hz _
  have hinj : Function.Injective (u⁻¹).1.mulVecLin := fun a b hab => by
    have := congrArg (u.1 *ᵥ ·) hab
    simpa [mulVec_mulVec] using this
  have hfin : Module.finrank K W = Module.finrank K (Q i) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (Q i))).symm
  have hWEqInf : W = V ⊓ lo L h i := Submodule.eq_of_le_of_finrank_le (le_inf hWV hWLeLo) (hQiFinrank.trans hfin.ge)
  rw [← hWEqInf, hW, ← Submodule.map_comp]
  have : u.1.mulVecLin ∘ₗ (u⁻¹).1.mulVecLin = LinearMap.id := LinearMap.ext fun x => by simp [mulVec_mulVec]
  rw [this, Submodule.map_id]

theorem hasModularRealizations_holds : hasModularRealizations := modular_realizations_of_inputs2 good_reduction_bound_holds2 unipotent_exponential_bounds unipotent_word_reach

end PureShimura2.PadicLevelBounds
