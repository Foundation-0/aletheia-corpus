/- Reading edition
Derives the quotient bounds statement, apparently producing a centralizing element
inverting t, from the exponential lifting hypothesis under the standing structural
assumptions.
-/

import P.PureShimura.S.Sl2TripleExponentialTorusAction
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
section CharacterEstimates
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K]
section str
variable {X Y : SquareMatrix n K} {u0 u1 hLeMul3 : Vec2 n K}
end str
section degree_blockSum_ge
variable {x E F : Vec2 n K} (hDataZ : residualTerm2 L 2 x) (hE : E ∈ wt L x 2) (hF : F ∈ wt L x (-2))
  (hEF : ad L K E *ᵥ F = x)
end degree_blockSum_ge
end CharacterEstimates
theorem projection_bounds_of_exp [PureShimuraBounds2.T.Sc] (hProjBound3 : PureShimura2.PadicLevelBounds.T.NilpotentExpEstimates) : PureShimura2.PadicLevelBounds.T.Sl2CaseConjugateInverse := by
  intro c
  obtain ⟨C, hC⟩ := hProjBound3 c
  refine ⟨0, fun _ _ => ⟨0, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB
  obtain ⟨fieldWitness, -, hex⟩ := hC n L ℚ_[l] (padicVal l) (l ^ β) d.ok.1
  have ty := d.ty.1
  obtain ⟨-, hZCondition, hNormSq, hEF, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, hApprox, hCard⟩ := ty.isBounded_iff2
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨μ, hMuEqPow⟩ : ∃ μ : ℚ_[l], μ = (l : ℚ_[l]) ^ a := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [hMuEqPow]; exact pow_ne_zero _ hl
  have hZAux := ad_E_cube_zero hZ2 hZCondition
  have hZNormSq := ad_F_cube_zero hZ2 hNormSq
  have hExistsGroupE : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = quadExp (ad L ℚ_[l] d.E) c ∧ ExponentVector L (c • d.E) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.E)) := ⟨3, by rw [PureShimura2.L.ad_smul, smul_pow, hZAux, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, PureShimura2.L.ad_smul, exp_eq_quadExp_of_cube_zero hZAux], hg⟩
  have hExistsGroupF : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = quadExp (ad L ℚ_[l] d.F) c ∧ ExponentVector L (c • d.F) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.F)) := ⟨3, by rw [PureShimura2.L.ad_smul, smul_pow, hZNormSq, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, PureShimura2.L.ad_smul, exp_eq_quadExp_of_cube_zero hZNormSq], hg⟩
  choose hInvariant2 hGEq9 using hExistsGroupE
  choose hGenerator hGen11 using hExistsGroupF
  have hGroupEVal : ∀ c, (hInvariant2 c).1 = quadExp (ad L ℚ_[l] d.E) c := fun c => (hGEq9 c).1
  have hGroupFVal : ∀ c, (hGenerator c).1 = quadExp (ad L ℚ_[l] d.F) c := fun c => (hGen11 c).1
  have hGroupEMemClosure : ∀ c, hInvariant2 c ∈ generatedGroup L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (hGEq9 c).2⟩
  have mF : ∀ c, hGenerator c ∈ generatedGroup L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (hGen11 c).2⟩
  have hT : d.t₀ = hInvariant2 μ * hGenerator (-μ⁻¹) * hInvariant2 μ * hInvariant2 (-1) * hGenerator 1 * hInvariant2 (-1) := by
    refine Units.ext ?_
    simp only [Units.val_mul, hGroupEVal, hGroupFVal]
    refine matrix_ext_on_weights hZ2 fun i hi y hy => ?_
    rw [d.tt.2.2 i y hy]
    change _ = sl2TorusElement (ad L _ d.E) (ad L _ d.F) μ *ᵥ y
    rw [torusElement_acts_by_power hZ2 hZCondition hNormSq hEF hμ hi hy, hMuEqPow, ← _root_.zpow_natCast, ← _root_.zpow_mul]
  have hTMemClosure : t ∈ generatedGroup L ℚ_[l] := by
    rw [d.tt.2.1 hB, hT]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (hGroupEMemClosure _) (mF _)) (hGroupEMemClosure _)) (hGroupEMemClosure _)) (mF _)) (hGroupEMemClosure _)
  obtain ⟨s, hs⟩ : ∃ s, s = hInvariant2 1 * hGenerator (-1) * hInvariant2 1 := ⟨_, rfl⟩
  have hsG : s ∈ G L ℚ_[l] := fieldWitness (by rw [hs]; exact mul_mem (mul_mem (hGroupEMemClosure _) (mF _)) (hGroupEMemClosure _))
  have hSValProduct : s.1 = quadExp (ad L ℚ_[l] d.E) 1 * quadExp (ad L ℚ_[l] d.F) (-1) * quadExp (ad L ℚ_[l] d.E) 1 := by
    rw [hs]; simp only [Units.val_mul, hGroupEVal, hGroupFVal]
  have hAdEXEqNegTwoE : ad L ℚ_[l] d.E *ᵥ d.x = -((2 : ℚ_[l]) • d.E) := by
    rw [PureShimura2.L.ad_mul_vec_antisymm, mem_wt_iff3.1 hZCondition]; norm_num
  have hXE : ad L ℚ_[l] d.E *ᵥ d.E = 0 := PureShimura2.L.ad_mulVec_self _
  have hAdFXEqTwoF : ad L ℚ_[l] d.F *ᵥ d.x = (2 : ℚ_[l]) • d.F := by
    rw [PureShimura2.L.ad_mul_vec_antisymm, mem_wt_iff3.1 hNormSq]; norm_num
  have hYE : ad L ℚ_[l] d.F *ᵥ d.E = -d.x := by rw [PureShimura2.L.ad_mul_vec_antisymm, hEF]
  have hAdFFZero : ad L ℚ_[l] d.F *ᵥ d.F = 0 := PureShimura2.L.ad_mulVec_self _
  have hsx : s.1 *ᵥ d.x = -d.x := by
    have s1 : quadExp (ad L ℚ_[l] d.E) 1 *ᵥ d.x = d.x - (2 : ℚ_[l]) • d.E := by
      rw [quadExp_mulVec]; simp only [hAdEXEqNegTwoE, hXE, mulVec_neg, mulVec_smul, smul_zero, neg_zero]; module
    have s2 : quadExp (ad L ℚ_[l] d.F) (-1) *ᵥ (d.x - (2 : ℚ_[l]) • d.E) = -d.x - (2 : ℚ_[l]) • d.E := by
      rw [quadExp_mulVec]; simp only [mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, hAdFXEqTwoF, hYE, hAdFFZero, smul_zero]; module
    have hAdEAction : quadExp (ad L ℚ_[l] d.E) 1 *ᵥ (-d.x - (2 : ℚ_[l]) • d.E) = -d.x := by
      rw [quadExp_mulVec]; simp only [mulVec_sub, mulVec_neg, mulVec_smul, hAdEXEqNegTwoE, hXE, smul_zero, neg_zero, sub_zero]; module
    rw [hSValProduct, ← mulVec_mulVec, ← mulVec_mulVec, s1, s2, hAdEAction]
  have hHs : PureShimura2.L.harm L s.1 := hsG.1.1
  have hSReversesWeight : ∀ {i : ℤ} {y : Vec2 n ℚ_[l]}, y ∈ wt L d.x i → s.1 *ᵥ y ∈ wt L d.x (-i) := fun {i y} hy => by
    have e := congrArg (· *ᵥ y) (hHs d.x)
    simp only [← mulVec_mulVec, hsx, PureShimura2.L.ad_neg, neg_mulVec, mem_wt_iff3.1 hy, mulVec_smul] at e
    rw [mem_wt_iff3, Int.cast_neg, neg_smul, e, neg_neg]
  have hAdEKillsH : ad L ℚ_[l] d.E *ᵥ d.h = 0 := by rw [PureShimura2.L.ad_mul_vec_antisymm, mem_wt_iff3.1 hApprox]; simp
  have hAdFKillsH : ad L ℚ_[l] d.F *ᵥ d.h = 0 := by rw [PureShimura2.L.ad_mul_vec_antisymm, mem_wt_iff3.1 hCard]; simp
  have hSFixesH : s.1 *ᵥ d.h = d.h := by
    rw [hSValProduct, ← mulVec_mulVec, ← mulVec_mulVec, quadExp_mulVec_of_kernel hAdEKillsH, quadExp_mulVec_of_kernel hAdFKillsH, quadExp_mulVec_of_kernel hAdEKillsH]
  have hSMemStabilizer : s ∈ vecStabilizer d.h := ⟨hSFixesH, by
    change (s⁻¹).1 *ᵥ d.h = d.h
    conv_lhs => rw [← hSFixesH]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  have hProjFixesE : d.e₁ *ᵥ d.E = d.E := by
    rw [← ty.mem.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hProjFixesF : d.e₁ *ᵥ d.F = d.F := by
    rw [← ty.mem.2.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hXe : ad L ℚ_[l] d.E * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, ad_mul_central_fix d.cut.1 hProjFixesE, sub_self]
  have hAdFKillsComplement : ad L ℚ_[l] d.F * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, ad_mul_central_fix d.cut.1 hProjFixesF, sub_self]
  have hSFixesComplement : s.1 * (1 - d.e₁) = 1 - d.e₁ := by
    rw [hSValProduct, mul_assoc, mul_assoc, quadExp_mul_of_mul_zero hXe, quadExp_mul_of_mul_zero hAdFKillsComplement, quadExp_mul_of_mul_zero hXe]
  have hsδ : s ∈ genericFiberMap {δ.1} := (d.ww.2.2 s hsG).1 hSFixesComplement hSMemStabilizer
  have hWPreservesBracket : PureShimura2.L.harm L w.1 := d.ww.1.1.1
  have hWFixesE : w.1 *ᵥ d.E = d.E := by rw [← ty.mem.2.1, mulVec_mulVec, d.ww.2.1]
  have hWFixesF : w.1 *ᵥ d.F = d.F := by rw [← ty.mem.2.2.1, mulVec_mulVec, d.ww.2.1]
  have hWCommutesAdE : Commute w.1 (ad L ℚ_[l] d.E) := by
    show w.1 * ad L ℚ_[l] d.E = ad L ℚ_[l] d.E * w.1
    rw [hWPreservesBracket d.E, hWFixesE]
  have hWCommutesAdF : Commute w.1 (ad L ℚ_[l] d.F) := by
    show w.1 * ad L ℚ_[l] d.F = ad L ℚ_[l] d.F * w.1
    rw [hWPreservesBracket d.F, hWFixesF]
  have hws : Commute w.1 s.1 := by
    rw [hSValProduct]; exact ((commute_quadExp hWCommutesAdE 1).mul_right (commute_quadExp hWCommutesAdF (-1))).mul_right (commute_quadExp hWCommutesAdE 1)
  have hSMemPairCentralizer : s ∈ genericFiberMap {δ.1, w.1} := by
    obtain ⟨h1, h2⟩ := hsδ
    have hSMemDeltaCentralizer : (s : SquareMatrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h1
    have h2' : ((s⁻¹ : GL (Fin n) ℚ_[l]) : SquareMatrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h2
    refine ⟨show (s : SquareMatrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_,
      show ((s⁻¹ : GL (Fin n) ℚ_[l]) : SquareMatrix n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_⟩
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 hSMemDeltaCentralizer _ (Set.mem_singleton _)
      · exact hws.eq
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h2' _ (Set.mem_singleton _)
      · exact hws.units_inv_right.eq
  refine ⟨hTMemClosure, s, ⟨hsG, hSMemPairCentralizer⟩, ?_⟩
  rw [d.tt.2.1 hB, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  simp only [Units.val_mul]
  refine matrix_ext_on_weights hZ2 fun i _ y hy => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, d.tt.2.2 i y hy, mulVec_smul, mulVec_smul, d.tt.2.2 (-i) _ (hSReversesWeight hy),
    smul_smul, ← _root_.zpow_add₀ hl, show (a : ℤ) * i + a * -i = 0 by ring, _root_.zpow_zero, one_smul]
end PureShimura2.PadicLevelBounds
