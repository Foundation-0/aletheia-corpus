import Mathlib
import AbelianVarieties.IsogenyEstimate.Assembly.CoreEmbedding
import AbelianVarieties.IsogenyEstimate.Assembly.CorePlace
import AbelianVarieties.IsogenyEstimate.Assembly.RadicalBoundFromPlaces
import AbelianVarieties.IsogenyEstimate.Assembly.CyclicSubgroupBoundExplicit
import AbelianVarieties.IsogenyEstimate.Assembly.NormalClosureSymmetricSums
import AbelianVarieties.IsogenyEstimate.Assembly.Inertia
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Frame
import AbelianVarieties.IsogenyEstimate.Velu.Main
import AbelianVarieties.IsogenyEstimate.Velu.VeluHeight
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Places

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F.PlaceAboveOnePrime

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section


def Pack {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (y0 : Fin 5 → E) (Mk p : ℕ) : Prop :=
  τ (y0 0) ≠ ι (y0 0) ∧ ∃ w0 : HeightOneSpectrum (𝓞 (EmbeddingCompositum₃ ι τ)), (p : 𝓞 (EmbeddingCompositum₃ ι τ)) ∈ w0.asIdeal ∧
    Real.log p ≤ Real.log (Core.finitePlaceAbs w0 (EmbeddingCompositum₃.right ι τ (y0 0) - EmbeddingCompositum₃.left ι τ (y0 0)))⁻¹ ∧
    ∀ k ≤ Mk, Core.Taylor w0 (fun i => EmbeddingCompositum₃.left ι τ (y0 i)) (fun i => EmbeddingCompositum₃.right ι τ (y0 i)) k

theorem velu_mem_subfield {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om] (S : Subfield Om) (l : Om)
    (C : AddSubgroup (Leg l).toAffine.Point) (hl : l ∈ S) (hsx : sx l C ∈ S) (ht1 : t1 l C ∈ S)
    (ht2 : t2 l C ∈ S) (i : Fin 5) : vel l C i ∈ S := by
  have hn : ∀ n : ℕ, (n : Om) ∈ S := fun n => natCast_mem S n
  have ha2 : a2 l ∈ S := by unfold a2; exact neg_mem (add_mem (one_mem S) hl)
  fin_cases i
  · exact hl
  · show a l ∈ S
    unfold a
    exact div_mem (one_mem S) (mul_mem (mul_mem (by exact_mod_cast hn 2) hl) (sub_mem hl (one_mem S)))
  · show P l C ∈ S
    unfold P p
    exact add_mem (div_mem (sub_mem (div_mem ha2 (by exact_mod_cast hn 3)) hsx) (hn _)) hl
  · show Q l C ∈ S
    unfold Q
    refine div_mem (sub_mem (pow_mem ha2 2) (mul_mem (by exact_mod_cast hn 3)
      (sub_mem hl (mul_mem (by exact_mod_cast hn 5) ht1)))) (mul_mem (by exact_mod_cast hn 9) (pow_mem (hn _) 2))
  · show R l C ∈ S
    unfold R
    have h2 : (2 : Om) ∈ S := by exact_mod_cast hn 2
    have h3 : (3 : Om) ∈ S := by exact_mod_cast hn 3
    have h4 : (4 : Om) ∈ S := by exact_mod_cast hn 4
    have h5 : (5 : Om) ∈ S := by exact_mod_cast hn 5
    have h7 : (7 : Om) ∈ S := by exact_mod_cast hn 7
    have h27 : (27 : Om) ∈ S := by exact_mod_cast hn 27
    have hl5 : l - 5 * t1 l C ∈ S := sub_mem hl (mul_mem h5 ht1)
    refine div_mem (add_mem (sub_mem (div_mem (mul_mem h2 (pow_mem ha2 3)) h27)
      (div_mem (mul_mem ha2 hl5) h3)) (sub_mem (mul_mem (mul_mem (neg_mem h4) ha2) ht1) (mul_mem h7 ht2)))
      (mul_mem h2 (pow_mem (hn _) 3))

theorem F2core_of (hCore : Core.Core) (hL3 : IsogenyEstimate.L.L3) (hPD : G.PlaceDown) : F2core := by
  intro K _ _ W _ N T hS hN5 fr Kk hKk
  by_cases h1 : hgt fr.lam ≤ (Core.PowerBoundConstant Kk : ℝ)
  · exact Or.inl h1
  by_cases h2 : (N : ℝ) ≤ 16 * (Core.PowerBoundConstant Kk : ℝ) ^ 9
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  intro Ps hPs
  have hN : 0 < N := hS.1
  obtain ⟨hNF, hGal, hsub, hfr⟩ := IsogenyEstimate.F.torsionFieldDescent_holds K W N T hS fr
  obtain ⟨hl, TL, hTLord, hx, hy⟩ := hfr fr (Set.mem_insert _ _)
  let _ : NumberField (FrameNormalClosure fr T) := hNF
  have _ : IsGalois ℚ (FrameNormalClosure fr T) := hGal
  let ι : TwoTorsionField W →+* FrameNormalClosure fr T :=
    (algebraMap (TwoTorsionField W) (AlgebraicClosure K)).codRestrict (FrameNormalClosure fr T) (fun x => hsub x x.2)
  let φ : FrameNormalClosure fr T →+* AlgebraicClosure K := algebraMap (FrameNormalClosure fr T) (AlgebraicClosure K)
  have hadd : ∀ P Q : Pt W, fr.pt (P + Q) = fr.pt P + fr.pt Q := (IsogenyEstimate.C.frameMapsToLegendre_holds K W fr).2.1
  let ptH : Pt W →+ (Leg fr.lam).toAffine.Point := AddMonoidHom.mk' fr.pt hadd
  have hptinj : Function.Injective fr.pt := (IsogenyEstimate.C.frameMapsToLegendre_holds K W fr).2.2.1
  have hordpt : addOrderOf (fr.pt T) = N := by
    have := addOrderOf_injective ptH hptinj T
    rw [← hS.2.1]; exact this
  obtain ⟨m, hm, hms⟩ := IsogenyEstimate.C.legendre_fieldMap_injective_addHom (FrameNormalClosure fr T) (AlgebraicClosure K) φ ⟨fr.lam, hl⟩
  have hmT : m TL = fr.pt T := by
    have hordm : addOrderOf (m TL) = N := by rw [addOrderOf_injective m hm TL, hTLord]
    revert hx hy hordm
    rcases TL with _ | ⟨x, y, hxy⟩
    · intro _ _ hordm
      change addOrderOf (m 0) = N at hordm
      change m 0 = fr.pt T
      rw [map_zero] at hordm ⊢
      have hN1 : N = 1 := by rw [← hordm, addOrderOf_zero]
      rw [hN1] at hordpt
      exact (AddMonoid.addOrderOf_eq_one_iff.mp hordpt).symm
    · intro hx hy _
      obtain ⟨h', hm'⟩ := hms x y hxy
      rw [hm']
      revert hx hy hordpt
      rcases fr.pt T with _ | ⟨x', y', hxy'⟩
      · intro hordpt _ _
        exfalso
        change addOrderOf (0 : (Leg fr.lam).toAffine.Point) = N at hordpt
        rw [addOrderOf_zero] at hordpt
        rw [← hordpt] at hTLord
        exact Point.some_ne_zero hxy (AddMonoid.addOrderOf_eq_one_iff.mp hTLord)
      · intro _ hx hy
        have hx' : φ x = x' := hx
        have hy' : φ y = y' := hy
        subst hx' hy'
        rfl
  rcases TL with _ | ⟨x1, y1, h⟩
  · exfalso
    change addOrderOf (0 : (Leg (⟨fr.lam, hl⟩ : FrameNormalClosure fr T)).toAffine.Point) = N at hTLord
    rw [addOrderOf_zero] at hTLord
    omega
  let lL : FrameNormalClosure fr T := ⟨fr.lam, hl⟩
  let C := AddSubgroup.zmultiples (Point.some x1 y1 h)
  have hcardC : Nat.card C = N := by rw [Nat.card_zmultiples, hTLord]
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have hl0 : lL ≠ 0 := fun h0 => (IsogenyEstimate.C.frameParameterNeZeroOne_holds K W fr).1 (congrArg Subtype.val h0)
  have hl1 : lL ≠ 1 := fun h0 => (IsogenyEstimate.C.frameParameterNeZeroOne_holds K W fr).2 (congrArg Subtype.val h0)
  have hvel : ∀ i, φ (vel lL C i) = vel fr.lam (fr.CyclicSubgroupTorsion N T N) i := by
    intro i
    have := (IsogenyEstimate.F.veluCommutesFieldMap_holds (FrameNormalClosure fr T) (AlgebraicClosure K) φ lL m hms C).2.1 i
    rw [AddMonoidHom.map_zmultiples, hmT] at this
    rw [← this]
    show _ = vel fr.lam (AddSubgroup.zmultiples (fr.pt ((N / N) • T))) i
    rw [Nat.div_self hN, one_smul]
    rfl
  have hcoef : ∀ g0 : (TwoTorsionField W)[X], ∀ i, (g0.map (algebraMap (TwoTorsionField W) (AlgebraicClosure K))).coeff i ∈ TwoTorsionField W :=
    fun g0 i => by rw [Polynomial.coeff_map]; exact (g0.coeff i).2
  have hf : f fr.lam = (f fr.lamInTwoTorsionField).map (algebraMap (TwoTorsionField W) (AlgebraicClosure K)) := by
    unfold f
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
    rfl
  have hsym := IsogenyEstimate.F.symmetricSumMemTwoTorsionField_holds K W N T hS fr N dvd_rfl
  have hsx : sx fr.lam (fr.CyclicSubgroupTorsion N T N) ∈ TwoTorsionField W := by
    have := hsym X (fun i => by
      rw [show (X : (AlgebraicClosure K)[X]) = (X : (TwoTorsionField W)[X]).map (algebraMap _ _) by simp]
      exact hcoef _ i)
    simpa [sx] using this
  have ht1 : t1 fr.lam (fr.CyclicSubgroupTorsion N T N) ∈ TwoTorsionField W := by
    have := hsym (derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map]; exact hcoef _ i)
    simpa [t1] using this
  have ht2 : t2 fr.lam (fr.CyclicSubgroupTorsion N T N) ∈ TwoTorsionField W := by
    have := hsym (2 * f fr.lam + X * derivative (f fr.lam)) (fun i => by
      rw [hf, Polynomial.derivative_map, show (2 * (f fr.lamInTwoTorsionField).map (algebraMap (TwoTorsionField W) (AlgebraicClosure K)) +
          X * ((derivative (f fr.lamInTwoTorsionField)).map (algebraMap (TwoTorsionField W) (AlgebraicClosure K)))) =
          (2 * f fr.lamInTwoTorsionField + X * derivative (f fr.lamInTwoTorsionField)).map (algebraMap (TwoTorsionField W) (AlgebraicClosure K)) by
        simp [Polynomial.map_add, Polynomial.map_mul]]
      exact hcoef _ i)
    simpa [t2] using this
  have hmemK : ∀ i, vel fr.lam (fr.CyclicSubgroupTorsion N T N) i ∈ TwoTorsionField W := fun i =>
    velu_mem_subfield (TwoTorsionField W).toSubfield fr.lam _ fr.lamInTwoTorsionField.2 hsx ht1 ht2 i
  let y0 : Fin 5 → TwoTorsionField W := fun i => ⟨vel fr.lam (fr.CyclicSubgroupTorsion N T N) i, hmemK i⟩
  have hy0 : ∀ i, ι (y0 i) = vel lL C i := fun i => Subtype.ext (hvel i).symm
  have hy00 : y0 0 = fr.lamInTwoTorsionField := Subtype.ext rfl
  have hιl : ι fr.lamInTwoTorsionField = lL := Subtype.ext rfl

  have hyv : (fun i => ι (y0 i)) = vel lL C := funext hy0
  have hgood : Good y0 := (IsogenyEstimate.G.EvalMap_holds (TwoTorsionField W) (FrameNormalClosure fr T) ι y0 0).1.mp (by
    rw [hyv]; exact IsogenyEstimate.V.V5good_holds _ lL hl0 hl1 C)
  have hhgt : ¬ hgt (y0 0) ≤ (Core.PowerBoundConstant Kk : ℝ) := by
    rw [hy00, PlaceBoundDescent.logHeight_lamInTwoTorsionField]; exact h1
  have hleaf : ¬ Core.Leaf y0 (Core.PowerBoundConstant Kk) := by
    intro hL
    have hL' := (IsogenyEstimate.G.EvalMap_holds (TwoTorsionField W) (FrameNormalClosure fr T) ι y0 (Core.PowerBoundConstant Kk)).2.mpr hL
    rw [hyv] at hL'
    have := hL3 (FrameNormalClosure fr T) N (Core.PowerBoundConstant Kk) lL x1 y1 h hl0 hl1 hN5 hTLord hL'
    exact h2 (by exact_mod_cast this)
  have hhL : hgt lL = hgt fr.lam := (IsogenyEstimate.G.absHeightFieldMapInvariant_holds (FrameNormalClosure fr T) (AlgebraicClosure K) φ lL).symm
  have hB : Height.logHeight (G.projectiveSixVector y0) / (Module.finrank ℚ (TwoTorsionField W) : ℝ) ≤
      5 * hgt fr.lam + 25 * Real.log (6 * N) := by
    have h3 := IsogenyEstimate.G.vectorHeightFieldMapInvariant_holds (TwoTorsionField W) (FrameNormalClosure fr T) ι (Fin 6) (G.projectiveSixVector y0) (projectiveSixVector_ne_zero y0)
    rw [projectiveSixVector_map, hyv, one6_vel_eq_oneVelu] at h3
    rw [← h3]
    have h6 := IsogenyEstimate.V.velu_height_bound (FrameNormalClosure fr T) lL hl0 hl1 C
    have hord : ord lL C = N := hcardC
    rw [hord, hhL] at h6
    exact h6
  have key : ∀ p ∈ Ps, ∃ τ : TwoTorsionField W →+* FrameNormalClosure fr T, Pack ι τ y0 (Core.PowerBoundConstant Kk) p := by
    intro p hp
    obtain ⟨hpp, hMp, hp6, hpd, hunit⟩ := hPs p hp
    have hp2 : p ≠ 2 := by rintro rfl; exact hp6 ⟨3 * N, by ring⟩
    rcases IsogenyEstimate.F.F2L_holds (TwoTorsionField W) fr.lamInTwoTorsionField (FrameNormalClosure fr T) ι p hpp hp2 hpd with
      ⟨v, hpv, hbad⟩ | ⟨s, hs, w, hpw, hcong, hin⟩
    · exfalso
      obtain ⟨w0, c, hc, hwc⟩ := hPD (TwoTorsionField W) (FrameNormalClosure fr T) ι v
      have hmem := prime_mem_down ι v w0 c hc hwc p hpv
      obtain ⟨hu1, hu2⟩ := hunit w0 hmem
      obtain ⟨hA1, -⟩ := IsogenyEstimate.G.finitePlaceAbsFacts_holds (TwoTorsionField W) w0
      have e1 : Core.finitePlaceAbs v (ι fr.lamInTwoTorsionField) = 1 := by rw [hwc, (hA1 _).mpr hu1, one_pow]
      have e2 : Core.finitePlaceAbs v (1 - ι fr.lamInTwoTorsionField) = 1 := by
        rw [show (1 : FrameNormalClosure fr T) - ι fr.lamInTwoTorsionField = ι (1 - fr.lamInTwoTorsionField) by rw [map_sub, map_one], hwc,
          (hA1 _).mpr hu2, one_pow]
      rcases hbad with hb | hb
      · exact hb e1
      · exact hb e2
    · rw [hιl] at hs hcong
      obtain ⟨w0, h0a, h0b, h0c⟩ := place_package hPD ι y0 lL x1 y1 h N hN5 hTLord hy0 p hpp hp6
        (Core.PowerBoundConstant Kk) hMp s hs w hpw hcong hin
      refine ⟨(s : FrameNormalClosure fr T →+* FrameNormalClosure fr T).comp ι, ?_, w0, h0a, h0b, h0c⟩
      rw [hy00]
      show s (ι fr.lamInTwoTorsionField) ≠ ι fr.lamInTwoTorsionField
      rw [hιl]
      exact hs
  classical
  let τp : ℕ → (TwoTorsionField W →+* FrameNormalClosure fr T) := fun p => if hp : p ∈ Ps then Classical.choose (key p hp) else ι
  have hτp : ∀ p (hp : p ∈ Ps), Pack ι (τp p) y0 (Core.PowerBoundConstant Kk) p := by
    intro p hp
    have : τp p = Classical.choose (key p hp) := dif_pos hp
    rw [this]
    exact Classical.choose_spec (key p hp)
  have hH0 : 0 ≤ hgt fr.lam := FrameHeightReduction.logHeight_nonneg_of_charZero _
  have hlog0 : 0 ≤ Real.log (6 * N) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
  have hK : (0 : ℝ) < Kk := by exact_mod_cast (show (0 : ℕ) < Kk by omega)
  have hX0 : 0 ≤ (10 * fr.H + 50 * Real.log (6 * N)) / Kk + (Core.PowerBoundConstant Kk : ℝ) := by
    have : 0 ≤ fr.H := by unfold Frame.H; linarith
    positivity
  have hcard : (Ps.image τp).card ≤ Module.finrank ℚ (TwoTorsionField W) := by
    have := Finset.card_le_card_of_injOn (s := Ps.image τp)
      (t := (Finset.univ : Finset (TwoTorsionField W →+* AlgebraicClosure (FrameNormalClosure fr T))))
      (fun τ => (algebraMap (FrameNormalClosure fr T) (AlgebraicClosure (FrameNormalClosure fr T))).comp τ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
        intro a _ b _ hab
        exact RingHom.ext fun x =>
          (algebraMap (FrameNormalClosure fr T) (AlgebraicClosure (FrameNormalClosure fr T))).injective (DFunLike.congr_fun hab x))
    rw [Finset.card_univ, NumberField.Embeddings.card] at this
    exact this
  have hfin := fiber_sum Ps τp (Module.finrank ℚ (TwoTorsionField W)) hcard
    ((Module.finrank ℚ (TwoTorsionField W) : ℝ) ^ 2 * ((10 * fr.H + 50 * Real.log (6 * N)) / Kk + (Core.PowerBoundConstant Kk : ℝ)))
    (by positivity) (by
      intro τ hτ
      obtain ⟨p0, hp0, hp0τ⟩ := Finset.mem_image.mp hτ
      have hspec : ∀ p ∈ Ps.filter (fun p => τp p = τ), Pack ι τ y0 (Core.PowerBoundConstant Kk) p := by
        intro p hpf
        obtain ⟨hp, hpτ⟩ := Finset.mem_filter.mp hpf
        have := hτp p hp
        rw [hpτ] at this
        exact this
      have hp0P : p0 ∈ Ps.filter (fun p => τp p = τ) := Finset.mem_filter.mpr ⟨hp0, hp0τ⟩
      let w0f : ℕ → HeightOneSpectrum (𝓞 (EmbeddingCompositum₃ ι τ)) := fun p =>
        if hpf : p ∈ Ps.filter (fun p => τp p = τ) then Classical.choose (hspec p hpf).2
        else Classical.choose (hspec p0 hp0P).2
      have hw : ∀ p (hpf : p ∈ Ps.filter (fun p => τp p = τ)),
          (p : 𝓞 (EmbeddingCompositum₃ ι τ)) ∈ (w0f p).asIdeal ∧
          Real.log p ≤ Real.log (Core.finitePlaceAbs (w0f p) (EmbeddingCompositum₃.right ι τ (y0 0) - EmbeddingCompositum₃.left ι τ (y0 0)))⁻¹ ∧
          ∀ k ≤ Core.PowerBoundConstant Kk, Core.Taylor (w0f p) (fun i => EmbeddingCompositum₃.left ι τ (y0 i))
            (fun i => EmbeddingCompositum₃.right ι τ (y0 i)) k := by
        intro p hpf
        have : w0f p = Classical.choose (hspec p hpf).2 := dif_pos hpf
        rw [this]
        exact Classical.choose_spec (hspec p hpf).2
      have hinj : Set.InjOn w0f (Ps.filter (fun p => τp p = τ) : Finset ℕ) := by
        intro a ha b hb hab
        have ha' := (hw a ha).1
        have hb' := (hw b hb).1
        rw [hab] at ha'
        have hpa := (hPs a (Finset.mem_filter.mp ha).1).1
        have hpb := (hPs b (Finset.mem_filter.mp hb).1).1
        obtain ⟨-, -, -, -, hB5, -⟩ := IsogenyEstimate.G.finitePlaceAbsFacts_holds (EmbeddingCompositum₃ ι τ) (w0f b)
        have := ((hB5 b hpb hb').2 a).mp (by simpa using ha')
        have hba : b ∣ a := by exact_mod_cast this
        exact ((Nat.prime_dvd_prime_iff_eq hpb hpa).mp hba).symm
      have hb := tau_bound hCore IsogenyEstimate.G.projectiveHeightConcatBound_holds IsogenyEstimate.G.EvalMap_holds ι τ y0 hgood (hspec p0 hp0P).1 Kk
        hKk hhgt hleaf _ hB _ w0f hinj (fun p hp => (hw p hp).2.1) (fun p hp => (hw p hp).2.2)
      have hdeg : (Module.finrank ℚ (EmbeddingCompositum₃ ι τ) : ℝ) ≤ (Module.finrank ℚ (TwoTorsionField W) : ℝ) ^ 2 := by
        exact_mod_cast finrank_Lt_le ι τ
      have h2B : 2 * (5 * hgt fr.lam + 25 * Real.log (6 * N)) / Kk + (Core.PowerBoundConstant Kk : ℝ) ≤
          (10 * fr.H + 50 * Real.log (6 * N)) / Kk + (Core.PowerBoundConstant Kk : ℝ) := by
        have : 2 * (5 * hgt fr.lam + 25 * Real.log (6 * N)) ≤ 10 * fr.H + 50 * Real.log (6 * N) := by
          unfold Frame.H; linarith
        have := div_le_div_of_nonneg_right this hK.le
        linarith
      calc _ ≤ _ := hb
        _ ≤ (Module.finrank ℚ (EmbeddingCompositum₃ ι τ) : ℝ) *
            ((10 * fr.H + 50 * Real.log (6 * N)) / Kk + (Core.PowerBoundConstant Kk : ℝ)) :=
          mul_le_mul_of_nonneg_left h2B (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hdeg hX0)
  calc _ ≤ _ := hfin
    _ = _ := by ring


end

end IsogenyEstimate.F.PlaceAboveOnePrime

namespace IsogenyEstimate.F

theorem F2core_of_Core_L3 (hCore : Core.Core) (hL3 : IsogenyEstimate.L.L3) : F2core :=
  PlaceAboveOnePrime.F2core_of hCore hL3 IsogenyEstimate.G.PlaceDown_holds

end IsogenyEstimate.F
