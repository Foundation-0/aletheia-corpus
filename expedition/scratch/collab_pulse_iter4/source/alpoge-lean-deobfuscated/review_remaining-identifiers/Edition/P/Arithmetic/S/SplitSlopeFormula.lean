/- Reading edition
Proves the slope formula for split data at a node, expressing summed orders over fibres
with given direction through the gadget order and endpoint orders
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem split_slope_formula_holds : SplitSlopeStep := by
  intro G K hI L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c C hc l a e e₁ e₂ he he₁ he₂
  have hC := G.saturated_of_lift_base
  have hR := G.degreeSub.mean L Ω t hB
  have hV := hM.toIsReductionModel
  have hW := hc.verts
  have hTower := (K.cover2 L Ω F t hB X b).2
  have g1 := fun i => (hTower S M.toReductionData5 hV i).2.1
  have g2 := (hTower _ _ hW ()).2.1
  obtain ⟨hCoordMem, hCoordBound, hCoordSpec, -⟩ := K.coord L Ω F t hB X b S M hM β
  obtain ⟨hClearDen, hClearSpec, -⟩ := K.clear L Ω F t hB X b S M hM β
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa using hc.lower_bound.2 hβ
  have hcMapNe : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc0
  have hbc : b.1 c ≠ 0 := (map_ne_zero _).mpr hc0
  have ha : a ≠ 0 := by
    rintro rfl
    simp at he
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at hCoordSpec
  obtain ⟨hParMem, hx1, hx2⟩ := hM.par β
  obtain ⟨c0, hc0Mem, -, hxy⟩ := hx2 hβ
  have hy1 := (K.coord L Ω F t hB X b S M hM (S.other4 β)).2.2.1
  have hy0 : M.par (S.other4 β) ≠ 0 := fun h => by simp [h] at hy1
  have hz : IsGaussValuation2 b.1 C.m C.z := hc.coord ▸ hc.mid.1
  have hfr : C.red C.z = C.X.x := (hW.frame ()).2
  let P : Place5 L (C.toSkeleton.K ()) := C.pt l
  let φ : F → ℤ := fun a => sumOrdersOn (fun x => M.Over x β ∧ C.τ x = l) a - (C.toReductionData.o Ω () P a +
    (if l = none then M.toReductionData5.o Ω β.1 β.2 a else 0) +
    if l = some 0 then M.toReductionData5.o Ω (S.other4 β).1 (S.other4 β).2 a else 0)
  have key : ∀ (ξ : Ω) (r : L), b.1 (ξ / c - algebraMap L Ω r) < 1 →
      C.toReductionData.o Ω () P (M.par β - algebraMap Ω F ξ) = if l = none then -1 else if l = some r then 1 else 0 := by
    intro ξ r hr
    have hb : b.1 (ξ / c) ≤ 1 := by
      have := b.1.map_add_le hr.le (b.valuation_algebra_map_le_one12 r)
      rwa [sub_add_cancel] at this
    have e1 : c⁻¹ • (M.par β - algebraMap Ω F ξ) = C.z - algebraMap Ω F (ξ / c) := by
      rw [hc.coord, Algebra.smul_def, map_inv₀, map_div₀]
      field_simp
    have e2 : C.m (C.z - algebraMap Ω F (ξ / c)) = 1 := by rw [(hz _).2, max_eq_left hb]
    have hRedEq : C.red (C.z - algebraMap Ω F (ξ / c)) = C.X.x - algebraMap L C.K r := by
      have h1 := hW.red_sub (i := ()) (f := C.z) (f' := algebraMap Ω F (ξ / c)) hz.apply_eq_one.le ((hz.algebraMap_apply2 _).le.trans hb)
      have h2 := hW.reduce_algebraMap_of_close (i := ()) (b.valuation_algebra_map_le_one12 r) hr
      exact h1.trans (congrArg₂ (· - ·) hfr h2)
    have hWVal := hW.order_eq hC hR P (c := c⁻¹) (a := M.par β - algebraMap Ω F ξ) (by rw [e1]; exact e2)
    rw [e1] at hWVal
    have hOrdEq : C.toReductionData.o Ω () P (M.par β - algebraMap Ω F ξ) = (C.pt l).order3 (C.X.x - algebraMap L C.K r) :=
      hWVal.trans (congrArg _ hRedEq)
    rw [hOrdEq]
    rcases l with _ | l
    · simpa using C.line.inf r
    · simpa using C.line.fin l r
  obtain ⟨e0, k, m, u, he0, -, hm, hu, rfl, -⟩ := K.factor L Ω F t hB X b S M hM β a ha
  have main := additive_vanishes_on_product φ ?_ he0 hx0 hu.ne_zero8 k m ?_ (.inr ?_) ?_ ?_
  · rw [← hV.order_eq hC hR _ he₁, ← hV.order_eq hC hR _ he₂]
    have := hW.order_eq hC hR P he
    exact (sub_eq_zero.mp main).trans (by rw [this])
  · intro a a' ha ha'
    simp only [φ, orderSum_mul hC _ ha ha', hV.localOrder_mul hC hR (g1 _) _ ha ha', hW.localOrder_mul hC hR g2 P ha ha']
    split_ifs <;> ring
  · simp only [φ, hV.localOrder_const hC hR _ he0, hW.localOrder_const hC hR P he0,
      orderSum_eq_zero fun x _ => hC.valZero _ _ x e0 he0]
    simp
  · have h1 := key 0 0 (by simp)
    rw [map_zero, sub_zero] at h1
    have h2 := hV.localOrder_mul hC hR (g1 _) (S.other4 β).2 hx0 hy0
    rw [hxy, hV.localOrder_const hC hR _ hc0Mem, hV.localOrder_eq_of_norm_one hC hR _ hy1, (hM.par (S.other4 β)).2.1] at h2
    have hOrderSum4 := orderSum_eq_zero (p := fun x => M.Over x β ∧ C.τ x = l) fun x hx => hClearSpec hβ x hx.1
    simp only [φ, h1, hV.localOrder_eq_of_norm_one hC hR _ hCoordSpec, hx1, hOrderSum4]
    rcases l with _ | l
    · simp
    · split_ifs <;> first | omega | contradiction
  · have u1 := hu.2 β (.inl rfl)
    have huSpec := hu.2 (S.other4 β) (.inr rfl)
    have h1 := (hI L Ω F t hB X b S M hM β c C.m hc0 hc.lower_bound hc.mid).1 u hu.mem_coordinateRing
    rw [β.2.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul (c := 1) (by simpa using u1.2), map_one] at h1
    have h2 := hW.localOrder_eq_of_close hC hR g2 P (a := algebraMap Ω F 1) (a' := u) (by simpa [ReductionChart.toReductionData] using h1)
    rw [hW.localOrder_const hC hR P one_ne_zero] at h2
    have hOrderSum4 := orderSum_eq_zero (p := fun x => M.Over x β ∧ C.τ x = l) fun x hx => (hu.1 x hx.1).1
    simp only [φ, h2, hV.localOrder_eq_of_norm_one hC hR _ u1.1, hV.localOrder_eq_of_norm_one hC hR _ huSpec.1, β.2.order_eq_zero_of_close_one hC u1.2,
      (S.other4 β).2.order_eq_zero_of_close_one hC huSpec.2, hOrderSum4]
    simp
  · intro ξ hξ
    have hmid := hm ξ hξ
    obtain ⟨d1, d2, -⟩ := hClearDen ξ hmid
    have hParSubNe : M.par β - algebraMap Ω F ξ ≠ 0 := fun h => by simp [h] at d1
    have hXiNeZero : ξ ≠ 0 := by
      rintro rfl
      simpa using hmid.2 hβ
    refine ⟨hParSubNe, ?_⟩
    obtain ⟨y, ⟨hy, hyv⟩, hyUnique⟩ := hCoordBound ξ hmid
    have hOrderSum4 : sumOrdersOn (fun x => M.Over x β ∧ C.τ x = l) (M.par β - algebraMap Ω F ξ) = if C.τ y = l then 1 else 0 := by
      rw [orderSum_eq_finset_sum _ _ {y}, Finset.sum_singleton]
      · have := (hCoordMem y hy).2
        rw [hyv] at this
        simp [hy, this]
      · intro x hx h0
        refine Finset.mem_singleton.mpr (hyUnique x ⟨hx.1, ?_⟩)
        have r1 := hParMem.1 x hx.1
        have r2 := x.ordGe_zero_algebraMap hC.valZero ξ
        have hNotLe := (x.val_ne_zero_iff2 hC hParSubNe (x.bounded_sub8 hC.existence3 hC.dualSpan r1 r2)).not.mpr h0
        rw [not_not, x.val_sub18 hC r1 r2, x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul] at hNotLe
        exact sub_eq_zero.mp hNotLe
    have hSubEq : M.par β - algebraMap Ω F ξ - algebraMap Ω F (-ξ) = M.par β := by simp
    have hVVal := hV.localOrder_eq_of_close hC hR (g1 _) (S.other4 β).2 (a := algebraMap Ω F (-ξ)) (a' := M.par β - algebraMap Ω F ξ)
      (by rw [hSubEq, hV.ext, Valuation.map_neg]; exact hmid.2 hβ)
    rw [hV.localOrder_const hC hR _ (neg_ne_zero.mpr hXiNeZero)] at hVVal
    simp only [φ, hOrderSum4, hVVal, hV.localOrder_eq_of_norm_one hC hR _ d1, d2, hx1]
    rcases hτ : C.τ y with _ | r
    · have hlt := (hc.out y hy).mp hτ
      rw [hyv] at hlt
      have hMidBound := hc.mid.1.sub_const_of_scaled hc0 0
      rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at hMidBound
      have hWValNeg := hW.localOrder_eq_of_close hC hR g2 P (a := algebraMap Ω F (-ξ)) (a' := M.par β - algebraMap Ω F ξ)
        (by rw [hSubEq, hW.ext, Valuation.map_neg]; exact hMidBound.le.trans_lt hlt)
      rw [hW.localOrder_const hC hR _ (neg_ne_zero.mpr hXiNeZero)] at hWValNeg
      rw [hWValNeg]
      rcases l with _ | l <;> simp
    · rw [key ξ r (hyv ▸ (hc.dir y hy r).mp hτ)]
      rcases l with _ | l
      · simp
      · simp [eq_comm]

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
