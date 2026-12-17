/- Reading edition
Proves that the model obtained by inserting nodes with split data retains the
orthogonality property relative to the base valuation
-/

import P.Arithmetic.N.NodeInsertionSkeleton
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open scoped Classical

theorem insertion_preserves_orthogonal : InsertionOrthogonalStep := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE hCut hPointSpec
  have hGrowth := G.saturated_of_lift_base
  have hMul := hGrowth.existence3
  have hK := hGrowth.valZero
  have hEquivNotMem : ∀ e : E, S.other4 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have hMemOfMapMem : ∀ β : S.ComponentPlace, S.other4 β ∈ S.nodeSupport2 → β ∈ S.nodeSupport2 := fun β hb =>
    (mem_branches_iff_partner_ne_self S β).2 (fun h3 => ((mem_branches_iff_partner_ne_self S _).1 hb) (by rw [S.mapEq, h3]))
  have hParNeZero : ∀ β ∈ S.nodeSupport2, M.par β ≠ 0 := by
    intro β hn h0
    obtain ⟨c0, hc0, -, h1⟩ := (hM.par β).2.2 hn
    rw [h0, zero_mul] at h1
    exact hc0 ((map_eq_zero_iff _ (algebraMap Ω F).injective).mp h1.symm)
  have v1 : ∀ β : S.ComponentPlace, M.v β.1 (M.par β) = 1 := by
    intro β
    refine (hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero (hM.par β).1.2.1).2 fun h0 => ?_
    have := (hM.par β).2.1
    rw [h0, Place5.valuation_order_zero] at this
    exact zero_ne_one this
  have hc : ∀ e : E, c e.1 ≠ 0 := by
    intro e h0
    have := (hCut e).lower_bound.2 (hE _ e.2).1
    rw [h0, map_zero] at this
    simp at this
  have hMapCNeZero : ∀ e : E, algebraMap Ω F (c e.1) ≠ 0 := fun e =>
    (map_ne_zero_iff _ (algebraMap Ω F).injective).mpr (hc e)
  have hMZEqOne : ∀ e : E, (C e).m (C e).z = 1 := fun e => by
    rw [(hCut e).coord]
    exact (hCut e).mid.1.apply_eq_one
  have hRedZEqX : ∀ e : E, (C e).red (C e).z = (C e).X.x := fun e => ((hCut e).verts.frame ()).2
  have hXNeZero : ∀ e : E, (C e).X.x ≠ 0 := by
    intro e h0
    have := (C e).line.inf 0
    rw [map_zero, sub_zero, h0, Place5.valuation_order_zero] at this
    simp at this
  have hParProductRatioLtOne : ∀ (e : E) (c0 : Ω), M.par e.1 * M.par (S.other4 e.1) = algebraMap Ω F c0 → b.1 (c0 / c e.1) < 1 := by
    intro e c0 h0
    have hcNe9 : b.1 (c e.1) ≠ 0 := (map_ne_zero _).mpr (hc e)
    have h1 : b.1 c0 = M.v (S.other4 e.1).1 (M.par e.1) * M.v (S.other4 e.1).1 (M.par (S.other4 e.1)) := by
      rw [← hM.ext (S.other4 e.1).1 c0, ← h0, map_mul]
    have h2 : M.v (S.other4 e.1).1 (M.par (S.other4 e.1)) ≤ 1 := (hM.par (S.other4 e.1)).1.2.1
    have h3 := (hCut e).lower_bound.2 (hE _ e.2).1
    have h4 : b.1 c0 < b.1 (c e.1) := by
      rw [h1]
      calc _ ≤ M.v (S.other4 e.1).1 (M.par e.1) * 1 := by gcongr
        _ = _ := mul_one _
        _ < _ := h3
    rw [map_div₀]
    exact (div_lt_one (pos_iff_ne_zero.mpr hcNe9)).mpr h4
  intro β'
  rcases hPointSpec.cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
  · have hpo : p (S.includeDirections C β) = M.par β := hPointSpec.includeDirections β
    by_cases h : β ∈ E
    · let e : E := ⟨β, h⟩
      have key : I.toSkeleton.other4 (S.includeDirections C β) = S.insertedLinePlace C e none := I.head e
      have hs : ∀ x, (M.modelWithSpecializationAndParameters I sp p).Over x (S.includeDirections C β) → M.Over x β := by
        intro x hx
        have h2 : (M.modelWithSpecializationAndParameters I sp p).Over x (S.insertedLinePlace C e none) := by
          rw [← key]
          rcases hx with h3 | h3
          · exact Or.inr (h3.trans (I.toSkeleton.mapEq _).symm)
          · exact Or.inl h3
        exact ((hPointSpec.cut e none x).1 h2).1
      refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
      · show x.OrderAtLeast3 0 (p (S.includeDirections C β))
        rw [hpo]
        exact (hM.par β).1.1 x (hs x hx)
      · show M.v β.1 (p (S.includeDirections C β)) ≤ 1
        rw [hpo]
        exact (hM.par β).1.2.1
      · rw [key]
        show (C e).m (p (S.includeDirections C β)) ≤ 1
        rw [hpo]
        exact (hCut e).mid.2 _ (hM.par β).1
      · show β.2.order3 (M.red β.1 (p (S.includeDirections C β))) = 1
        rw [hpo]
        exact (hM.par β).2.1
      · refine ⟨c β, hc e, (hCut e).lower_bound.1, ?_⟩
        rw [key]
        show p (S.includeDirections C β) * p (S.insertedLinePlace C e none) = _
        rw [hpo, hPointSpec.inf e, (hCut e).coord]
        show M.par β * (M.par β / algebraMap Ω F (c β))⁻¹ = algebraMap Ω F (c β)
        have := hParNeZero β (hE β h).1
        have : algebraMap Ω F (c β) ≠ 0 := hMapCNeZero e
        field_simp
    · by_cases h' : S.other4 β ∈ E
      · let e : E := ⟨S.other4 β, h'⟩
        have key : I.toSkeleton.other4 (S.includeDirections C β) = S.insertedLinePlace C e (some 0) := by
          have t := I.tail e
          simp only [e, S.mapEq] at t
          exact t
        have hs : ∀ x, (M.modelWithSpecializationAndParameters I sp p).Over x (S.includeDirections C β) → M.Over x β := by
          intro x hx
          have h2 : (M.modelWithSpecializationAndParameters I sp p).Over x (S.insertedLinePlace C e (some 0)) := by
            rw [← key]
            rcases hx with h3 | h3
            · exact Or.inr (h3.trans (I.toSkeleton.mapEq _).symm)
            · exact Or.inl h3
          exact M.over_swap_iff.mp ((hPointSpec.cut e (some 0) x).1 h2).1
        have hn : β ∈ S.nodeSupport2 := hMemOfMapMem β (hE _ h').1
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
        · show x.OrderAtLeast3 0 (p (S.includeDirections C β))
          rw [hpo]
          exact (hM.par β).1.1 x (hs x hx)
        · show M.v β.1 (p (S.includeDirections C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.1
        · rw [key]
          show (C e).m (p (S.includeDirections C β)) ≤ 1
          rw [hpo]
          exact (hCut e).mid.2 _ (by rw [M.local_ring_swap_eq]; exact (hM.par β).1)
        · show β.2.order3 (M.red β.1 (p (S.includeDirections C β))) = 1
          rw [hpo]
          exact (hM.par β).2.1
        · obtain ⟨c0, hc0, -, h0⟩ := (hM.par β).2.2 hn
          have hParProductEq : M.par e.1 * M.par (S.other4 e.1) = algebraMap Ω F c0 := by
            show M.par (S.other4 β) * M.par (S.other4 (S.other4 β)) = _
            rw [S.mapEq, mul_comm]
            exact h0
          refine ⟨c0 / c e.1, div_ne_zero hc0 (hc e), hParProductRatioLtOne e c0 hParProductEq, ?_⟩
          rw [key]
          show p (S.includeDirections C β) * p (S.insertedLinePlace C e (some 0)) = _
          rw [hpo, hPointSpec.fin e 0, map_zero, map_zero, sub_zero, (hCut e).coord, map_div₀, ← mul_div_assoc]
          show M.par β * M.par (S.other4 β) / _ = _
          rw [h0]
      · have key : I.toSkeleton.other4 (S.includeDirections C β) = S.includeDirections C (S.other4 β) := I.keep β h h'
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun hn => ?_⟩
        · show x.OrderAtLeast3 0 (p (S.includeDirections C β))
          rw [hpo]
          exact (hM.par β).1.1 x ((hPointSpec.keep β h h' x).1 hx)
        · show M.v β.1 (p (S.includeDirections C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.1
        · rw [key]
          show M.v (S.other4 β).1 (p (S.includeDirections C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.2
        · show β.2.order3 (M.red β.1 (p (S.includeDirections C β))) = 1
          rw [hpo]
          exact (hM.par β).2.1
        · obtain ⟨c0, hc0, hcNe9, h0⟩ := (hM.par β).2.2 ((hPointSpec.nodes.1 β).1 hn)
          refine ⟨c0, hc0, hcNe9, ?_⟩
          rw [key]
          show p (S.includeDirections C β) * p (S.includeDirections C (S.other4 β)) = _
          rw [hpo, hPointSpec.includeDirections]
          exact h0
  ·
    have hn := (hE _ e.2).1
    have hZSubScalarLeOne : ∀ l' : L, (C e).m ((C e).z - algebraMap Ω F (algebraMap L Ω l')) ≤ 1 := by
      intro l'
      rw [(hCut e).coord, ((hCut e).mid.1 _).2]
      exact max_le le_rfl (b.valuation_algebra_map_le_one12 l')
    have hOverTail : ∀ x, M.Over x e.1 → x.OrderAtLeast3 0 (C e).z := by
      intro x hx
      have h1 : (C e).z = algebraMap Ω F (c e.1)⁻¹ * M.par e.1 := by
        rw [(hCut e).coord, div_eq_mul_inv, ← map_inv₀, mul_comm]
      rw [h1]
      have := x.bounded_mul67 hMul (x.ordGe_zero_algebraMap hK (c e.1)⁻¹) ((hM.par e.1).1.1 x hx)
      rwa [zero_add] at this
    rcases l with _ | l'
    ·
      have key : I.toSkeleton.other4 (S.insertedLinePlace C e none) = S.includeDirections C e.1 := by
        show I.other4 (S.insertedLinePlace C e none) = S.includeDirections C e.1
        rw [← I.head e, I.mapEq]
      have hpn : p (S.insertedLinePlace C e none) = (C e).z⁻¹ := hPointSpec.inf e
      have exists_central_inverse_in_subring : (C e).z⁻¹ = algebraMap Ω F (c e.1) * (M.par e.1)⁻¹ := by
        rw [(hCut e).coord, inv_div, div_eq_mul_inv]
      refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
      · show x.OrderAtLeast3 0 (p (S.insertedLinePlace C e none))
        obtain ⟨hx1, hx2⟩ := (hPointSpec.cut e none x).1 hx
        have hout := ((hCut e).out x hx1).1 hx2
        have hParAtX := (hM.par e.1).1.1 x hx1
        have hParValNeZero : x.val (M.par e.1) ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hout
          simp at hout
        have ho := (x.val_ne_zero_iff2 hGrowth (hParNeZero _ hn) hParAtX).1 hParValNeZero
        rw [hpn, exists_central_inverse_in_subring]
        have := x.bounded_mul67 hMul (x.ordGe_zero_algebraMap hK (c e.1)) (x.inv_upperTail_zero hGrowth (hParNeZero _ hn) ho)
        rwa [zero_add] at this
      · show (C e).m (p (S.insertedLinePlace C e none)) ≤ 1
        rw [hpn, map_inv₀, hMZEqOne, inv_one]
      · rw [key]
        show M.v e.1.1 (p (S.insertedLinePlace C e none)) ≤ 1
        rw [hpn, exists_central_inverse_in_subring, map_mul, map_inv₀, v1, inv_one, mul_one, hM.ext]
        exact (hCut e).lower_bound.1.le
      · show ((C e).pt none).order3 ((C e).red (p (S.insertedLinePlace C e none))) = 1
        rw [hpn]
        have := (hCut e).verts.red_inv (i := ()) (hMZEqOne e)
        change (C e).red (C e).z⁻¹ = ((C e).red (C e).z)⁻¹ at this
        rw [this, hRedZEqX, Place5.valuation_order_inv _ hMul (hXNeZero e)]
        have h1 := (C e).line.inf 0
        rw [map_zero, sub_zero] at h1
        rw [h1]
        rfl
      · refine ⟨c e.1, hc e, (hCut e).lower_bound.1, ?_⟩
        rw [key]
        show p (S.insertedLinePlace C e none) * p (S.includeDirections C e.1) = _
        rw [hpn, hPointSpec.includeDirections, (hCut e).coord]
        have := hParNeZero _ hn
        have := hMapCNeZero e
        field_simp
    · by_cases hl : l' = 0
      · subst hl
        have key : I.toSkeleton.other4 (S.insertedLinePlace C e (some 0)) = S.includeDirections C (S.other4 e.1) := by
          show I.other4 (S.insertedLinePlace C e (some 0)) = S.includeDirections C (S.other4 e.1)
          rw [← I.tail e, I.mapEq]
        have hpn : p (S.insertedLinePlace C e (some 0)) = (C e).z := by
          rw [hPointSpec.fin e 0, map_zero, map_zero, sub_zero]
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
        · show x.OrderAtLeast3 0 (p (S.insertedLinePlace C e (some 0)))
          rw [hpn]
          exact hOverTail x ((hPointSpec.cut e (some 0) x).1 hx).1
        · show (C e).m (p (S.insertedLinePlace C e (some 0))) ≤ 1
          rw [hpn, hMZEqOne]
        · rw [key]
          show M.v (S.other4 e.1).1 (p (S.insertedLinePlace C e (some 0))) ≤ 1
          rw [hpn, (hCut e).coord, map_div₀, hM.ext]
          have hcNe9 : b.1 (c e.1) ≠ 0 := (map_ne_zero _).mpr (hc e)
          exact ((div_lt_one (pos_iff_ne_zero.mpr hcNe9)).mpr ((hCut e).lower_bound.2 hn)).le
        · show ((C e).pt (some 0)).order3 ((C e).red (p (S.insertedLinePlace C e (some 0)))) = 1
          rw [hpn, hRedZEqX]
          have h1 := (C e).line.fin 0 0
          rw [map_zero, sub_zero, if_pos rfl] at h1
          exact h1
        · obtain ⟨c0, hc0, -, h0⟩ := (hM.par e.1).2.2 hn
          refine ⟨c0 / c e.1, div_ne_zero hc0 (hc e), hParProductRatioLtOne e c0 h0, ?_⟩
          rw [key]
          show p (S.insertedLinePlace C e (some 0)) * p (S.includeDirections C (S.other4 e.1)) = _
          rw [hpn, hPointSpec.includeDirections, (hCut e).coord, map_div₀, div_mul_eq_mul_div, h0]
      · have hnn : S.insertedLinePlace C e (some l') ∉ I.toSkeleton.nodeSupport2 := fun hn' => by
          rcases (hPointSpec.nodes.2 e (some l')).1 hn' with h3 | h3 <;> simp_all
        have hpn : p (S.insertedLinePlace C e (some l')) = (C e).z - algebraMap Ω F (algebraMap L Ω l') := hPointSpec.fin e l'
        have key : I.toSkeleton.other4 (S.insertedLinePlace C e (some l')) = S.insertedLinePlace C e (some l') := I.free e l' hl
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun hn' => absurd hn' hnn⟩
        · show x.OrderAtLeast3 0 (p (S.insertedLinePlace C e (some l')))
          rw [hpn]
          exact x.bounded_sub8 hMul hGrowth.dualSpan (hOverTail x ((hPointSpec.cut e (some l') x).1 hx).1)
            (x.ordGe_zero_algebraMap hK (algebraMap L Ω l'))
        · show (C e).m (p (S.insertedLinePlace C e (some l'))) ≤ 1
          rw [hpn]
          exact hZSubScalarLeOne l'
        · rw [key]
          show (C e).m (p (S.insertedLinePlace C e (some l'))) ≤ 1
          rw [hpn]
          exact hZSubScalarLeOne l'
        · show ((C e).pt (some l')).order3 ((C e).red (p (S.insertedLinePlace C e (some l')))) = 1
          have hc1 : (C e).m (algebraMap Ω F (algebraMap L Ω l')) ≤ 1 := by
            rw [(hCut e).verts.ext () _]
            exact b.valuation_algebra_map_le_one12 l'
          have := (hCut e).verts.red_sub (i := ()) (hMZEqOne e).le hc1
          change (C e).red ((C e).z - _) = (C e).red (C e).z - (C e).red _ at this
          rw [hpn, this, hRedZEqX]
          have h2 := (hCut e).verts.chartRegular () l'
          change (C e).red _ = _ at h2
          rw [h2]
          have h1 := (C e).line.fin l' l'
          rw [if_pos rfl] at h1
          exact h1

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
