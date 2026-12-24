/- Reading edition
Establishes a conditional property of chosen centers, constants and index data by refining
from the saturation fact of the input together with step and filling hypotheses.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem center_selection_property : GluedIdealStep := by
  intro T hI hm L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E c C I sp p hE hc hs hM'
  have hC := T.point_bound_inputs.saturated_of_lift_base
  refine ⟨fun β => ?_, fun e a ha => ?_⟩
  · refine congrArg₂ (· / ·) ?_ (congrArg X.D (hs.includeDirections β))
    by_cases h : β ∈ S.nodeSupport2
    · exact ((if_pos ((hs.nodes.1 β).mpr h)).trans (hs.includeDirections β)).trans (if_pos h).symm
    · exact (if_neg (mt (hs.nodes.1 β).mp h)).trans (if_neg h).symm
  have n1 := (hE _ e.2).1
  have hNodeMem := (hs.nodes.1 _).mpr n1
  obtain ⟨-, -, hAevalClosure, hJSurj, hCubic, -⟩ := hI L Ω F t₀ hB X b _ _ hM' (S.includeDirections C e.1)
  have op : I.toSkeleton.other4 (S.includeDirections C e.1) = S.insertedLinePlace C e none := I.head e
  have hbPos := (hc e).lower_bound.2 n1
  have hbNe : b.1 (c e.1) ≠ 0 := (zero_le.trans_lt hbPos).ne'
  have c0 : c e.1 ≠ 0 := (map_ne_zero _).mp hbNe
  have c1 : algebraMap Ω F (c e.1) ≠ 0 := (map_ne_zero _).mpr c0
  have x0 : M.par e.1 ≠ 0 := fun h => by simpa [h] using (T.loc.coord L Ω F t₀ hB X b S M hM e.1).2.2.1
  have hParEq : (M.modelWithSpecializationAndParameters I sp p).par (S.includeDirections C e.1) = M.par e.1 := hs.includeDirections _
  have hParDiv : (M.modelWithSpecializationAndParameters I sp p).par (I.toSkeleton.other4 (S.includeDirections C e.1)) = algebraMap Ω F (c e.1) / M.par e.1 := by
    rw [op]
    exact (hs.inf e).trans (by rw [(hc e).coord, inv_div])
  have hValEq : (M.modelWithSpecializationAndParameters I sp p).v (I.toSkeleton.other4 (S.includeDirections C e.1)).1 = (C e).m := by rw [op]; rfl
  have sub : ∀ a ∈ M.CoordPolynomial e.1, a ∈ (M.modelWithSpecializationAndParameters I sp p).ring hC (S.includeDirections C e.1) := fun a h =>
    ⟨fun x hx => h.1 x ((hs.cut e none x).mp (op ▸ (M.modelWithSpecializationAndParameters I sp p).over_swap_iff.mpr hx)).1, h.2.1,
      hValEq ▸ (hc e).mid.2 a h⟩
  have cs : ∀ e₀, b.1 e₀ ≤ b.1 (c e.1) → algebraMap Ω F (e₀ / c e.1) ∈ (M.modelWithSpecializationAndParameters I sp p).ring hC (S.includeDirections C e.1) :=
    fun e₀ h => (M.modelWithSpecializationAndParameters I sp p).algebraMap_mem_ring_of_le_one hC hM'.toIsReductionModel _ (by
      rw [map_div₀]
      exact div_le_one_of_le₀ h zero_le)
  have up : ∀ a, inBranchIdeal M e.1 a → inBranchIdeal (M.modelWithSpecializationAndParameters I sp p) (S.includeDirections C e.1) a := by
    rintro _ ⟨u, hu, v, hWitness, rfl⟩
    obtain ⟨d, -, -, d2⟩ := (hM.par e.1).2.2 n1
    have d3 := congrArg (M.v (S.other4 e.1).1) d2
    rw [map_mul, (T.loc.coord L Ω F t₀ hB X b S M hM _).2.2.1, mul_one, hM.ext] at d3
    refine ⟨u, sub u hu, _, mul_mem (cs d (d3 ▸ hbPos.le)) (sub v hWitness), ?_⟩
    rw [hParEq, hParDiv, map_div₀, ← d2]
    field_simp
  obtain ⟨l, l1, hlSpec⟩ := hm L Ω F t₀ hB X b _ _ hM' _ hNodeMem
  have hLevelIff : ∀ e₀, b.1 e₀ ≤ 1 → (inBranchIdeal (M.modelWithSpecializationAndParameters I sp p) (S.includeDirections C e.1) (algebraMap Ω F e₀) ↔ b.1 e₀ ≤ b.1 (c e.1)) :=
    fun e₀ h => by
    have := (hc e).mid.1.sub_const_of_scaled c0 0
    rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at this
    rw [(hlSpec _ ((M.modelWithSpecializationAndParameters I sp p).algebraMap_mem_ring_of_le_one hC hM'.toIsReductionModel _ h)).2, hParEq, hValEq, this, Algebra.algebraMap_eq_smul_one,
      map_smul, l1, smul_eq_mul, mul_one]
  constructor
  · intro h
    obtain ⟨e₀, h0, u, hu, v, hWitness, e1⟩ := (T.loc.split L Ω F t₀ hB X b S M hM e.1).2 a ha
    have h2 : inBranchIdeal M e.1 (a - algebraMap Ω F e₀) := ⟨u, hu, v, hWitness, by rw [e1]; ring⟩
    refine ⟨e₀, (hLevelIff e₀ h0).mp ?_, h2⟩
    convert hAevalClosure _ _ h (hJSurj _ (neg_mem (one_mem ((M.modelWithSpecializationAndParameters I sp p).ring hC _))) _ (up _ h2)) using 1
    ring
  · rintro ⟨e₀, h0, h⟩
    simpa using hAevalClosure _ _ (up _ h) ((hLevelIff e₀ (h0.trans (hc e).lower_bound.1.le)).mpr h0)

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
