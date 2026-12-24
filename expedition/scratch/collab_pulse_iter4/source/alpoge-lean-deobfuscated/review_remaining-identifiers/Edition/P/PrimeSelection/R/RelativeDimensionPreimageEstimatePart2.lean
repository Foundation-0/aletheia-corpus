/- Reading edition
Bounds the dimension lost by restricting a subspace to a preimage using relative valuation
and combines this with the supplied kernel and weight estimates.
-/

import P.PrimeSelection.U.UniformLengthBoundAssemblyPart2
import P.CoordinateModels.L.LatticePointCountVolumeBounds

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel AuxiliaryTheory.SubmoduleModel
open AuxiliaryTheory.CoordinateModels.WittPolynomials (WittMultiIndex CoordIndex dualIndexWeight)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount coordinatesOverSlots)

section Images
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem map_inf_le_map_inf_comap (f : M.toSubmoduleModel.endomorphismAlgebra) (B C : M.Sub Unit) :
    B.mapEnd f ⊓ C ≤ (B ⊓ Sub.comapEnd f C).mapEnd f := by
  rintro y ⟨⟨x, hx, rfl⟩, hy⟩
  exact ⟨x, ⟨hx, hy⟩, rfl⟩

private theorem dim_sub_inf_comap_le_rel (f : M.toSubmoduleModel.endomorphismAlgebra) (B C : M.Sub Unit) :
    relativeDimension B - relativeDimension (B ⊓ Sub.comapEnd f C) ≤ ValuedLattice.rel (B.mapEnd f) C := by
  have hInfComapEq : B ⊓ Sub.comapEnd f C ⊓ Sub.comapEnd f ⊥ = B ⊓ Sub.comapEnd f ⊥ := by
    rw [inf_assoc, inf_eq_right.2 ((Sub.gc_mapEnd_comapEnd f).monotone_u bot_le)]
  have hB := dim_eq_endo_add_ker f B
  have hU := dim_eq_endo_add_ker f (B ⊓ Sub.comapEnd f C)
  have hExtensionRelation := dim_strictMono.monotone (map_inf_le_map_inf_comap f B C)
  rw [hInfComapEq] at hU
  rw [ValuedLattice.rel, val_eq_dim, val_eq_dim]
  linarith

end Images

theorem lowerRelativeBound : lowerLengthReduction := by
  intro scale _ len eventuallyLowGapTop res controlledApprox word kernel witness3 p _ ι _ _ dep n a e σ S z T x K hT hx hK hSumZero
  set P := gridCorner (Fintype.card (CoordIndex dep)) n a e σ
  obtain ⟨hΔ, hN, heN, hScaleSpec, -⟩ := scale _ n a e σ P S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (CoordIndex dep) := by exact_mod_cast S.sizes.blocks
  have he := S.sizes.eBounds
  have hNPos : 0 < P.N := by linarith
  have hσ : 0 < σ := by linarith
  have hCardLe : 3 * (Fintype.card (CoordIndex dep) : ℝ) ≤ 2 * Fintype.card (CoordIndex dep) * P.Δ := by nlinarith
  have hSmallN : e * P.N ≤ P.N / 4 := by nlinarith
  set Z := S.Z
  set H : Set (CoordIndex dep → ℕ) :=
    {t | ∀ β, P.Δ + 3 ≤ scaledCoord2 p t β ∧ scaledCoord2 p t β < 2 * P.Δ + 3}
  set f := Z.ϱ (S.E z)
  set C := K.eval Z.transportModel
  set U := Z.G.sub2 H ⊓ Sub.comapEnd f C
  have hsum : ∀ t ∈ H, ∑ β, scaledCoord2 p t β ≤ Fintype.card (CoordIndex dep) * (2 * P.Δ + 3) :=
      fun t ht => by
    have := Finset.sum_le_card_nsmul Finset.univ (scaledCoord2 p t) (2 * P.Δ + 3)
      fun β _ => (ht β).2.le
    rwa [Finset.card_univ, nsmul_eq_mul] at this
  obtain ⟨ρ⟩ := res p ι dep Z.toGradedWittAction ⌈P.N⌉₊
  have hULe : U ≤ Z.G.sub2 {t | weightedCoordSum p 1 t ≤ 2 * e * P.N} :=
    inf_le_left.trans (Z.G.sub_mono_on_support fun t ht _ => by
      have := hsum t ht
      simp only [Set.mem_ofPred_eq, weightedCoordSum, Pi.one_apply, one_mul]
      linarith)
  have hWitness := witness3 p ι dep n a e σ S ρ z K U hK hSumZero hULe ((Sub.gc_mapEnd_comapEnd f _ _).2 inf_le_right)
  have hShort := ρ.short H U (fun t ht β => by
      have := Nat.le_ceil P.N
      linarith [(ht β).2]) inf_le_left fun t ht => hWitness _ (by
      rw [CoordinateModels.AuxiliaryEstimate.LatticePointCounting.weighted_degree_one_eq_sum]
      have := hsum t ht
      change ∑ β, scaledCoord2 p t β < _
      linarith)
  have hBoundLe : gaussianMassConstant dep n a e - 3 / 2 * (Fintype.card (CoordIndex dep) : ℝ) / σ ≤
      relativeDimension (Z.G.sub2 H) - relativeDimension (Z.G.sub2 H ⊓ Z.kernel ⌈P.N⌉₊) := kernel p ι dep n a e σ S
  have hExtensionRelation : (Z.G.sub2 H).mapEnd f ≤ Z.L.lift (initialNodeLabel S.X.toGeometricPoint2 P (.t z T x)) := by
    refine le_trans ?_ (controlledApprox p ι dep n a e σ S z T x hT).1
    refine le_sup_of_le_left (EndomorphismTheory.map_end_mono f (Z.G.sub_mono_on_support fun t ht _ => ?_))
    have hcard : ((coordinatesOverSlots dep T).card : ℝ) ≤ Fintype.card (CoordIndex dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hle := Finset.sum_le_card_nsmul (coordinatesOverSlots dep T)
      (fun β => scaledCoord2 p t β - P.Δ + 6) (P.Δ + 9) fun β _ => by linarith [(ht β).2]
    rw [nsmul_eq_mul] at hle
    have heNLeXN : e * P.N ≤ x * P.N := mul_le_mul_of_nonneg_right hx hNPos.le
    have : ((coordinatesOverSlots dep T).card : ℝ) * (P.Δ + 9) ≤
        Fintype.card (CoordIndex dep) * (P.Δ + 9) := mul_le_mul_of_nonneg_right hcard (by linarith)
    change ∑ β ∈ coordinatesOverSlots dep T, (scaledCoord2 p t β - P.Δ + 6) ≤ x * P.N
    nlinarith
  obtain ⟨hK0, hLowGap, -⟩ := eventuallyLowGapTop p ι dep n a e σ S
  obtain ⟨⟨hEmbedEq, hKM⟩, -, hGenerated⟩ := word p ι dep n a e σ S K hK
  have hPointLe : initialNodeLabel S.X.toGeometricPoint2 P (.t z T x) ≤ S.X.M P := sup_le inf_le_left hLowGap
  have hlift := (len p (CoordIndex dep) _ S.Ω Z.N _ _ _ S.X.toGeometricPoint2 P Z.G _ Z.L _ _ hPointLe).1
    (hK0.trans le_sup_right) (hK0.trans hEmbedEq) hKM
  have hrel : relativeDimension (Z.G.sub2 H) - relativeDimension U ≤ ValuedLattice.rel ((Z.G.sub2 H).mapEnd f) C :=
    dim_sub_inf_comap_le_rel f (Z.G.sub2 H) C
  have hRelLe : ValuedLattice.rel (Z.L.lift (K.eval (initialNodeLabel S.X.toGeometricPoint2 P))) C ≤
      (atomCount K : ℝ) * (5 * (Fintype.card (CoordIndex dep) : ℝ) / σ) := hGenerated
  have hmono := ValuedLattice.rel_mono_left hExtensionRelation C
  have hLift := ValuedLattice.rel_triangle (Z.L.lift (initialNodeLabel S.X.toGeometricPoint2 P (.t z T x)))
    (Z.L.lift (K.eval (initialNodeLabel S.X.toGeometricPoint2 P))) C
  have habs : -(1 / (4 * σ)) ≤
      ValuedLattice.rel (initialNodeLabel S.X.toGeometricPoint2 P (.t z T x)) (K.eval (initialNodeLabel S.X.toGeometricPoint2 P)) -
      ValuedLattice.rel (Z.L.lift (initialNodeLabel S.X.toGeometricPoint2 P (.t z T x)))
        (Z.L.lift (K.eval (initialNodeLabel S.X.toGeometricPoint2 P))) :=
    (abs_le.1 hlift.1).1
  have hSumLe : 3 / 2 * (Fintype.card (CoordIndex dep) : ℝ) / σ + 1 / (4 * σ) ≤
      5 * Fintype.card (CoordIndex dep) / σ := by
    rw [div_add_div _ _ hσ.ne' (by positivity), div_le_div_iff₀ (by positivity) hσ]
    nlinarith
  have hsplit : ((atomCount K : ℝ) + 1) * (5 * (Fintype.card (CoordIndex dep) : ℝ) / σ) =
      (atomCount K : ℝ) * (5 * Fintype.card (CoordIndex dep) / σ) + 5 * Fintype.card (CoordIndex dep) / σ := by ring
  linarith

end ArithmeticCore.PrimeBounds
