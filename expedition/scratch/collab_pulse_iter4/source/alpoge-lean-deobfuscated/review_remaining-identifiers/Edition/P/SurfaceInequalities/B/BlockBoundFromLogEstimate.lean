/- Reading edition
Combines a logarithmic estimate, a bound hypothesis and a block bound with the local
filling construction to establish a conditional property for each chosen set.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem block_bound_from_log : WeightedTensorStep := by
  intro T hLogLeS hB3 hBlockBound L Ω F _ _ _ _ _ _ t hB X b S M hM P hP
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have hBTwo := hB3 L Ω F t hB X b S M hM 2
  have hBlock := hBlockBound L Ω F t hB X b S M hM
  have hl : ∀ β : P, ∃ ξ : F →ₗ[Ω] Ω, ∀ a ∈ M.CoordPolynomial β.1, (inBranchIdeal M β.1 a ↔ b.1 (ξ a) ≤ 1) := by
    intro β
    obtain ⟨l, -, hl⟩ := hBlock β.1 (hP β.2)
    obtain ⟨c, hc⟩ := hm.group (S.other4 β.1).1 (M.par β.1)
    obtain ⟨c', hcMem, -, hc'⟩ := (hM.par β.1).2.2 (hP β.2)
    have hParNeZero : M.par β.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hc'
      exact hcMem ((algebraMap Ω F).injective (hc'.symm.trans (map_zero _).symm))
    have hbc : b.1 c ≠ 0 := by
      rw [← hc]
      exact (Valuation.ne_zero_iff _).mpr hParNeZero
    refine ⟨c⁻¹ • l, fun a ha => ?_⟩
    rw [(hl a ha).2, hc, LinearMap.smul_apply, smul_eq_mul, map_mul, map_inv₀,
      inv_mul_le_iff₀ (pos_iff_ne_zero.mpr hbc), mul_one]
  choose ξ hξ using hl
  set η : P → F →ₗ[Ω] Ω := fun β => (ξ β).comp (LinearMap.mulRight Ω (M.gen X β.1 ^ 2)) with hη
  set ν : F → ℝ≥0 := gaussSupNorm X 2 b.1 ⊔ fun v => Finset.univ.sup fun a => b.1 (η a v) with hν
  have hRSupp : HasOrthogonalBasis b.1 (gaussSupNorm X 2 b.1) (X.R 2 0) := by exact_mod_cast hBTwo.2.1
  have hNuSupp : HasOrthogonalBasis b.1 ν (X.R 2 0) := hLogLeS Ω F P b.1 (gaussSupNorm X 2 b.1) (X.R 2 0) η hRSupp
  have key : ∀ q ∈ X.R 2 0, (q ∈ splitQuadraticSections X b.1 M P ↔ ν q ≤ 1) := by
    intro q hq
    rw [mem_congruenceSubspace_iff, hν, Pi.sup_apply, sup_le_iff, Finset.sup_le_iff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      have hb : q ∈ gaussSupNormUnitBall X b.1 2 := ⟨by exact_mod_cast hq, by exact_mod_cast h1⟩
      refine ⟨h1, fun a _ => ?_⟩
      exact (hξ a _ ((hBTwo.1 q).mp hb a.1)).mp (h2 a.1 a.2)
    · rintro ⟨h1, h2⟩
      have hb : q ∈ gaussSupNormUnitBall X b.1 2 := ⟨by exact_mod_cast hq, by exact_mod_cast h1⟩
      refine ⟨hb, fun β hβ => ?_⟩
      exact (hξ ⟨β, hβ⟩ _ ((hBTwo.1 q).mp hb β)).mpr (h2 ⟨β, hβ⟩ (Finset.mem_univ _))
  obtain ⟨r, e, hSpanE, hBound⟩ := hNuSupp
  have heR : ∀ i, e i ∈ X.R 2 0 := fun i => hSpanE ▸ Submodule.subset_span ⟨i, rfl⟩
  have heMem : ∀ i, e i ∈ splitQuadraticSections X b.1 M P := fun i => (key _ (heR i)).mpr (hBound.apply i).le
  have hAint : ∀ q ∈ splitQuadraticSections X b.1 M P, ∃ a : Fin r → Ω, (∀ i, b.1 (a i) ≤ 1) ∧ q = ∑ i, a i • e i := by
    intro q hqProp
    have hqMemR : q ∈ X.R 2 0 := hqProp.1
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hSpanE ▸ hqMemR)
    refine ⟨a, fun i => ?_, rfl⟩
    have h1 := (key _ hqMemR).mp hqProp
    rw [hBound a] at h1
    exact (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i)).trans h1
  have hG : IsOrthonormal2 b.1 (spanGauge b.1 (splitQuadraticSections X b.1 M P)) e :=
    T.gauge Ω F b.1 _ r e hBound.linear_independent2 heMem hAint
  refine ⟨⟨r, e, hSpanE, hG⟩, fun q hq => ?_⟩
  have heq : spanGauge b.1 (splitQuadraticSections X b.1 M P) q = ν q := by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hSpanE ▸ hq)
    rw [hG a, hBound a]
  rw [heq]
  exact (key q hq).symm

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
