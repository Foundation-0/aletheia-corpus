/- Reading edition
Constructs bounded eigenvector data from root and cubic adjoint estimates, then uses these
data to obtain a separating integral operator.
-/

import P.SpecialPoints.B.BoundsForTorusStableSubspaces
import P.SpecialPoints.I.IntegralAdjointSeparatingOperators
import P.PureShimura.S.StructureConstantLieAlgebraSl2Basis

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.AdjointSeparation
open PureShimura2 Matrix PureShimura2.LT PureShimura2.LT.A PureShimura2.L Complex Submodule PureShimura2.normProduct.RealRootApproximation PureShimura2.Lattice3.TorusWeightDecomposition
variable {F G : Sc} {R : ℕ} {D : Datum2} {c : Vec2 D.n ℝ} {𝔱 U : RationalSubspace D.n}

theorem exists_bounded_eigenvector_data (g : MonotoneWithAckermannLowerBound F) (r : EigenvectorHeightBound F) (sc : TorusElementsBounded F) (sl : BoxRow R D.L) (st : hasBoundedSpanningSet R 𝔱) (o : ModPFrobenius.One D 𝔱) :
    ∃ ρ : ModPFrobenius.firstRadius D 𝔱, ∀ i, IsIrreducibleClosed (F (F R)) (ρ.e i) := by
  obtain ⟨ρ⟩ := ModPFrobenius.exists_torus_data D 𝔱 o
  have a := o.1.2.1
  have t1 : ∀ h ∈ degreeBlock 𝔱, ∀ j, ρ.e.repr h j ≠ 0 → j.2 = 1 := fun h m j d => by
    have := eigenvalue_eq_of_repr_ne_zero ρ.e (f := B D.L (ρ.e (j.1, 1))) (ρ.wt j.1) (l := 0) ((bilinear_eq_zero_of_mem a (ρ.tor _) m).trans (zero_smul _ _).symm) d
    rw [if_pos rfl, sub_eq_zero] at this
    exact Fin.ext (by exact_mod_cast this.symm)
  have t2 : ∀ i, ∃ s : ℂ, s ≠ 0 ∧ IsIrreducibleClosed (F (F R)) (s • ρ.e i) ∧ (i.2 = 1 → s = 1) := by
    rintro ⟨σ, k⟩
    obtain rfl | n := eq_or_ne k 1
    · have := sc D R 𝔱 sl st (centralizer_eq_of_self_centralizing a).ge _ (smul_mem _ I (ρ.tor σ)) (by
        rw [ad_smul, smul_pow, I_pow_three, neg_smul]
        refine congrArg (-(I • ·)) (matrix_eq_of_mulVec_eq_on_basis ρ.e fun i => ?_)
        rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
        simp only [ρ.wt, mulVec_smul, smul_smul]
        refine congrArg (· • _) ?_
        obtain ⟨τ, k⟩ := i
        split_ifs
        · fin_cases k <;> norm_num
        · simp)
      refine ⟨1, one_ne_zero, fun j => ?_, fun _ => rfl⟩
      have u := height_bound_mul g (exists_model_with_given_periods g sl.1) (K.P.height_bound_of_mul_fourth_pow_eq_one (z := -I) (exists_model_with_given_periods g sl.1) 1 (by omega)
        (by rw [Nat.cast_one, one_mul, Even.neg_pow (by decide), I_pow_four])) (this j)
      rwa [Pi.smul_apply, smul_eq_mul, ← mul_assoc, neg_mul, I_mul_I, neg_neg] at u
    · obtain ⟨s, s0, s1⟩ := joinedRays r sl o.1 st (x := ρ.e (σ, k)) (fun m => n (t1 _ m (σ, k) (by simp))) fun h m =>
        (mem_span_singleton.1 (mem_of_basis_support_mem ρ.e (W := (span ℂ {ρ.e (σ, k)}).comap ((B D.L).flip (ρ.e (σ, k)))) fun j d => by
          rw [show j = (j.1, 1) from Prod.ext rfl (t1 h m j d)]
          exact mem_span_singleton.2 ⟨_, (ρ.wt _ _).symm⟩)).imp fun _ => Eq.symm
      exact ⟨s, s0, s1.mono (self_le_ground g _), fun z => (n z).elim⟩
  choose s s0 s1 s2 using t2
  obtain ⟨e, he⟩ : ∃ e : Module.Basis (Fin ρ.r × Fin 3) ℂ (Vec2 D.n ℂ), ∀ i, e i = s i • ρ.e i :=
    ⟨ρ.e.unitsSMul fun i => Units.mk0 (s i) (s0 i), fun i => Module.Basis.unitsSMul_apply i⟩
  have e1 : ∀ σ, e (σ, 1) = ρ.e (σ, 1) := fun σ => by rw [he, s2 _ rfl, one_smul]
  simp only [← he] at s1
  exact ⟨⟨ρ.r, e, fun i j => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((s1 i j).imp fun P p => ⟨p.1, p.2.2.2⟩),
    fun σ => e1 σ ▸ ρ.tor σ, fun σ i => by rw [e1, he, mulVec_smul, ρ.wt, smul_comm], ρ.ω, ρ.a,
    ⟨ρ.lieCenter.1, ρ.lieCenter.2.1, fun i => by rw [he, mulVec_smul, ρ.lieCenter.2.2, smul_comm]⟩, ρ.J, by simp only [e1]; exact ρ.reduction_main2⟩, s1⟩

theorem exists_fourth_root_of_vanishing (g : DominatesIterates F G) (r : EigenvectorHeightBound F) (sc : TorusElementsBounded F) : ExistsBoundedBaseRep G := fun D 𝔱 R sd st o => by
  obtain ⟨ρ, s⟩ := exists_bounded_eigenvector_data g.1 r sc ⟨sd.1, sd.2.1⟩ st o
  obtain ⟨ω, a, w, c⟩ := logDeriv2 g.1 (large_growth_iterate g.1 sd.1 2) (sd.2.1.1.trans (up g.1 R 0 2)) ρ s
  exact ⟨{ ρ with ω := ω, a := a, lieCenter := c }, fun i => (s i).mono (g.iterate_le_dominating_scale R 2), w.mono (g.iterate_le_dominating_scale R 5)⟩
end PureShimuraBounds2.LatticeExpressionJoinBound.AdjointSeparation
