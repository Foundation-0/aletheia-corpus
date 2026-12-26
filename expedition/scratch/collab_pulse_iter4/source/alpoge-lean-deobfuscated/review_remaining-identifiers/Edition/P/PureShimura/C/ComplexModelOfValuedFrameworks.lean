/- Reading edition
Equips ℂ with a p-adic valuation as a complete algebraically closed normed ℚ_p-algebra,
builds the framework from the Galois group of a base field, and derives the bounded
primitive element statement.
-/

import P.PureShimura.I.ImportedBoundsForValuedLocalFields
import P.PureShimura.B.BoundedIndicatorVectorsForOpenSubgroups

set_option autoImplicit false
set_option pp.maxSteps 30
noncomputable section
namespace PureShimura2.MainAssembly2.ValuedFieldModels
open PureShimura2.uniformHeightOrSubspace.DiscriminantPrimeFactorBound Filter Topology
section
variable {C : Type} [NormedField C] [IsUltrametricDist C] (K : Subfield C) {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] C]
  (hj : ∀ c, algebraMap ℚ_[p] C c ∈ K)
def galoisSystem : GaloisBanachAlgebraData p where
  Λ := C
  G := isometricGaloisGroup K
  a := ⟨⟨fun g => AlgEquiv.ofRingEquiv (f := g.1) fun c => g.2.2 _ (hj c), rfl⟩, fun _ _ => rfl⟩
  χ := selectCoordinateBlock K p
  𝒪 := finiteFixingSubgroups K
theorem exists_theta_specialSet [IsAlgClosed C] [CharZero C] (odd : 2 < p) (lt : ‖(p : C)‖ < 1) (W : Subring C) (hW : ∀ a ∈ W, a ∈ K ∧ ‖a‖ ≤ 1)
    (hK : ∀ a ∈ K, ‖a‖ < 1 → ‖a‖ ≤ ‖(p : C)‖) (res : ∀ a : C, ‖a‖ ≤ 1 → ∃ b ∈ K, ‖a - b‖ < 1)
    (den : ∀ (a : C) (ε : ℝ), 0 < ε → ∃ b, IsAlgebraic K b ∧ ‖a - b‖ < ε)
    (g1 : ∀ σ : C ≃+* C, (∀ a ∈ K, σ a = a) → ∃ τ : isometricGaloisGroup K, ∀ a, IsAlgebraic K a → τ.1 a = σ a)
    (g2 : ∀ z : ℤ_[p]ˣ, ∃ g : isometricGaloisGroup K, ∀ (i : ℕ) (ζ : C), ζ ^ p ^ i = 1 → g.1 ζ = ζ ^ z.1.appr i)
    (hComp10 : ∀ (j : ℕ) (ζ : C), ζ ^ p ^ j = 1 → ∀ x ∈ Subfield.closure (insert ζ K), ‖x‖ ≤ 1 → x ∈ Subring.closure (insert ζ W)) :
    ∃ (ζ : ℕ → C) (A : Subalgebra ℚ_[p] C), (galoisSystem K hj).ThetaSpecialSetSpecification ζ A ∧ ∀ x : C, x ∈ A → IsAlgebraic K x := by
  obtain ⟨ζ, hζ⟩ := expTower C p
  have hBaseMem : ∀ a ∈ K, a ∈ algebraicClosure K C := fun a h => IntermediateField.algebraMap_mem _ (⟨a, h⟩ : K)
  let A : Subalgebra ℚ_[p] C := ⟨(algebraicClosure K C).toSubsemiring, fun c => hBaseMem _ (hj c)⟩
  have hMemIff : ∀ x : C, x ∈ A ↔ IsAlgebraic K x := fun _ => mem_algebraicClosure_iff
  have hDense : Dense (A : Set C) := Metric.dense_iff.2 fun a ε e => (den a ε e).imp fun b h =>
    ⟨mem_ball_iff_norm'.2 h.2, (hMemIff b).2 h.1⟩
  have hStable : ∀ y ∈ A, (∀ g : isometricGaloisGroup K, g.1 y ∈ A) ∧ ∃ N ∈ finiteFixingSubgroups K, ∀ g ∈ N, g.1 y = y := fun y hy =>
    ⟨fun g => (hMemIff _).2 (((hMemIff y).1 hy).algHom (isometricGaloisGroup.curve_valuation_ratio_cases g).toAlgHom), (exists_open_fixing {y} fun a ha => by
      rw [Finset.mem_singleton.1 ha]; exact (hMemIff y).1 hy).imp fun N n => ⟨n.1, fun g hg => n.2 g hg y (Finset.mem_singleton_self _)⟩⟩
  refine ⟨ζ, A, ⟨odd, fun g => g.2.1, fun N h => ?_, exists_open_cyclotomic_near_one, ⟨hDense, hStable⟩,
    fun N h => right_independent_of_basis_change lt (fun a ha => ⟨hK a ha, fun a1 => ?_⟩)
      (fun σ s a ha => (g1 σ s).elim fun τ t => (congrArg norm (t a ha)).symm.trans (τ.2.1 a)) h,
    ⟨IsPrimitiveRoot.one_right_iff.1 (hζ 0).1, ?_, fun j => ⟨(hζ j).2, ((hζ j).1.isOfFinOrder (pow_pos hp.1.pos j).ne').norm_eq_one.le,
      fun g => apply_root_eq_pow_cyclotomic g j _ (hζ j).1.pow_eq_one⟩⟩, fun x hx fx x1 => ?_⟩, fun x => (hMemIff x).1⟩
  · obtain ⟨n1, hN1, hN1Second⟩ := openSubgroup_normal_finiteIndex_directed h
    exact ⟨n1, hN1, hN1Second, @exists_surj_neighborhood_of_finiteIndex p _ _ _ (selectCoordinateBlock K p) (fun z => (g2 z).imp fun g e => cyclotomicChar_eq g z e) N n1 hN1⟩
  · obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.1.pos
    have t1 : ‖t‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 ((norm_pow t p).symm.trans_le a1)
    obtain ⟨b, hbMem, hDistLt⟩ := res t t1
    have hNormLeOne : ‖b‖ ≤ 1 := by rw [← sub_sub_cancel t b]; exact norm_sub_le_of_le5 t1 hDistLt.le
    refine ⟨b, hbMem, lt_of_le_of_lt ?_ hDistLt⟩
    simpa using norm_prod_sub_pow_le (Finset.range p) (fun _ => t) (norm_nonneg _) hNormLeOne fun _ => ⟨t1, le_rfl⟩
  · have := (hζ 1).1
    rw [pow_one] at this
    exact this.geom_sum_eq_zero hp.1.one_lt
  · obtain ⟨j, e⟩ := exists_level_of_ker_fixed g1 (fun j => (hζ j).1) ((hMemIff x).1 hx) fx
    refine AddSubgroup.closure_mono ?_ (mem_addClosure_monomials W _ (hComp10 j _ (hζ j).1.pow_eq_one x e x1))
    rintro _ ⟨c, c1, i, rfl⟩
    exact ⟨c, hBaseMem c (hW c c1).1, j, i, fun g _ => g.2.2 c (hW c c1).1, (hW c c1).2.trans (Nat.one_le_cast.2 hp.1.pos), rfl⟩
end

def BoundedEquationFamily {p : ℕ} [Fact p.Prime] (_ : AdicBranch.Upper p) : Type := ℂ
section
variable {p : ℕ} [Fact p.Prime] (u : AdicBranch.Upper p)
instance : NormedField (BoundedEquationFamily u) := u.v.ν.toNormedField
instance : IsUltrametricDist (BoundedEquationFamily u) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm u.v.add7
instance : IsAlgClosed (BoundedEquationFamily u) := Complex.isAlgClosed
instance : CharZero (BoundedEquationFamily u) := inferInstanceAs (CharZero ℂ)
instance : NormedAlgebra ℚ_[p] (BoundedEquationFamily u) := { RingHom.toAlgebra (S := BoundedEquationFamily u) u.j with
  norm_smul_le := fun c x => ((map_mul u.v.ν (u.j c) x).trans (congrArg (· * u.v.ν x) (u.hj c).2)).le }
instance : CompleteSpace (BoundedEquationFamily u) := Metric.complete_of_cauchySeq_tendsto fun x hx =>
  (u.torsion_bound_of_projection_inputs x (((cauchySeq_iff_tendsto_dist_atTop_0.1 hx).comp (((tendsto_add_atTop_nat 1).prod_atTop tendsto_id).comp
    tendsto_atTop_diagonal)).congr fun i => dist_eq_norm (x (i + 1)) (x i))).imp fun _ h => tendsto_iff_norm_sub_tendsto_zero.2 h.1
end

theorem kerFixedField : boundedPrimitiveElementStatement := fun p _ u odd => by
  obtain ⟨g1, g2, hComp10⟩ := is_galois_of_algebraic_alg_closed p u
  obtain ⟨ζ, A, a, b⟩ := exists_theta_specialSet (C := BoundedEquationFamily u) u.K (fun c => (u.hj c).1) odd (norm_prime_lt_one3 u) u.W (fun a => (u.hW a).1)
    (fun a ha h => (u.exists_poly_derivation_extends.1 a ha h).trans_eq u.v.hp.2.symm) u.exists_poly_derivation_extends.2 u.den
    (fun σ h => (g1 σ h).elim fun τ t => ⟨⟨τ, t.1.1, t.1.2.1⟩, t.2⟩) (fun z => (g2 z).elim fun τ t => ⟨⟨τ, t.1.1, t.1.2.1⟩, t.2⟩)
    fun j ζ e => (hComp10 j ζ e).1
  exact ⟨galoisSystem (C := BoundedEquationFamily u) u.K fun c => (u.hj c).1, RingEquiv.refl ℂ, (isometricGaloisGroup (C := BoundedEquationFamily u) u.K).subtype, ζ, A,
    ⟨⟨inferInstanceAs (CompleteSpace (BoundedEquationFamily u)), fun _ => rfl, fun _ => rfl⟩, ⟨Subtype.val_injective, Set.ext fun σ =>
      ⟨fun ⟨g, e⟩ => e ▸ ⟨g.2.1, g.2.2, fun _ e => (Finset.notMem_empty _ e).elim⟩, fun h => ⟨⟨σ, h.1, h.2.1⟩, rfl⟩⟩,
      fun g => ⟨apply_root_eq_pow_cyclotomic (C := BoundedEquationFamily u) g, fun _ => rfl⟩⟩,
      fun N ⟨c, c1, _, hcIff⟩ => ⟨c, c1, fun g => (hcIff g).trans ⟨fun h => ⟨g.2.1, g.2.2, h⟩, fun h => h.2.2⟩⟩,
      fun c c1 => (exists_open_fixing (C := BoundedEquationFamily u) c c1).imp fun N n => ⟨n.1, fun g hg => ⟨g.2.1, g.2.2, n.2 g hg⟩⟩⟩, a, b⟩
theorem bounded_primitive_element : ImpliesBoundedPrimitiveElement := fun _ _ => kerFixedField

end PureShimura2.MainAssembly2.ValuedFieldModels
