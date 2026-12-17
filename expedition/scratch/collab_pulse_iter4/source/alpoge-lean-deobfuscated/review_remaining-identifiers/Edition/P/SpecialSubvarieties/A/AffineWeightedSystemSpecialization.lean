/- Reading edition
Sets up a weighted affine system of theta coordinates and proves proportionality is
preserved by shears, that coordinates lie in valuation-compatible ideals, and that
specializations cannot lift.
-/

import P.SpecialSubvarieties.H.HeightsDegreesAndHomogenization

set_option autoImplicit false

noncomputable section
namespace ZilberPink3.P
open Siegel2 MixedShimura2 Matrix Complex MvPolynomial
open GrowthBounds (ScaleAtLeast65536 E slotDegree Le)
open MixedShimura2.Special2 (ComplexSubfield ht coordinateRatio projectiveHeight GlobalSections2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M R : ℕ}

def thetaChartEquations (g r M b : ℕ) : Prop := ∀ c₀ : PreservesUpper g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (PreservesUpper g r M)) ℤ),
  (∀ f ∈ 𝓔, FrobeniusProjectiveFiltration.HasPermutationExpansion f b (2 ^ b) ∧ ∀ T ∈ siegelBlockMatrices g r, MixedShimura2.co M T c₀ ≠ 0 →
    aeval (fun o : Option (PreservesUpper g r M) => o.elim (Special2.seq2 M) (F.embed2 (MixedShimura2.co M) c₀ T)) f = 0) ∧
  ∀ x : PreservesUpper g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (PreservesUpper g r M) => o.elim (Special2.seq2 M) x) f = 0) → IsAdapted (admissibleFamilies g M) x →
    ∃ T ∈ siegelBlockMatrices g r, MixedShimura2.co M T c₀ ≠ 0 ∧ F.embed2 (MixedShimura2.co M) c₀ T = x

theorem proportional_preserved_by_shear {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) (i₀ : Fin D.n) {x y : PreservesUpper g r M → ℂ} (h : NonzeroScalarProportional x y) :
    NonzeroScalarProportional (monomialMap D.α x) (monomialMap D.α y) := by
  obtain ⟨s, s0, rfl⟩ := h
  refine ⟨s ^ (D.α i₀).degree, pow_ne_zero _ s0, funext fun i => ?_⟩
  simp only [monomialMap, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← (D.hom i i₀).1, Finsupp.degree_apply]

theorem ne_zero_iff_of_proportional {κ : Type} {x y : κ → ℂ} (h : NonzeroScalarProportional x y) (i : κ) : y i ≠ 0 ↔ x i ≠ 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  simp [s0]

theorem chart2 (eq : thetaChartEquations g r M R) {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) (dg : ∀ i, (D.α i).degree + 1 ≤ R) {p : CoordinateFamily (g + r)}
    (hp : p ∈ siegelBlockMatrices g r) (off : IsAdapted (admissibleFamilies g M) (MixedShimura2.co M p)) {c : PreservesUpper g r M} (hc : MixedShimura2.co M p c ≠ 0) {i₀ : Fin D.n}
    (hi : D.θ p i₀ ≠ 0) {σ : Type} {S ξ : σ → ℂ}
    (rel : ∀ f : MvPolynomial σ ℤ, FrobeniusProjectiveFiltration.HasPermutationExpansion f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0) (ne : ∀ i, S i ≠ 0 → ξ i ≠ 0)
    {base18 : σ} {finiteIndex : PreservesUpper g r M → σ} {coordMap10 : Fin D.n → σ} (hz : S base18 = Special2.seq2 M) (hz' : ξ base18 = Special2.seq2 M)
    (hx : S ∘ finiteIndex = F.embed2 (MixedShimura2.co M) c p) (hy : S ∘ coordMap10 = F.embed2 D.θ i₀ p) :
    ∃ T ∈ siegelBlockMatrices g r, NonzeroScalarProportional (MixedShimura2.co M T) (ξ ∘ finiteIndex) ∧ D.θ T i₀ ≠ 0 ∧ F.embed2 D.θ i₀ T = ξ ∘ coordMap10 := by
  obtain ⟨𝓔, e1, e2⟩ := eq c
  have p1 : NonzeroScalarProportional (MixedShimura2.co M p) (S ∘ finiteIndex) := hx ▸ proportional_normalized hc
  have nz : ∀ k, MixedShimura2.co M p k ≠ 0 → (ξ ∘ finiteIndex) k ≠ 0 := fun k h => ne _ ((ne_zero_iff_of_proportional p1 k).2 h)
  have el : ∀ t : σ → ℂ, (t ∘ fun o : Option (PreservesUpper g r M) => o.elim base18 finiteIndex) = fun o => o.elim (t base18) (t ∘ finiteIndex) :=
    fun t => funext fun o => by cases o <;> rfl
  obtain ⟨T, t1, t2, hEstimate13⟩ := e2 (ξ ∘ finiteIndex) (fun f hf => by
      have := rel _ (expansion_rename (e1 f hf).1 fun o => o.elim base18 finiteIndex) (by
        rw [aeval_rename, el, hz, hx]; exact (e1 f hf).2 p hp hc)
      rwa [aeval_rename, el, hz'] at this)
    ⟨off.1.imp fun U h => ⟨h.1, Finset.prod_ne_zero_iff.2 fun k hk => nz _ (Finset.prod_ne_zero_iff.1 h.2 k hk)⟩,
      fun o => (off.2 o).imp fun k => nz _⟩
  have p2 : NonzeroScalarProportional (MixedShimura2.co M T) (ξ ∘ finiteIndex) := hEstimate13 ▸ proportional_normalized t2
  have m0 : monomialMap D.α (ξ ∘ finiteIndex) i₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (nz k fun z =>
    Finset.prod_ne_zero_iff.1 hi k hk (show MixedShimura2.co M p k ^ _ = 0 by
      rw [z]; exact zero_pow (Finsupp.mem_support_iff.1 hk)))
  refine ⟨T, t1, p2, (ne_zero_iff_of_proportional (proportional_preserved_by_shear D i₀ p2) i₀).1 m0, funext fun i => ?_⟩
  have ev : ∀ t : σ → ℂ, aeval t (X (coordMap10 i) * rename finiteIndex (monomial (D.α i₀) (1 : ℤ)) - rename finiteIndex (monomial (D.α i) 1)) =
      (t ∘ coordMap10) i * monomialMap D.α (t ∘ finiteIndex) i₀ - monomialMap D.α (t ∘ finiteIndex) i := fun t => by
    simp only [map_sub, map_mul, aeval_X, aeval_rename, aeval_monomial, map_one, one_mul, monomialMap, Function.comp_apply]
  have := rel _ (((((FrobeniusProjectiveFiltration.HasPermutationExpansion.X (coordMap10 i)).mul (expansion_rename (monomial_expansion (D.α i₀)) finiteIndex)).mono (by have := dg i₀; omega) le_rfl).sub2
    ((expansion_rename (monomial_expansion (D.α i)) finiteIndex).mono (by have := dg i; omega) le_rfl)).mono le_rfl (by
      have := le_self_pow₀ (one_le_two (α := ℝ)) (show R ≠ 0 by have := dg i; omega)
      linarith)) (by
    rw [ev, hy, sub_eq_zero, ← eq_div_iff ((ne_zero_iff_of_proportional (proportional_preserved_by_shear D i₀ p1) i₀).2 hi)]
    exact (congrFun (ratios_eq_of_proportional (proportional_preserved_by_shear D i₀ p1)) (i, i₀)).symm)
  rw [ev, sub_eq_zero, ← eq_div_iff m0] at this
  exact (congrFun (ratios_eq_of_proportional (proportional_preserved_by_shear D i₀ p2)) (i, i₀)).symm.trans this.symm

structure AuxiliaryPolynomialData (g r M R : ℕ) where
  (𝔲 uPrime2 : Sub r)
  D : AsympMonotone g r M 𝔲
  D₁ : AsympMonotone g r M uPrime2
  (𝔮 𝔟 ambientLie : Lie (g + r))
  (p q : CoordinateFamily (g + r))
  (m n m' b : ℕ)
  𝒢 : Set (MvPolynomial (Fin m ⊕ Fin D.n) ℤ)
  𝒬 : Set (MvPolynomial (Fin n ⊕ PreservesUpper g r M × PreservesUpper g r M) ℤ)
  a : Fin m' → ℂ
  e₁ : Fin m → Fin m'
  e₂ : Fin n → Fin m'
  e₃ : Fin m'
  (c c' : PreservesUpper g r M)
  i : Fin D.n
  i' : Fin D₁.n
  G : GeometricAndArithmeticHypotheses
  l : auxiliaryForms
  rk : hLambdaR
  eq : thetaChartEquations g r M R
  off : ∀ T ∈ siegelBlockMatrices g r, IsAdapted (admissibleFamilies g M) (MixedShimura2.co M T)
  al : D.HasBoundedAnnihilatingPolynomial ∧ D₁.HasBoundedAnnihilatingPolynomial
  total_degree_aeval_le_sq : ∀ T ∈ siegelBlockMatrices g r, D.algebraicCoordinateDimension T = MixedShimura2.growthRate F.AlgNumbers (D.θ T) ∧ D₁.algebraicCoordinateDimension T = MixedShimura2.growthRate F.AlgNumbers (D₁.θ T)
  valuation_condition_algebraic_iff : ∀ T T', MixedShimura2.IsAdmissibleExtension 𝔮 T → T' ∈ MixedShimura2.lieLocus 𝔟 T → MixedShimura2.IsAdmissibleExtension ambientLie T' → IsRatioAlgebraic F.AlgNumbers (D.θ T) (D₁.θ T')
  dg : (∀ i, (D.α i).degree + 1 ≤ R) ∧ ∀ i, (D₁.α i).degree + 1 ≤ R
  sl : AdmissibleLieDecomposition 𝔮 𝔟 ambientLie uPrime2
  hu : modular_uniform_below_budget g 𝔲 ≤ 𝔟
  hp : MixedShimura2.IsAdmissibleExtension 𝔮 p
  hq : MixedShimura2.IsAdmissibleExtension ambientLie q
  rel2 : q ∈ MixedShimura2.lieLocus 𝔟 p
  full : MixedShimura2.hFinMod 𝔟 p ≤ MixedShimura2.hFinMod (𝔟 ⊓ specialHull 𝔲 p) p
  hb : 2 * b ≤ R
  h𝒢 : RankPresentation b 𝒢
  base16 : RankPresentation b 𝒬
  pair : ∀ p ∈ siegelBlockMatrices g r, ∀ p' ∈ siegelBlockMatrices g r, (∀ F ∈ 𝒬, aeval (Sum.elim (a ∘ e₂) fun k : PreservesUpper g r M × PreservesUpper g r M =>
    MixedShimura2.co M p k.1 * MixedShimura2.co M p' k.2) F = 0) ↔ ∃ δ ∈ degree_closure_realization g r M, ∃ δ' ∈ degree_closure_realization g r M,
      MixedShimura2.IsAdmissibleExtension 𝔮 (act2 δ.1 p) ∧ MixedShimura2.IsAdmissibleExtension ambientLie (act2 δ'.1 p') ∧ act2 δ'.1 p' ∈ MixedShimura2.lieLocus 𝔟 (act2 δ.1 p)
  alg : ∀ i, a i ∈ F.AlgNumbers
  seq2 : a e₃ = Special2.seq2 M
  mem : p ∈ StepFiber (siegelBlockMatrices g r) D.θ 𝒢 (a ∘ e₁)
  mapProp : ¬ D.IsOptimalAt (StepFiber (siegelBlockMatrices g r) D.θ 𝒢 (a ∘ e₁)) p
  ne : MixedShimura2.co M p c ≠ 0 ∧ MixedShimura2.co M q c' ≠ 0 ∧ D.θ p i ≠ 0 ∧ D₁.θ q i' ≠ 0

theorem family_dimension_le_of_mem (G : GeometricAndArithmeticHypotheses) {𝔲 : Sub r} {D : AsympMonotone g r M 𝔲} (al : D.HasBoundedAnnihilatingPolynomial) {T τ : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r)
    (h : τ ∈ D.pointClosureOver F.AlgNumbers T) : D.complexDimension2 (D.toFamily2 τ) ≤ D.complexDimension2 (D.toFamily2 T) :=
  D.dim_mono8 G ((al.1.least τ h.1).2 ⟨(al.1.least T hT).1.1,
    ((G.f.hDyadicTheta _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.1 F.AlgNumbers inferInstance T hT).1 h⟩)

namespace AuxiliaryPolynomialData
variable (s : AuxiliaryPolynomialData g r M R)
def x : PreservesUpper g r M → ℂ := F.embed2 (MixedShimura2.co M) s.c s.p
def x' : PreservesUpper g r M → ℂ := F.embed2 (MixedShimura2.co M) s.c' s.q
def y : Fin s.D.n → ℂ := F.embed2 s.D.θ s.i s.p
def y' : Fin s.D₁.n → ℂ := F.embed2 s.D₁.θ s.i' s.q

theorem both_locus_dimensions_eq_zero_of_complexDimension_le {T T' : CoordinateFamily (g + r)} (h : MixedShimura2.IsAdmissibleExtension s.𝔮 T) (h' : MixedShimura2.IsAdmissibleExtension s.ambientLie T') (w : T' ∈ MixedShimura2.lieLocus s.𝔟 T)
    (v : T ∈ StepFiber (siegelBlockMatrices g r) s.D.θ s.𝒢 (s.a ∘ s.e₁)) (lo : s.p ∈ s.D.pointClosureOver F.AlgNumbers T)
    (sd : s.D₁.complexDimension2 (s.D₁.toFamily2 T') ≤ s.D₁.complexDimension2 (s.D₁.toFamily2 s.q) + s.D₁.algebraicCoordinateDimension T') : s.D.algebraicCoordinateDimension T = 0 ∧ s.D₁.algebraicCoordinateDimension T' = 0 := by
  have r1 := ratio_rank_le_of_dependence s.rk (s.D.discriminant_ne_zero_of_adjoint h.1) (s.D₁.discriminant_ne_zero_of_adjoint h'.1) (s.valuation_condition_algebraic_iff T T' h w h')
  rw [← (s.total_degree_aeval_le_sq T h.1).1, ← (s.total_degree_aeval_le_sq T' h'.1).2] at r1
  suffices z : s.D.algebraicCoordinateDimension T = 0 from ⟨z, by omega⟩
  by_contra z
  refine s.mapProp ⟨s.D.pointClosureOver F.AlgNumbers T, ((s.G.f.binaryTag _ _ _ s.D.θ s.D.𝒯 s.D.model).2 (s.al.1.1.sub _ s.al.1.1.top).2 F.AlgNumbers
    inferInstance T h.1).1, lo, point_closure_subset_of_mem_closed ((fiber_defined_by _ s.D.θ s.h𝒢 le_rfl (a := s.a ∘ s.e₁) fun i => s.alg _).closure_subset2
      subset_rfl) v,
    Nat.one_le_iff_ne_zero.2 z, fun τ hτ => (family_dimension_le_of_mem s.G s.al.1 h.1 hτ).trans ?_⟩
  show _ ≤ s.D.complexDimension2 (s.D.toFamily2 s.p) + s.D.algebraicCoordinateDimension T
  obtain ⟨a1, a2, -⟩ := s.l.indepBound g r _ _ _ _ _ _ _ s.sl s.hu h w h'
  obtain ⟨b1, hLocalAux, -⟩ := s.l.indepBound g r _ _ _ _ _ _ _ s.sl s.hu s.hp s.rel2 s.hq
  have c1 := s.hp.mixed_dim_eq_kernel_add_projected s.l h
  have c2 := s.hq.mixed_dim_eq_kernel_add_projected s.l h'
  have hInfLeTransfer := locus_dim_mono (inf_le_left : s.𝔟 ⊓ specialHull s.𝔲 T ≤ s.𝔟) T
  have hFull := s.full
  have d1 := AsympMonotone.fiber_dim_add_finrank_eq s.l s.al.1 h.1
  have d2 := AsympMonotone.fiber_dim_add_finrank_eq s.l s.al.1 s.hp.1
  have d3 := AsympMonotone.fiber_dim_add_finrank_eq s.l s.al.2 h'.1
  have hBound57 := AsympMonotone.fiber_dim_add_finrank_eq s.l s.al.2 s.hq.1
  omega

theorem gen {σ : Type} [Fintype σ] {S : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : IsValuationCompatible R S I)
    (ia : Fin s.m' → σ) (finiteIndex hInvEq5 : PreservesUpper g r M → σ) (coordMap10 : Fin s.D.n → σ)
    (rightMap : Fin s.D₁.n → σ) (ha : S ∘ ia = s.a) (hx : S ∘ finiteIndex = s.x) (hx' : S ∘ hInvEq5 = s.x') (hy : S ∘ coordMap10 = s.y)
    (hy' : S ∘ rightMap = s.y') (constantLift : ∀ i, X (ia i) - C (s.a i) ∈ I) :
    ∃ (ξ : σ → ℂ) (T T' : CoordinateFamily (g + r)), (∀ P ∈ I, eval ξ P = 0) ∧ (∀ P, Over F.AlgNumbers P → eval ξ P = 0 → P ∈ I) ∧
      MixedShimura2.IsAdmissibleExtension s.𝔮 T ∧ MixedShimura2.IsAdmissibleExtension s.ambientLie T' ∧ T' ∈ MixedShimura2.lieLocus s.𝔟 T ∧ T ∈ StepFiber (siegelBlockMatrices g r) s.D.θ s.𝒢 (s.a ∘ s.e₁) ∧
      s.p ∈ s.D.pointClosureOver F.AlgNumbers T ∧ (s.D.θ T s.i ≠ 0 ∧ F.embed2 s.D.θ s.i T = ξ ∘ coordMap10) ∧
      s.D₁.θ T' s.i' ≠ 0 ∧ F.embed2 s.D₁.θ s.i' T' = ξ ∘ rightMap := by
  obtain ⟨ξ, z, hNormSmul⟩ := s.G.f.hAdmissibleChoice σ I F.AlgNumbers hI.1 algebraic_numbers_countable
  replace z : ∀ P ∈ I, eval ξ P = 0 := fun P h => (mem_zeroLocus_iff.1 z P h :)
  have rel : ∀ f : MvPolynomial σ ℤ, FrobeniusProjectiveFiltration.HasPermutationExpansion f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0 := fun f a b =>
    (eval_map_int_cast_eq_aeval ξ f).symm.trans (z _ (hI.2.2 f a b))
  have ne : ∀ i, S i ≠ 0 → ξ i ≠ 0 := fun i h k =>
    h ((eval_X i).symm.trans (hI.2.1 _ (hNormSmul _ (over_X _ i) ((eval_X i).trans k))))
  have hXiComp : ξ ∘ ia = s.a := funext fun i => by simpa [sub_eq_zero] using z _ (constantLift i)
  have hSAtThird : S (ia s.e₃) = _ := (congrFun ha s.e₃).trans s.seq2
  have hXiAtThird : ξ (ia s.e₃) = _ := (congrFun hXiComp s.e₃).trans s.seq2
  obtain ⟨T, t1, t2, hEstimate13, hTAux⟩ := chart2 s.eq s.D s.dg.1 s.hp.1 (s.off _ s.hp.1) s.ne.1 s.ne.2.2.1 rel ne hSAtThird hXiAtThird hx hy
  obtain ⟨T', u1, hTPrimeSpec, hTPrimeRelation, u4⟩ := chart2 s.eq s.D₁ s.dg.2 s.hq.1 (s.off _ s.hq.1) s.ne.2.1 s.ne.2.2.2 rel ne hSAtThird hXiAtThird hx' hy'
  have b1 := s.hb
  have pp : ∀ {x y x' y' : PreservesUpper g r M → ℂ}, NonzeroScalarProportional x y → NonzeroScalarProportional x' y' →
      NonzeroScalarProportional (fun k : PreservesUpper g r M × PreservesUpper g r M => x k.1 * x' k.2) fun k => y k.1 * y' k.2 := by
    rintro x _ x' _ ⟨c, c0, rfl⟩ ⟨c', hCPrimeNeZero, rfl⟩
    exact ⟨c * c', mul_ne_zero c0 hCPrimeNeZero, funext fun k => mul_mul_mul_comm _ _ _ _⟩
  obtain ⟨δ, d1, δ', d2, d3, hBound57, hPairAux⟩ := (s.pair T t1 T' u1).1 fun P hP => by
    obtain ⟨hOrderAux, k, hk⟩ := s.base16 P hP
    have ev : ∀ t : σ → ℂ, aeval t (aeval (Sum.elim (fun i => X (ia (s.e₂ i))) fun k : PreservesUpper g r M × PreservesUpper g r M =>
        (X (finiteIndex k.1) * X (hInvEq5 k.2) : MvPolynomial σ ℤ)) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₂) fun k : PreservesUpper g r M × PreservesUpper g r M => (t ∘ finiteIndex) k.1 * (t ∘ hInvEq5) k.2) P := fun t => by
      rw [comp_aeval_apply]
      refine congrArg (fun u => aeval u P) (funext fun i => ?_)
      rcases i with i | i <;> simp
    rw [← weighted_zero_iff_proportional _ hk (pp t2 hTPrimeSpec), ← hXiComp, ← ev]
    refine rel _ (expansion_mono_bound (b' := s.b) ((hOrderAux.comp (E := 2) le_rfl ?_).mono le_rfl (by simp)) b1 (by omega)) ?_
    · rintro (i | i)
      exacts [(FrobeniusProjectiveFiltration.HasPermutationExpansion.X _).mono one_le_two le_rfl, ((FrobeniusProjectiveFiltration.HasPermutationExpansion.X _).mul (FrobeniusProjectiveFiltration.HasPermutationExpansion.X _)).mono le_rfl (one_mul _).le]
    · rw [ev, ha, hx, hx', x, x', weighted_zero_iff_proportional _ hk (pp (proportional_normalized s.ne.1) (proportional_normalized s.ne.2.1))]
      exact (s.pair _ s.hp.1 _ s.hq.1).2 ⟨1, one_mem _, 1, one_mem _, by
        simpa only [arithmeticAction_one_apply] using And.intro s.hp (And.intro s.hq s.rel2)⟩ P hP
  have hDeltaSpec := s.D.proportional_arithmetic_action s.G s.l d1 t1
  have hDeltaPrimeSpec := s.D₁.proportional_arithmetic_action s.G s.l d2 u1
  have hThetaTXi : NonzeroScalarProportional (s.D.θ T) (ξ ∘ coordMap10) := hTAux ▸ proportional_normalized hEstimate13
  have hThetaPS : NonzeroScalarProportional (s.D.θ s.p) (S ∘ coordMap10) := by rw [hy]; exact proportional_normalized s.ne.2.2.1
  refine ⟨ξ, _, _, z, hNormSmul, d3, hBound57, hPairAux, ⟨d3.1, fun P hP => ?_⟩, ⟨s.hp.1, ?_⟩, ⟨(ne_zero_iff_of_proportional hDeltaSpec _).2 hEstimate13,
    Eq.trans (funext fun i => congrFun (ratios_eq_of_proportional hDeltaSpec) (i, s.i)) hTAux⟩, (ne_zero_iff_of_proportional hDeltaPrimeSpec _).2 hTPrimeRelation,
    Eq.trans (funext fun i => congrFun (ratios_eq_of_proportional hDeltaPrimeSpec) (i, s.i')) u4⟩
  · obtain ⟨hOrderAux, k, hk⟩ := s.h𝒢 P hP
    have ev : ∀ t : σ → ℂ, aeval t (rename (Sum.elim (ia ∘ s.e₁) coordMap10) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₁) (t ∘ coordMap10)) P := fun t => by
      rw [aeval_rename, Sum.comp_elim]
      rfl
    rw [weighted_zero_iff_proportional _ hk hDeltaSpec, ← weighted_zero_iff_proportional _ hk hThetaTXi, ← hXiComp, ← ev]
    refine rel _ (expansion_mono_bound (expansion_rename hOrderAux _) (by omega) (by omega)) ?_
    rw [ev, ha, weighted_zero_iff_proportional _ hk hThetaPS]
    exact s.mem.2 P hP
  · rintro _ ⟨k, P, hk, o, rfl⟩ h
    have := hI.2.1 _ (hNormSmul _ (over_rename o coordMap10) (by rw [eval_rename, homogeneous_zero_iff_proportional hk hThetaTXi, ← homogeneous_zero_iff_proportional hk hDeltaSpec]; exact h))
    rwa [eval_rename, homogeneous_zero_iff_proportional hk hThetaPS] at this

theorem fix_advice {σ : Type} {S ξ : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : IsValuationCompatible R S I)
    (hNormSmul : ∀ P, Over F.AlgNumbers P → eval ξ P = 0 → P ∈ I) {j : σ} (h : ξ j ∈ F.AlgNumbers) : X j - C (S j) ∈ I := by
  have m := hNormSmul _ (over_X_sub_C j h) (by simp)
  have e : S j = ξ j := by simpa [sub_eq_zero] using hI.2.1 _ m
  rwa [e]

theorem coordinate_y_mem_ideal {I} (hI : IsValuationCompatible R (Sum.elim (Sum.elim s.a s.y') (Sum.elim (Sum.elim s.x s.x') s.y)) I)
    (constantLift : ∀ i, X (.inl i) - C (Sum.elim s.a s.y' i) ∈ I) (j : Fin s.D.n) : X (.inr (.inr j)) - C (s.y j) ∈ I := by
  obtain ⟨ξ, T, T', z, hNormSmul, a1, a2, a3, hMulLeftLe, hStep58, ⟨-, hGen16⟩, a7, hGenLast⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inr (.inr i)) (fun i => .inl (.inr i))
    rfl rfl rfl rfl rfl fun i => constantLift (.inl i)
  have e : F.embed2 s.D₁.θ s.i' T' = s.y' := hGenLast.trans (funext fun i => by simpa [sub_eq_zero] using z _ (constantLift (.inr i)))
  have k := (s.both_locus_dimensions_eq_zero_of_complexDimension_le a1 a2 a3 hMulLeftLe hStep58 (le_add_right (family_dimension_le_of_mem s.G s.al.2 s.hq.1 ⟨a2.1, by
    rintro _ ⟨k, P, hk, -, rfl⟩ h
    exact (homogeneous_zero_iff_proportional hk (proportional_normalized a7)).1 (by rw [e]; exact (homogeneous_zero_iff_proportional hk (proportional_normalized s.ne.2.2.2)).2 h)⟩))).1
  rw [(s.total_degree_aeval_le_sq T a1.1).1, ratio_rank_zero_iff_ratios_mem s.rk (s.D.discriminant_ne_zero_of_adjoint a1.1)] at k
  exact fix_advice hI hNormSmul (j := .inr (.inr j)) ((congrFun hGen16 j).subst (motive := (· ∈ F.AlgNumbers)) (k s.i j))

theorem coordinate_y_prime_mem_ideal (hAlgebraic27 : ∀ j, s.y j ∈ F.AlgNumbers) {I}
    (hI : IsValuationCompatible R (Sum.elim (Sum.elim s.a s.y) (Sum.elim (Sum.elim s.x s.x') s.y')) I)
    (constantLift : ∀ i, X (.inl i) - C (Sum.elim s.a s.y i) ∈ I) (j : Fin s.D₁.n) : X (.inr (.inr j)) - C (s.y' j) ∈ I := by
  obtain ⟨ξ, T, T', z, hNormSmul, a1, a2, a3, -, -, ⟨hStep58, hGen16⟩, -, hGenLast⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inl (.inr i)) (fun i => .inr (.inr i))
    rfl rfl rfl rfl rfl fun i => constantLift (.inl i)
  have e : F.embed2 s.D.θ s.i T = s.y := hGen16.trans (funext fun i => by simpa [sub_eq_zero] using z _ (constantLift (.inr i)))
  have k := ratio_rank_le_of_dependence s.rk (s.D.discriminant_ne_zero_of_adjoint a1.1) (s.D₁.discriminant_ne_zero_of_adjoint a2.1) (s.valuation_condition_algebraic_iff T T' a1 a3 a2)
  rw [(ratio_rank_zero_iff_ratios_mem s.rk (s.D.discriminant_ne_zero_of_adjoint a1.1)).2 fun c i => (congrFun (ratios_eq_of_proportional (proportional_normalized hStep58)) (i, c)).subst
    (motive := (· ∈ F.AlgNumbers)) (by rw [e]; exact div_mem (hAlgebraic27 i) (hAlgebraic27 c)), Nat.le_zero,
    ratio_rank_zero_iff_ratios_mem s.rk (s.D₁.discriminant_ne_zero_of_adjoint a2.1)] at k
  exact fix_advice hI hNormSmul (j := .inr (.inr j)) ((congrFun hGenLast j).subst (motive := (· ∈ F.AlgNumbers)) (k s.i' j))

def vanishingRelations2 (R' : ℕ) : Set (MvPolynomial (Fin s.m' ⊕ Fin s.D₁.n) ℤ) := {P | (FrobeniusProjectiveFiltration.HasPermutationExpansion P R' (2 ^ R') ∧
  ∃ k : ℕ, P.IsWeightedHomogeneous (wt _ _) k) ∧ aeval (Sum.elim s.a (s.D₁.θ s.q)) P = 0}

theorem lift (hRelation3 : BoundedRelationPrimeExtension) (hR : ScaleAtLeast65536 R) (c1 : Fintype.card (Fin s.m' ⊕ Fin s.D₁.n) ≤ R)
    (c2 : Fintype.card ((PreservesUpper g r M ⊕ PreservesUpper g r M) ⊕ Fin s.D.n) ≤ R) :
    ¬ s.D₁.IsOptimalAt (StepFiber (siegelBlockMatrices g r) s.D₁.θ (s.vanishingRelations2 (E 3 R)) s.a) s.q := by
  rintro ⟨W, hW, hWPoint, hWSpec, hScaleLe, hAddBound⟩
  obtain ⟨pr, hz, -⟩ := ((s.G.f.hAnticommutators _ _ _ s.D₁.θ s.D₁.𝒯 s.D₁.model).2 s.i').1 W hW ⟨_, hWPoint, s.ne.2.2.2⟩
  have hMemIffEvalZero : ∀ P, P ∈ F.hSegment s.D₁.θ s.i' W ↔ ∀ τ ∈ W, s.D₁.θ τ s.i' ≠ 0 → eval (F.embed2 s.D₁.θ s.i' τ) P = 0 := fun P =>
    ⟨fun h τ a b => (mem_vanishingIdeal_iff.1 h _ ⟨τ, ⟨a, b⟩, rfl⟩ :),
      fun h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, ⟨a, b⟩, rfl⟩; exact h τ a b)⟩
  obtain ⟨I, hI, hISpec⟩ := hRelation3 _ _ R hR c1 c2 (Sum.elim s.a s.y') (Sum.elim (Sum.elim s.x s.x') s.y)
    ((F.hSegment s.D₁.θ s.i' W).comap (specializeLeft2 s.a)) ⟨Ideal.comap_isPrime _ _, fun P h =>
      (eval_partial_eval _ _ P).symm.trans ((hMemIffEvalZero _).1 (Ideal.mem_comap.1 h) _ hWPoint s.ne.2.2.2),
      fun f a b => Ideal.mem_comap.2 <| (hMemIffEvalZero _).2 fun τ t1 t2 => by
        obtain ⟨P, p1, p2, hPSpec⟩ := exists_weighted_homogenization FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.two_pow_mono a s.i'
        have hLeSelf : Le 0 (E 2 R) (E 2 R) := Le.pairSub le_rfl
        rw [eval_partial_eval, eval_map_int_cast_eq_aeval, ← hPSpec _ _ (div_self t2), weighted_zero_iff_proportional _ p2 (proportional_normalized t2)]
        refine (hWSpec t1).2 P ⟨⟨p1.mono (GrowthBounds.le_E_succ_of_Le hR (hLeSelf.add hLeSelf).mono) ?_, _, p2⟩, ?_⟩
        · refine (Nat.cast_le.2 (le_trans (GrowthBounds.le_E_succ_of_Le (k := 2) hR (Le.mono (j := 5) ?_))
            Nat.lt_two_pow_self.le)).trans_eq (by push_cast; rfl)
          exact Le.mul (Le.add (Le.pairSub le_rfl) Le.discriminant_estimates_le_bound) (Le.mul (Le.pow (hLeSelf.add Le.discriminant_estimates_le_bound) (Le.pairSub (GrowthBounds.le_E_of_le 2 c1)))
            (Le.pow Le.discriminant_estimates_le_bound (Le.pairSub le_rfl)))
        · rw [← weighted_zero_iff_proportional _ p2 (proportional_normalized s.ne.2.2.2), hPSpec _ _ (div_self s.ne.2.2.2)]
          exact b⟩
  obtain ⟨ξ, T, T', z, hNormSmul, a1, a2, a3, hMulLeftLe, hStep58, -, a7, hGenLast⟩ := s.gen hI (fun i => .inl (.inl i))
    (fun i => .inr (.inl (.inl i))) (fun i => .inr (.inl (.inr i))) (fun i => .inr (.inr i)) (fun i => .inl (.inr i))
    rfl rfl rfl rfl rfl fun i => by
      have := (hISpec (X (.inl i) - C (s.a i))).2 (by simp [Ideal.mem_comap, specializeLeft2])
      rwa [map_sub, rename_X, rename_C] at this
  have up : ∀ Q, rename (fun i => Sum.inl (Sum.inr i)) Q ∈ I ↔ Q ∈ F.hSegment s.D₁.θ s.i' W := fun Q => by
    have := hISpec (rename Sum.inr Q)
    rw [rename_rename, Ideal.mem_comap, specializeLeft2, bind₁_rename, Sum.elim_comp_inr, bind₁_X_left] at this
    exact this
  have m1 : T' ∈ W := hz.subset ⟨a2.1, fun Q hQ k hk => (homogeneous_zero_iff_proportional hk (proportional_normalized a7)).1 (by
    rw [hGenLast, ← eval_rename]; exact z _ ((up Q).2 hQ))⟩
  have hWLeTPrime : s.D₁.complexDimension2 W ≤ s.D₁.algebraicCoordinateDimension T' := s.D₁.dim_mono8 s.G fun τ t => ⟨(hz.superset t).1, by
    rintro _ ⟨k, Q, hk, o, rfl⟩ h
    exact (hz.superset t).2 Q ((up Q).1 (hNormSmul _ (over_rename o _) (by
      rw [eval_rename, ← hGenLast]; exact (homogeneous_zero_iff_proportional hk (proportional_normalized a7)).2 h))) k hk⟩
  have := (s.both_locus_dimensions_eq_zero_of_complexDimension_le a1 a2 a3 hMulLeftLe hStep58 ((hAddBound T' m1).trans (Nat.add_le_add_left hWLeTPrime _))).2
  exact absurd (hScaleLe.trans hWLeTPrime) (by omega)

end AuxiliaryPolynomialData
end ZilberPink3.P
