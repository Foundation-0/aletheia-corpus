/- Reading edition
Defines compatibility between weight labelings and rectangle data, packages good-reduction
prime conditions, and states existence of graded families and Frobenius frame operators
for primes avoiding a modulus.
-/

import P.PureShimura.F.FrobeniusLiftCorrespondenceSpecs
import P.PureShimura.A.AutomorphicFunctionFrameworkInterfaces
import P.PureShimura.F.FrobeniusSplittingReductionFramework

set_option autoImplicit false
noncomputable section
namespace PureShimura2.normalizationMatrix
open Matrix PureShimura2.MatrixGroup PureShimura2.normProduct PureShimura2.Lattice3

def IsScaledLinearChange {D : Datum2} (C : D.ThetaFamilyData) {T : AuxiliaryBounds} (o : TorsionExponents T D) (m : T.termModel) (ε : m.κ ≃ Fin (C.r 3)) : Prop :=
  HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) T.k ∧ ∃ a : ℂ, ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = a * C.θ 3 y (ε i)
def IsWeightLabelMatch (s : GradedPairingData) {l : ℕ} (H : Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ) : Prop := s.L = H.L ∧ FiniteGrowthAlgebra.Std H ∧ ∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)
structure GoodReductionPrimeData {D : Datum2} (C : D.ThetaFamilyData) (𝔱 : RationalSubspace D.n) {T : AuxiliaryBounds} (o : TorsionExponents T D) (m : T.termModel) (x : T.X) {p : ℕ} (v : Place2 p) (K : TriBits) (r m₀ : ℕ)
    (δ : T.G) : Prop where
  one : IsFrobeniusTrivialOn v K
  countable_algebraicClosure_rat : densityProperty v
  wittAdditionPullback : r.Coprime p ∧ m₀.Coprime p
  exists_iterated_contraction : ReductionSplitData v C r (3 * m₀) (o.pr x) 𝔱 (o.mat δ)
  bigraded_power_criterion : AdmissibleLevel o m v.V p δ x
  huSpec3 : SquareMatrix3.FrobeniusCompatibility3 v C o m δ
def GradedFamilyAuxiliaryData (S : Scheme2) : Prop := ForAllModels2 S fun D 𝔱 _ o m x => ∀ ε, IsScaledLinearChange (S.C D) o m ε → ∀ (N : ℕ) (K₁ : TriBits), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : GradedPairingData) (l : ℕ) (H : Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : TriBits) (𝒢 : Set (GlobalChartModel (S.C D) s K N₀)), IsWeightLabelMatch s H μ ∧ 0 < N₀ ∧
    N ∣ N₀ ∧ K₁ ≤ K ∧ FiniteIntegralCover (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ (v : Place2 p) r m₀ δ, GoodReductionPrimeData (S.C D) 𝔱 o m x v K r m₀ δ →
      ∃ 𝒜, StructuralData v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm
def ExistsFrobFrameOperator (S : Scheme2) : Prop := ForAllModels2 S fun D 𝔱 _ o m x => ∀ ε, IsScaledLinearChange (S.C D) o m ε → ∀ (s : GradedPairingData) l (H : Transfer4.WeightedLieData s.N l) μ N₀ K
  (𝒢 : Set (GlobalChartModel (S.C D) s K N₀)), IsWeightLabelMatch s H μ → 0 < N₀ → FiniteIntegralCover (S.C D) s 𝒢 → ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₁ →
    ∀ (v : Place2 p) r m₀ δ, GoodReductionPrimeData (S.C D) 𝔱 o m x v K r m₀ δ → ∀ 𝒜, StructuralData v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm →
      ∃ Φ, LiftSystemAxioms v (S.C D) s H 𝒜 Φ (o.pr x) (o.mat δ)

theorem scheme_finiteness_of_analytic_bounds (S : Scheme2) (all : GoodReductionAndHeckeBounds S) (hRational2 : FrobeniusNorm.ExistsThetaCoordModel) (rat : ExistsAlgebraicRepresentative S) (sp : ExistsSplitFrobModelLift S) (huSpec3 : SquareMatrix3.ModThreeReduction) (weightedColumnBlocks : GradedFamilyAuxiliaryData S) (phi : ExistsFrobFrameOperator S) :
    existsUniformFamilyModel S := fun D c 𝔱 b m₀ h₀ => by
  obtain ⟨T, o, m, hm, wt, ε, a, ha⟩ := hRational2 D (S.C D) 3 three_pos dvd_rfl
  obtain ⟨x, rfl, hx⟩ := rat D c 𝔱 T o m b hm
  obtain ⟨r, N, K₁, r1, r2, n0, fd, h1⟩ := sp D 𝔱 T o m x b hm hx m₀ h₀
  obtain ⟨K₂, hK2Prop, N₂, hN2Prop, h3⟩ := huSpec3 S all D _ 𝔱 3 T o m b three_pos dvd_rfl hm rfl
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, sh, hIterTwoPowAck, hIterTwoPowLeAck, hIterAckFourLe, a7, h2⟩ := weightedColumnBlocks D 𝔱 T o m x b hm hx ε ⟨wt, a, ha⟩ (3 * m₀ * r) (K₁ ⊔ K₂)
    (by have := r1.pos; positivity) inferInstance
  obtain ⟨N₁, n1, h4⟩ := phi D 𝔱 T o m x b hm hx ε ⟨wt, a, ha⟩ s l H μ N₀ K 𝒢 sh hIterTwoPowAck a7
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, sh.1, sh.2.1, sh.2.2, r1, r2, hIterTwoPowAck, hIterTwoPowLeAck, a7, N * N₂ * (N₀ * N₁), by positivity, fun p hp n v => ?_⟩
  simp only [hp.out.dvd_mul, not_or] at n
  have h1 := h1 p hp.out n.1.1 v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, hDeltaBound⟩ := h1.2 fun a ha => k a (hIterAckFourLe (le_sup_left (a := K₁) ha))
  refine ⟨_, s2, fun countable_algebraicClosure_rat => ?_⟩
  obtain ⟨j, A, e⟩ := s2.bounded_equiv_of_indep_specialization.2.2.1
  have g : GoodReductionPrimeData (S.C D) 𝔱 o m x v K r m₀ δ := ⟨k, countable_algebraicClosure_rat, ⟨(hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 ((d.mul_left _).trans hIterTwoPowLeAck)).symm,
    (hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 (((d.mul_left 3).mul_right _).trans hIterTwoPowLeAck)).symm⟩, s2, hDeltaBound,
    h3 p hp.out n.1.2 v.V v.lt v.lt (fun a ha => k a (hIterAckFourLe (le_sup_right (a := K₁) ha))) δ ⟨s2.bounded_equiv_of_indep_specialization.1, s2.bounded_equiv_of_indep_specialization.2.1,
      ⟨j, of fun i i' => m₀ * A i i', e.trans (by ext; simp [mul_assoc])⟩, s2.bounded_equiv_of_indep_specialization.2.2.2⟩⟩
  obtain ⟨𝒜, F⟩ := h2 p n.2.1 v r m₀ δ g
  obtain ⟨Φ, G⟩ := h4 p n.2.2 v r m₀ δ g 𝒜 F
  exact ⟨𝒜, Φ, full_axioms_of_family_and_bounds F G⟩

end PureShimura2.normalizationMatrix
