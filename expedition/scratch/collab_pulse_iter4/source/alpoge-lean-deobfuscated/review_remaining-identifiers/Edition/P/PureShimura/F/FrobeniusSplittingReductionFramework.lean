/- Reading edition
Defines Frobenius-trivial fields, split Frobenius model lifts, adic frame lifts and
rational representatives, and combines them to deduce the main finiteness statement for a
scheme.
-/

import P.PureShimura.F.FrobeniusLiftModelAxioms
import P.PureShimura.M.ModelReductionAndFrobeniusLiftSpecs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.normalizationMatrix
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace queryKey)

def IsFrobeniusTrivialOn {p : ℕ} (v : Place2 p) (K : IntermediateField ℚ ℂ) : Prop := ∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1
structure AdmissibleLevel {T : AuxiliaryBounds} {D : Datum2} (o : TorsionExponents T D) (m : T.termModel) (V : ValuationSubring ℂ) (p : ℕ) (δ : T.G) (x : T.X) : Prop where
  hRelation3 : TaggedIndex m V p
  intervalProjection2 : ∀ (M : ℕ) A, M.Coprime p → A ≤ m.Γ → (∀ g, ∀ γ ∈ D.level2 M, o.mat g = queryKey γ.1 → g ∈ A) → m.EtaleIdentityChart V A
  iso : ∀ (d : ℕ) g, d.Coprime p → IsBoundedIsogeny D D d (o.mat g) → m.EquivariantBasisChanges V m g
  rowSchedule : ∀ (g : T.G) y, m.CoordinateFamily V y → ∃ s : ℂˣ, m.CoordinateFamily V (s • g • y)
  monoElt : ∃ s Φ I τ, hBound6 m V p s δ Φ x I τ
  down2 : ∃ Δ : Subgroup T.G, (∀ g ∈ Δ, ∃ d : ℕ, d.Coprime p ∧ IsBoundedIsogeny D D d (o.mat g) ∧ Eqv d 3 (o.mat g) 1) ∧ Lower2 m V Δ x
def ForAllModels2 (S : Scheme2) (P : ∀ (D : Datum2) (_ : RationalSubspace D.n) (T : AuxiliaryBounds), TorsionExponents T D → T.termModel → T.X → Prop) : Prop :=
  ∀ D 𝔱 T o m x, IsAdaptedSelfCentralizingSubspace D (TorsionExponents.pr o x) 𝔱 → Is o 1 (S.C D) 3 m → m.CoordinatesIn AlgNumbers x → P D 𝔱 T o m x
def ExistsSplitFrobModelLift (S : Scheme2) : Prop := ForAllModels2 S fun D 𝔱 _ o m x => ∀ m₀ : ℕ, 0 < m₀ → ∃ (r N : ℕ) (K : IntermediateField ℚ ℂ), r.Prime ∧
  ¬ r ∣ 3 * m₀ ∧ 0 < N ∧ FiniteDimensional ℚ K ∧ ∀ p, p.Prime → ¬ p ∣ N → ∀ v : Place2 p, (∀ M ∈ normProduct.coprimeLevelSet D.n p, normProduct.IsFixedByInertia v (S.C D) M 0) ∧
    (IsFrobeniusTrivialOn v K → ∃ δ, normProduct.ReductionSplitData v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) ∧ AdmissibleLevel o m v.V p δ x)
def ExistsAdicFrameLift (S : Scheme2) : Prop := ForAllModels2 S fun D 𝔱 _ o m x => ∀ (N : ℕ) (K₁ : IntermediateField ℚ ℂ), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : normProduct.GradedPairingData) (l : ℕ) (H : Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : IntermediateField ℚ ℂ)
    (𝒢 : Set (normProduct.GlobalChartModel (S.C D) s K N₀)), s.L = H.L ∧ FiniteGrowthAlgebra.Std H ∧ (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ 0 < N₀ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧
    normProduct.FiniteIntegralCover (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : Place2 p, IsFrobeniusTrivialOn v K → ∀ r m₀ δ,
      normProduct.ReductionSplitData v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) → AdmissibleLevel o m v.V p δ x → IsAdicComplete (Ideal.span {(p : v.V)}) v.V →
        ∃ 𝒜 Φ, normProduct.FrobeniusLiftData v (S.C D) s H 𝒜 Φ 𝒢 (o.pr x) (o.mat δ)
def ExistsAlgebraicRepresentative (S : Scheme2) : Prop := ∀ D c 𝔱 T (o : TorsionExponents T D) m, IsAdaptedSelfCentralizingSubspace D c 𝔱 → Is o 1 (S.C D) 3 m → ∃ x, o.pr x = c ∧ m.CoordinatesIn AlgNumbers x

theorem absoluteHeight_self (D : Datum2) : IsBoundedIsogeny D D 1 1 := by
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  exact ⟨one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by
    simp only [one_apply]; split_ifs <;> simp⟩

theorem main_of_split_and_lift (S : Scheme2) (hRational2 : ExistsJointDomainModels) (rat : ExistsAlgebraicRepresentative S) (sp : ExistsSplitFrobModelLift S) (cr : ExistsAdicFrameLift S) : normProduct.existsFrobeniusLiftModel S := fun D c 𝔱 b m₀ h₀ => by
  obtain ⟨T, o, h⟩ := hRational2 D 1 (fun _ => D) (fun _ => S.C D) (fun _ => 1) (fun _ => 3) one_pos
    fun _ => ⟨⟨1, absoluteHeight_self D⟩, three_pos, dvd_rfl⟩
  obtain ⟨m, hm⟩ := h 0
  obtain ⟨x, rfl, hx⟩ := rat D c 𝔱 T o m b hm
  obtain ⟨r, N, K₁, r1, r2, n0, fd, h1⟩ := sp D 𝔱 T o m x b hm hx m₀ h₀
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, a1, a2, a3, hIterTwoPow, hIterAckFive, hIterAckSix, a7, h2⟩ := cr D 𝔱 T o m x b hm hx (3 * m₀ * r * N) K₁
    (by have := r1.pos; positivity) fd
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, a1, a2, a3, r1, r2, hIterTwoPow, (dvd_mul_right _ N).trans hIterAckFive, a7, fun p hp n v => ?_⟩
  have h1 := h1 p hp.out (fun e => n ((e.mul_left _).trans hIterAckFive)) v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, hDeltaBound⟩ := h1.2 fun a ha => k a (hIterAckSix ha)
  exact ⟨_, s2, h2 p n v k r m₀ δ s2 hDeltaBound⟩

end PureShimura2.normalizationMatrix
