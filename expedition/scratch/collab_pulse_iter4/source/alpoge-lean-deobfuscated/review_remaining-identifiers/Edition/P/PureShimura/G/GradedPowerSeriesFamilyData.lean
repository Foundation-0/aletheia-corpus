/- Reading edition
Defines algebraicity over coordinate subrings, transition compatibility between charts,
and power series chart compatibility, packages them as graded family data, and combines
with correction bounds to obtain full family axioms.
-/

import P.PureShimura.A.AdicFamilyCoverAxioms
import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.normProduct
open Matrix PureShimura2.MatrixGroup

variable {p : ℕ} [Fact p.Prime] {v : Place2 p} {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {M : ℕ} (a : GaussianRayAgreement v C s M) (b : GaussianRayAgreement v C s 3)
  {B : Type} [CommRing B] (ι : a.R →+* B) (On2 : (B →+* v.V) → Vec2 D.n ℝ → SquareMatrix D.n ℚ → Prop) (g : Fin (C.r 3) → B)
def algebraicOverCoordinates (f : Fin (C.r 3) → a.R) (r : a.R) : Prop := ∀ (F : Type) [Field F] [CharZero F] (z : a.R →+* F),
  IsAlgebraic (Subring.closure (z '' (Set.range f ∪ {c | ∀ i, a.d i c = 0}))) (z r)
def transitionCompatible (i : Fin (C.r 3)) (f : Fin (C.r 3) → b.R) : Prop := ∃ (e n : ℕ) (u : Fin n → B) (w : Fin n → SquareMatrix s.N b.R),
  ((∀ k r r', algebraicOverCoordinates b f (w k r r')) ∧ ∀ j, algebraicOverCoordinates b f (b.t j)) ∧
  (∀ x' ψ y β E E', On2 x' y β → a.On2 (x'.comp ι) y E → b.On2 ψ (translateWitt β y) E' →
    ((p : ℂ) ^ e) • (E' * ratMatrixToComplex β) = (∑ k, x' (u k) • (w k).map ψ).map (fun z => (z : ℂ)) * E) ∧
  ∀ (A : Type) [CommRing A] (x' : B →+* A) (ψ : b.R →+* A), IsRegular (p : A) → IsHausdorff (Ideal.span {(p : A)}) A →
    (∀ l, x' (g l) = x' (g i) * ψ (f l)) → ∀ c, c = ∑ k, x' (u k) • (w k).map ψ → isWeightTriangular c ∧ isScaledLieCompatible s ((p : A) ^ e) c ∧
      ∀ d : Derivation ℤ A A, c.map d + c * ad s.L A (∑ j, d (x' (ι (a.t j))) • fun r => x' (ι (a.A j r))) =
        ad s.L A (∑ j, d (ψ (b.t j)) • fun r => ψ (b.A j r)) * c
def powerSeriesChartCompatible {T : AuxiliaryBounds} (o : TorsionExponents T D) (m : T.termModel) (e : Fin (C.r 3) → m.κ) (f : Fin (C.r 3) → a.R) : Prop :=
  ∀ x' y β I τ (ϑ : B →+* ModPFrobenius.productCoeff T ℂ), On2 x' (o.pr y) (o.mat β) → ModPFrobenius.IsGoodPoint4 m v.V y I τ →
    (∀ r, MvPowerSeries.constantCoeff (ϑ r) = x' r) → (∀ j l, ϑ (ι (f j)) * τ (m.z (e l)) = ϑ (ι (f l)) * τ (m.z (e j))) →
    ∀ j l, ϑ (g j) * τ (T.ρ β⁻¹ (m.z (e l))) = ϑ (g l) * τ (T.ρ β⁻¹ (m.z (e j)))
variable (v C s) {l : ℕ} (H : Transfer4.WeightedLieData s.N l) (𝒜 : ∀ M, Set (GaussianRayAgreement v C s M))
structure StructuralData {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (GlobalChartModel C s K N)) (r m₀ : ℕ) (c : Vec2 D.n ℝ) (𝔱 : RationalSubspace D.n) {T : AuxiliaryBounds} (o : TorsionExponents T D)
    (m : T.termModel) (e₀ : Fin (C.r 3) → m.κ) : Prop extends BaseFamilyAxioms v C s H 𝒜 𝒢 r m₀ c 𝔱 where
  existsLift : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, ThetaRatioCoordinates a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ On2 e g, LocalPowers a ι On2 g k e i 𝓗 ∧ powerSeriesChartCompatible a ι On2 g o m e₀ f ∧ ∀ b ∈ 𝒜 3, ∀ i' f', ThetaRatioCoordinates b i' f' → transitionCompatible a b ι On2 g i' f'
  commutant_bound_of_pow_sub : ∀ a ∈ 𝒜 3, ∀ i f, ThetaRatioCoordinates a i f → ∀ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) ℤ), h.IsHomogeneous k →
    (∃ y, UniformResiduesBelowDepth v C (h.map (Int.castRingHom _)) y) → ¬ (p : a.R) ∣ MvPolynomial.aeval f h
  exp : ∀ a ∈ 𝒜 3, ∀ i f, ThetaRatioCoordinates a i f → ∀ x y E I τ, a.On2 x (o.pr y) E → ModPFrobenius.IsGoodPoint4 m v.V y I τ → ∃ Θ : a.R →+* ModPFrobenius.productCoeff T ℂ,
    (∀ r, ModPFrobenius.rescaleRange v.V (Θ r) ∧ MvPowerSeries.constantCoeff (Θ r) = x r) ∧ ∀ j l, Θ (f j) * τ (m.z (e₀ l)) = Θ (f l) * τ (m.z (e₀ j))
variable {v C s H 𝒜} {Φ : ∀ {M} (a : GaussianRayAgreement v C s M), (a.R →+* a.R) → SquareMatrix s.N a.R}
theorem full_axioms_of_family_and_bounds {K : IntermediateField ℚ ℂ} {N : ℕ} {𝒢 : Set (GlobalChartModel C s K N)} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {r m₀ e₀ c 𝔱 δ}
    (F : StructuralData v C s H 𝒜 𝒢 r m₀ c 𝔱 o m e₀) (G : LiftSystemAxioms v C s H 𝒜 Φ c δ) : FullFamilyAxioms v C s H 𝒜 Φ 𝒢 r m₀ c 𝔱 δ :=
  { F.toBaseFamilyAxioms, G with
    phi := fun M a h => ⟨(F.dom M a h).1, (F.dom M a h).2, G.comp_zero_vec M a h⟩
    sig := fun σ σ' M y y' u h1 h2 h3 a ha => by
      obtain ⟨b, hb, ι, ⟨c, hc, j, s1, s2⟩, h⟩ := F.codeBit_zero_of_fixes_uniformizer σ σ' M y y' u h1 h2 h3 a ha
      exact ⟨b, hb, ι, fun i => ⟨(congrArg ι (s1.1 i).1).symm.trans (s2.1 i).1,
        fun r => (congrArg ι ((s1.1 i).2 r)).symm.trans ((s2.1 i).2 r)⟩, G.iso M a ha b hb c hc ι j s1 s2, h⟩
    existsBaseChange := F.existsLift.imp fun _ h M j 𝓗 h1 a ha i f h2 => by
      obtain ⟨B, r, ι, On2, e, g, h, -, h'⟩ := h M j 𝓗 h1 a ha i f h2
      refine ⟨B, r, ι, On2, e, g, h, fun b hb i' f' h3 => ?_⟩
      obtain ⟨e, n, u, w, -, k⟩ := h' b hb i' f' h3
      exact ⟨e, n, u, w, k⟩ }

end PureShimura2.normProduct
