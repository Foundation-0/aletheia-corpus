import ZilberPink.Shimura.Defs
import ZilberPink.Siegel.SizeStatements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink
open Matrix Complex MvPolynomial
open SiegelZilberPink (Par Lev RkLe ent ex)
open LieLatticeDatum

namespace LieLatticeDatum
variable (D : LieLatticeDatum)
def Red (P : IntegralGL₃ D.n) (c : ℝ) (y : CoordVector D.n ℝ) : Prop := y ∈ D.X ∧
  ∃ χ, SiegelZilberPink.ComparableToWeights c ((P.1.map (Int.cast : ℤ → ℝ))ᵀ * D.maj y * P.1.map (Int.cast : ℤ → ℝ)) χ
def spA (y : CoordVector D.n ℝ) : Set (CoordVector D.n ℝ) := orb (D.lev 3) (D.ws (D.mt y) y)
def SpecialComplexityLe (S : Set (CoordVector D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.Adm U y ∧ D.Den U N ∧ S = orb (D.lev 3) (D.ws U y)
def HasPointComplexity (y : CoordVector D.n ℝ) (N : ℕ) : Prop :=
  ∃ U, D.Adm U y ∧ (∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.mt y) ∧ D.Den U N
abbrev Spc := Special D.L D.y₀ (D.lev 3)
variable {D} (C : D.Canon)
def Canon.IsPointDefinedOver (k : IntermediateField ℚ ℂ) (y : CoordVector D.n ℝ) : Prop :=
  y ∈ D.X ∧ FiniteDimensional ℚ k ∧ C.ζ 3 ∈ k ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ k
def Canon.House (k : IntermediateField ℚ ℂ) (y : CoordVector D.n ℝ) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * C.θ 3 y i ∈ k ∧ IsIntegral ℤ (s * C.θ 3 y i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * C.θ 3 y i)‖ ≤ Real.exp η
end LieLatticeDatum
def ForAllBases₂ (P : ∀ (D : LieLatticeDatum) (_ : ℕ) (κ : Type) [Fintype κ], (CoordVector D.n ℝ → κ → ℂ) → Prop) : Prop :=
  ∀ (D : LieLatticeDatum) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ

def ReductionTheory₂ : Prop := ∀ D : LieLatticeDatum, ∃ (c : ℝ) (PP : Finset (IntegralGL₃ D.n)), 0 < c ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.lev 3, ∃ P ∈ PP, D.Red P c (act γ y)
def SiegelFiniteCuspCover : Prop := ∀ (D : LieLatticeDatum) P (c : ℝ), 0 < c → ∃ 𝒞 : Set D.Cusp, 𝒞.Finite ∧ ∀ y, D.Red P c y → ∃ a ∈ 𝒞, y ∈ a.set
def BoundedIntegralMatrixOfReduced : Prop := ∀ (D : LieLatticeDatum) P (c : ℝ), 0 < c → ∃ C : ℝ, ∀ U y N, D.Red P c y → D.Nor U y → D.Den U N →
  ∃ v : SquareMatrix₁₁ D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, cz (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • cz a - cz (v *ᵥ a)) ⬝ᵥ killingFormMatrix D.L ℚ *ᵥ x = 0
def ExistsFormBasis : Prop := ∀ (D : LieLatticeDatum) (M : ℕ), 0 < M → 3 ∣ M → ∃ (r : ℕ) (θ : CoordVector D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base M θ 𝒯
def ClosedIffZeroSetModerateGrowth : Prop := ForAllBases₂ fun D M _ _ θ => ∀ W, SiegelZilberPink.F.Closed D.X (SiegelZilberPink.F.fm θ) W ↔
  SiegelZilberPink.F.Closed D.X D.mods W ∧ orb (D.lev M) W = W
def AxSchanuelForArcs : Prop := ForAllBases₂ fun D _ _ _ θ => ∀ y c₀, D.Arc y → (∀ t ∈ Metric.ball (0 : ℂ) 1, θ (y t) c₀ ≠ 0) →
  ∃ U, D.Nor U (y 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.ws U (y 0)) ∧ ∀ a b,
    RkLe a (fun t => D.co D.y₀ (y t)) → RkLe b (fun t => SiegelZilberPink.F.rat θ c₀ (y t)) → D.md U (y 0) + 1 ≤ a + b
def SubvarietyGenericStructure : Prop := ForAllBases₂ fun D M _ _ θ => ∀ W, SiegelZilberPink.F.Subvariety D.X (SiegelZilberPink.F.fm θ) W →
  ∃ (B : Set (CoordVector D.n ℝ)) (h : CoordVector D.n ℝ → ℂ) (U : RationalSubspace₃ D.n), B ⊆ W ∧ h ∈ SiegelZilberPink.F.fm θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ orb (D.lev M) B) ∧
    (∀ f f', D.Hol f → D.Hol f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    (∀ y ∈ B, D.Tight U y ∧ B ⊆ D.ws U y) ∧ ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → IntegralGL₃ D.n),
      (∀ i, γ i ∈ D.lev M ∧ ∀ y ∈ B, act (γ i) y ∈ B) ∧
        ad D.L ℚ x = ∑ i, c i • ((γ i).1.map (Int.cast : ℤ → ℚ) - 1)
def CuspPointCounting : Prop := ForAllBases₂ fun D _ _ _ θ => ∀ (a : D.Cusp) V (ε : ℝ), SiegelZilberPink.F.Closed D.X (SiegelZilberPink.F.fm θ) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (CoordVector D.n ℝ)) (v : CoordVector D.n ℝ → SquareMatrix₁₁ D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ p ∈ a.set ∧ D.Keeps ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → CoordVector D.n ℝ) (w : ℂ → SquareMatrix₁₁ D.n ℂ),
      D.Arc y ∧ SiegelZilberPink.Hol (ent w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ RkLe 1 (ent w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.Keeps (w t) (y t)
def WeaklySpecialAlgebraic₂ : Prop := ForAllBases₂ fun D M _ _ θ => ∀ U y, D.Nor U y →
  SiegelZilberPink.F.Subvariety D.X (SiegelZilberPink.F.fm θ) (orb (D.lev M) (D.ws U y)) ∧
    SiegelZilberPink.F.dim D.X (SiegelZilberPink.F.fm θ) (orb (D.lev M) (D.ws U y)) = D.md U y
def ConjugateSpecialSubvariety : Prop := ∀ (S : Sys) (D : LieLatticeDatum) σ y y' u, (S.C D).Mark σ y y' u → D.sd y' = D.sd y ∧
  Carry u (D.mt y) (D.mt y') ∧ ∀ U, D.Tight U y → ∃ U', D.Tight U' y' ∧ Carry u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.md U' y' = D.md U y ∧
    ∀ x ∈ D.ws U y, ∃ x' ∈ D.ws U' y', ∃ v, (S.C D).Mark σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.lev 3,
      act γ '' D.ws U' y' = D.ws U' y' ∧ MatrixCongruentMod₂ N (v N) (γ.1 * u N)
def MarkingFunctoriality : Prop := ∀ (D D' : LieLatticeDatum) (C : D.Canon) (C' : D'.Canon) σ α y y' y'' u u'', D.Hom D' α → C.Mark σ y y' u →
  C'.Mark σ (α.map (Rat.cast : ℚ → ℝ) *ᵥ y) y'' u'' →
    ∃ β, D.Hom D' β ∧ Link u u'' α β ∧ y'' = β.map (Rat.cast : ℚ → ℝ) *ᵥ y'
def Real (D : LieLatticeDatum) {g : ℕ} (U : RationalSubspace₃ D.n) (ρ : CoordVector D.n ℚ →ₗ[ℚ] SiegelZilberPink.Mat g ℚ) (y : CoordVector D.n ℝ) (τ : SiegelZilberPink.Pt g) : Prop :=
  D.Tight U y ∧ τ ∈ SiegelZilberPink.siegel g ∧ Set.InjOn ρ U ∧ (∀ x ∈ U, SiegelZilberPink.IsSymplecticLie (ρ x) ∧ ∀ x' ∈ U,
    ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : CoordVector D.n ℝ →ₗ[ℝ] SiegelZilberPink.Mat g ℝ, (∀ x, r (cq x) = SiegelZilberPink.toR (ρ x)) ∧
      ∀ x ∈ rs U, SiegelZilberPink.cx τ * r x - r x * SiegelZilberPink.cx τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
def MarkingRigidity : Prop := ∀ (S : Sys) (D : LieLatticeDatum) (g : ℕ) U ρ σ y y' u (τ τ' : SiegelZilberPink.Pt g) v, Real D U ρ y τ →
  (S.C D).Mark σ y y' u → SiegelZilberPink.Mark σ τ τ' v → SiegelZilberPink.Cong 3 (v 3) 1 → ∃ U' ρ', Real D U' ρ' y' τ' ∧ Carry u U U' ∧
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : SiegelZilberPink.Mat g ℤ), cz a ∈ U → cz b ∈ U' →
      (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → SiegelZilberPink.toQ A = (d : ℚ) • ρ (cz a) → SiegelZilberPink.toQ B = (d : ℚ) • ρ' (cz b) →
        SiegelZilberPink.Cong N (v N * A) (B * v N)
def SelfMarkingFixesHodgeVectors : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) σ y u, C.Mark σ y y u → ∀ a, ad D.L ℝ y *ᵥ cq (cz a) = 0 →
  ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ a - a) i
def SpecialProperty : Prop := ∀ (S : Sys) (D : LieLatticeDatum), SiegelZilberPink.F.Spec D.X ((S.C D).θ 3) D.Spc D.spA D.SpecialComplexityLe ((S.C D).ζ 3)
def OrbitProperty₂ : Prop := ∀ (D : LieLatticeDatum) (κ : Type) [Fintype κ] (θ : CoordVector D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 →
  SiegelZilberPink.F.Orbit D.X θ D.spA D.SpecialComplexityLe
def ST : Prop := (∀ D : LieLatticeDatum, ∃ (r : ℕ) (θ : CoordVector D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base 3 θ 𝒯 ∧
  SiegelZilberPink.F.OptFinite D.X (SiegelZilberPink.F.fm θ) D.Spc) → ZilberPink
def EST (S : Sys) : Prop := ∀ D : LieLatticeDatum, ∃ c : ℕ, ∀ y k η, (S.C D).IsPointDefinedOver k y → (S.C D).House k y η →
  ∃ N, D.HasPointComplexity y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def PointHeightBound (S : Sys) : Prop := ∀ D : LieLatticeDatum, ∃ c : ℕ, ∀ y k N, (S.C D).IsPointDefinedOver k y → D.HasPointComplexity y N →
  (S.C D).House k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : RationalSubspace₃ D.n) (X : ℕ), U ≠ ⊥ ∧
    D.Tight U y ∧ U ≤ D.mt y ∧ D.Den U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def ExistsPointOfTightSubspace (S : Sys) : Prop := ∀ D : LieLatticeDatum, ∃ c : ℕ, ∀ y k U X, (S.C D).IsPointDefinedOver k y → D.Tight U y → U ≤ D.mt y → U ≠ ⊥ →
  D.Den U X → ∃ y₁ k₁, (S.C D).IsPointDefinedOver k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.mt y₁) < Module.finrank ℚ (D.mt y) ∧ ∀ N₁, D.HasPointComplexity y₁ N₁ → ∃ N, D.HasPointComplexity y N ∧ N ≤ (X + N₁ + 2) ^ c
def RationalComplexityBound (S : Sys) : Prop := ∀ D : LieLatticeDatum, SiegelZilberPink.F.ComplexityBoundOver D.X ((S.C D).θ 3) D.spA D.SpecialComplexityLe ⊥
def ComplexityBoundOfHeightBound : Prop := ∀ S, EST S → PointHeightBound S → ExistsPointOfTightSubspace S → RationalComplexityBound S
def DedekindZetaZeroFreeHalfPlane : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Type) [Field K] [NumberField K], ∃ f : ℂ → ℂ,
  DifferentiableOn ℂ f {s | 1 - δ < s.re} ∧ (∀ s, 1 < s.re → f s = (s - 1) * NumberField.dedekindZeta K s) ∧
    ∀ s, 1 - δ < s.re → f s ≠ 0

theorem top (W : Sys → Prop) (t : SiegelZilberPink.F.FormalFinitenessTheorem) (sys : ∃ S, W S) (spec : SpecialProperty) (orb : OrbitProperty₂) (st : ST)
    (est : ∀ S, W S → EST S) (ht : ∀ S, W S → EST S → PointHeightBound S) (lt : ∀ S, ExistsPointOfTightSubspace S) (cx : ComplexityBoundOfHeightBound) : ZilberPink := by
  obtain ⟨S, w⟩ := sys
  refine st fun D => ?_
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  exact ⟨_, _, _, b, t _ _ _ _ _ _ _ _ _ b.model (spec S D) (cx S (est S w) (ht S w (est S w)) (lt S) D) (orb D _ _ _ b)⟩

end ShimuraZilberPink
