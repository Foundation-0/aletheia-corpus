import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part04
import ZilberPink.Siegel.SiegelMethodStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g : ℕ}
def thT (τ : Pt g) (y : NN g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) - y (.inr j)) / 2 +
    (fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) + (fun j => y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) / 2)
def thC (τ : Pt g) (y : NN g → ℂ) : ℂ := ∑' n, thT τ y n
def thetaFirstMoment (τ : Pt g) (y : NN g → ℂ) (j : Fin g) : ℂ := ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * thT τ y n
def IsSiegelSizeBounded (v : SymmetricCoordinateSpace g) (X : ℝ) : Prop :=
  (∀ p, ‖v p‖ ≤ X) ∧ ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ (sym v).map im *ᵥ m)
def IsHolomorphicModerateGrowth (F : SymmetricCoordinateSpace g → ℂ) : Prop := AnalyticOnNhd ℂ F (HS g) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ HS g, ∀ X : ℝ, 1 ≤ X → IsSiegelSizeBounded v X → ‖F v‖ ≤ C * X ^ n
def ThetaModelDomain (M : ℕ) (c₀ : LevelCharacteristic g M) (T : Finset (LevelCharacteristic g M)) : Set (SymmetricCoordinateSpace g) :=
  {v ∈ HS g | thetaNull₂ M (sym v) c₀ ≠ 0 ∧ chi M T (sym v) ≠ 0}
def thetaAffineCoord (M : ℕ) (c₀ : LevelCharacteristic g M) (T : Finset (LevelCharacteristic g M)) (v : SymmetricCoordinateSpace g) (j : Option (LevelCharacteristic g M)) : ℂ :=
  j.elim (thetaNull₂ M (sym v) c₀ ^ 4 ^ g / chi M T (sym v)) (ratio M c₀ (sym v))
def IsTh {M : ℕ} (U : Unif g (Option (LevelCharacteristic g M))) (c₀ : LevelCharacteristic g M) (T : Finset (LevelCharacteristic g M)) : Prop :=
  U.Γ = stab g M ∧ U.Ω = ThetaModelDomain M c₀ T ∧ U.x = thetaAffineCoord M c₀ T
variable {m : Type} [Fintype m]
structure DifferentialFunctionAlgebra (U : Unif g m) (f : UpperTriangleIndex g → m) (𝓜 : Subalgebra ℂ (SymmetricCoordinateSpace g → ℂ)) : Prop where
  an : ∀ φ ∈ 𝓜, AnalyticOnNhd ℂ φ U.Ω
  der : ∀ φ ∈ 𝓜, ∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓜
  co : ∀ p, (fun v => v p) ∈ 𝓜 ∧ (fun v => U.x v (f p)) ∈ 𝓜
  alg : ∀ φ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (actV γ v) = φ v) → AlgOn U.Ω (fun v p => U.x v (f p)) φ
  coordinatesAlgebraicOnDomain : ∀ j, AlgOn U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
structure Fld (U : Unif g m) (𝓜 : Subalgebra ℂ (SymmetricCoordinateSpace g → ℂ)) (v1 : SymmetricCoordinateSpace g) (X : UpperTriangleIndex g → SymmetricCoordinateSpace g → SymmetricCoordinateSpace g)
    (G : SymmetricCoordinateSpace g → Mat g ℂ) : Prop where
  memX : ∀ p q, (fun v => X p v q) ∈ 𝓜
  memG : ∀ i j, (fun v => G v i j) ∈ 𝓜
  invX : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (actV γ) v (X p v) = X p (actV γ v)
  equi : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, G (actV γ v) = ε • (spR ℂ γ * G v)
  flag : ∀ v ∈ U.Ω, (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂
  ind : LinearIndependent ℂ fun p => X p v1
  det : (G v1).det ≠ 0
end

def M0a : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (ι : Type) (c : ι → ℂ) (ℓ : ι → E →L[ℂ] ℂ)
  (v : E) (r : ℝ), 0 < r → Summable (fun n => ‖c n‖ * Real.exp ((ℓ n v).re + r * ‖ℓ n‖)) →
    AnalyticAt ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v ∧
    ∀ z, HasSum (fun n => c n * ℓ n z * exp (ℓ n v)) (fderiv ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v z)
def M0b : Prop := ∀ g : ℕ, (∀ (τ : Pt g) (y : NN g → ℚ), th τ y = thC τ fun i => (y i : ℂ)) ∧
  ∀ v ∈ HS g, ∀ y : NN g → ℂ, AnalyticAt ℂ (fun p : SymmetricCoordinateSpace g × (NN g → ℂ) => thC (sym p.1) p.2) (v, y) ∧
    (∀ j, AnalyticAt ℂ (fun p : SymmetricCoordinateSpace g × (NN g → ℂ) => thetaFirstMoment (sym p.1) p.2 j) (v, y)) ∧
    (∀ η, fderiv ℂ (thC (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : Pt g) *ᵥ thetaFirstMoment (sym v) y + (thC (sym v) y / 2) • y))) ∧
    ∀ t : Fin g → ℂ, ∃ κ : ℂ, κ ≠ 0 ∧
      thetaFirstMoment (sym v) (y + fromRows (sym v) (1 : Pt g) *ᵥ t) = κ • (thetaFirstMoment (sym v) y - thC (sym v) y • t)
def ThetaSeriesAnalyticImplication : Prop := M0a → M0b
def M0c : Prop := ∀ (g : ℕ) (y : NN g → ℚ), IsHolomorphicModerateGrowth (fun v : SymmetricCoordinateSpace g => th (sym v) y) ∧
  ∀ j, IsHolomorphicModerateGrowth fun v : SymmetricCoordinateSpace g => thetaFirstMoment (sym v) (fun i => (y i : ℂ)) j
def ThetaModerateGrowthImplication : Prop := M0b → M0c
def M0d : Prop := ∀ (ι : Type) [Fintype ι] (f : (ι → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ →
  (∀ y : ι → ℚ, f (fun i => (y i : ℂ)) = 0) → ∀ y, f y = 0
def M0e : Prop := ∀ g : ℕ, ∃ 𝓗 : Subalgebra ℂ (SymmetricCoordinateSpace g → ℂ), (∀ F, F ∈ 𝓗 ↔ IsHolomorphicModerateGrowth F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
  ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗
def ModerateGrowthAlgebraImplication : Prop := J3 → M0e
def M0f : Prop := ∀ g : ℕ, (∀ γ : Sp g, ∃ C : ℝ, ∀ v ∈ HS g, ∀ X : ℝ, 1 ≤ X → IsSiegelSizeBounded v X → IsSiegelSizeBounded (actV γ v) (C * X ^ 6)) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ τ : Pt g, Reduced c τ → IsSiegelSizeBounded (upperTriangleCoords τ) (C * (1 + trIm τ))
def ComplexStructureBoundsImplication : Prop := J2 → J3 → M0f
def M1a : Prop := ∀ (g L : ℕ) (τ : Pt g) (y k : NN g → ℤ), 0 < L →
  thC τ (fun i => (y i : ℂ) / L + 2 * L * k i) = thC τ (fun i => (y i : ℂ) / L) ∧
  thetaFirstMoment τ (fun i => (y i : ℂ) / L + 2 * L * k i) = thetaFirstMoment τ fun i => (y i : ℂ) / L
def M1b : Prop := ∀ (g : ℕ) (γ : Sp g), Cong 4 γ.1 1 → ∀ v ∈ HS g, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : NN g → ℂ,
  thC (sym v) y = κ * thC (sym (actV γ v)) (spR ℂ γ *ᵥ y) ∧
  den γ.1 (sym v) *ᵥ thetaFirstMoment (sym v) y = κ • thetaFirstMoment (sym (actV γ v)) (spR ℂ γ *ᵥ y)
def ThetaTransformationLawImplication : Prop := GaloisMarkingComposition → J2 → J2g → M0b → M0d → M1b
def M1c : Prop := ∀ g : ℕ, ∀ v ∈ HS g, (∃ y, th (sym v) y ≠ 0) →
  ∃ y : Fin g → NN g → ℚ, (of fun j a => thetaFirstMoment (sym v) (fun i => (y a i : ℂ)) j).det ≠ 0
def FirstMomentsSpanImplication : Prop := M0b → M0d → M1c
def M1d : Prop := ∀ (g : ℕ) (y₀ : NN g → ℚ), ∀ v1 ∈ HS g, th (sym v1) y₀ ≠ 0 → ∃ (L₁ : ℕ) (W : SymmetricCoordinateSpace g → Pt g), 0 < L₁ ∧
  (∀ i j, IsHolomorphicModerateGrowth fun v => W v i j) ∧ (W v1).det ≠ 0 ∧ ∀ γ : Sp g, Cong (2 * L₁) γ.1 1 ∨ Cong (2 * L₁) γ.1 (-1) →
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ HS g,
      th (sym v) y₀ • W (actV γ v) = (ε * th (sym (actV γ v)) y₀) • (den γ.1 (sym v) * W v)
def FirstMomentMatrixImplication : Prop := M0b → M0c → M1a → M1b → M1c → M1d
def M1w : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∃ n : ℕ, 0 < n ∧ ∀ γ ∈ stab g M, ∀ τ ∈ siegel g, ∀ c,
  thetaNull₂ M (act γ.1 τ) c ^ (2 * n) = (den γ.1 τ).det ^ n * thetaNull₂ M τ c ^ (2 * n)
def ThetaConstantWeightImplication : Prop := SiegelZilberPink.A2 → M1w
def M3 : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ c₀, ∀ v ∈ HS g, thetaNull₂ M (sym v) c₀ ≠ 0 → ∃ f : UpperTriangleIndex g → LevelCharacteristic g M,
  Function.Injective (fderiv ℂ (fun y p => ratio M c₀ (sym y) (f p)) v)
def M3_of : Prop := J2 → M0c → M3
def M2 : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∃ U : Unif g (Option (LevelCharacteristic g M)), IsTh U c₀ T
def M2_of : Prop := SiegelZilberPink.A2 → PropernessOffBoundary → J2 → J2g → J3 → M0c → M3 → M2
def FullSymplecticWeaklySpecial : Prop := ∀ g, ∀ τ ∈ siegel g, ∃ 𝔩 : Lie g, Nor 𝔩 τ ∧ ws 𝔩 τ = siegel g ∧ md 𝔩 τ ≤ Fintype.card (UpperTriangleIndex g)
def FullSymplecticOfParts : Prop := J1 → J2 → MemRealSpanIffRationalDuals → A1b → SiegelEvaluationKernelLemma → FullSymplecticWeaklySpecial
def M4 : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ (b : ℕ) (u : Pt g → ℂ) (c₀ : LevelCharacteristic g M) (f : UpperTriangleIndex g → LevelCharacteristic g M), IsThetaLikeForm M b u →
  AlgOn {v ∈ HS g | thetaNull₂ M (sym v) c₀ ≠ 0} (fun v p => ratio M c₀ (sym v) (f p)) fun v => u (sym v) / thetaNull₂ M (sym v) c₀ ^ b
def M4_of : Prop := SiegelZilberPink.A2 → A7 → FullSymplecticWeaklySpecial → M4
def M5 : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ T ∈ 𝒯, ∀ (k : ℕ) (F : SymmetricCoordinateSpace g → ℂ), IsHolomorphicModerateGrowth F →
  (∀ γ ∈ stab g M, ∀ v ∈ HS g, ∀ s : ℂ, thetaNull₂ M (sym (actV γ v)) = s • thetaNull₂ M (sym v) → chi M T (sym v) ≠ 0 →
    F (actV γ v) = s ^ k * F v) → IsThetaLikeForm M (k + 4 ^ g) fun τ => chi M T τ * F (upperTriangleCoords τ)
def M5_of : Prop := SiegelZilberPink.A2 → J2 → J2g → M0f → M5
def M7 : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ U : Unif g (Option (LevelCharacteristic g M)), IsTh U c₀ T →
  ∀ f : UpperTriangleIndex g → LevelCharacteristic g M, ∃ 𝓜, DifferentialFunctionAlgebra U (fun p => some (f p)) 𝓜 ∧ (∀ F, IsHolomorphicModerateGrowth F → F ∈ 𝓜) ∧
    (fun v => (thetaNull₂ M (sym v) c₀)⁻¹) ∈ 𝓜
def M7_of : Prop := SiegelZilberPink.A2 → J2 → N0 → M0c → M0e → M4 → M5 → M7
def M6a : Prop := ∀ (g : ℕ) (γ : Sp g) (v z : SymmetricCoordinateSpace g), (den γ.1 (sym v)).det ≠ 0 →
  (den γ.1 (sym v))ᵀ * sym (fderiv ℂ (actV γ) v z) * den γ.1 (sym v) = sym z
def M6a_of : Prop := U1 → J2g → M6a
def M6b : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : Unif g m) (f : UpperTriangleIndex g → m) 𝓜, DifferentialFunctionAlgebra U f 𝓜 → ∀ v1 ∈ U.Ω,
  ∀ (W : SymmetricCoordinateSpace g → Pt g) (ι : SymmetricCoordinateSpace g → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (W v1).det ≠ 0 → ι v1 ≠ 0 → (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (actV γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (actV γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ X G, Fld U 𝓜 v1 X G
def M6b_of : Prop := U1 → J2 → J2g → M6a → M6b
def M6c : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : Unif g m) (f : UpperTriangleIndex g → m) 𝓜, DifferentialFunctionAlgebra U f 𝓜 → ∀ v1 ∈ U.Ω,
  Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ X G, Fld U 𝓜 v1 X G →
    ∃ C : Conn U v1, C.f = f ∧ C.Gt = G ∧ C.μ = 1
def M6c_of : Prop := U1 → J2g → N0 → M6c
def ThetaConnectionExists : Prop := ∀ g M 𝒯, Lvl g M 𝒯 → ∀ c₀, ∀ v1 ∈ HS g, thetaNull₂ M (sym v1) c₀ ≠ 0 →
  ∃ (L : ℕ) (U : Unif g (Option (LevelCharacteristic g L))) (C : Conn U v1) (f : UpperTriangleIndex g → LevelCharacteristic g M), U.Ω ⊆ HS g ∧
    ∀ v p, U.x v (C.f p) = ratio M c₀ (sym v) (f p)
def ThetaConnectionExistsOfParts : Prop := GoodLevelExists → J2 → J2g → M1d → M1w → M2 → M3 → M7 → M6b → M6c → ThetaConnectionExists
def AS_of : Prop := GoodLevelExists → J2 → A1d → T3 → ThetaConnectionExists → AxSchanuelUniformisation → SiegelZilberPink.AxSchanuelOnArc

theorem conn_and_M2_and_M0c_of_parts (gal : GaloisMarkingComposition) (lvl : GoodLevelExists) (a2 : SiegelZilberPink.A2) (a7 : A7) (loc : PropernessOffBoundary) (u1 : U1) (j1 : J1) (j2 : J2)
    (j2g : J2g) (j3 : J3) (a1a : MemRealSpanIffRationalDuals) (a1b : A1b) (a4b : SiegelEvaluationKernelLemma) (n0 : N0) (m0a : M0a) (m0b : ThetaSeriesAnalyticImplication) (m0c : ThetaModerateGrowthImplication)
    (m0d : M0d) (m0e : ModerateGrowthAlgebraImplication) (m0f : ComplexStructureBoundsImplication) (m1a : M1a) (m1b : ThetaTransformationLawImplication) (m1c : FirstMomentsSpanImplication) (m1d : FirstMomentMatrixImplication)
    (m1w : ThetaConstantWeightImplication) (m3 : M3_of) (m2 : M2_of) (full : FullSymplecticOfParts) (m4 : M4_of) (m5 : M5_of) (m7 : M7_of)
    (m6a : M6a_of) (m6b : M6b_of) (m6c : M6c_of) (conn : ThetaConnectionExistsOfParts) : ThetaConnectionExists ∧ M2 ∧ M0c :=
  have b := m0b m0a
  have c := m0c b
  have m2' := m2 a2 loc j2 j2g j3 c (m3 j2 c)
  ⟨conn lvl j2 j2g (m1d b c m1a (m1b gal j2 j2g b m0d) (m1c b m0d)) (m1w a2) m2' (m3 j2 c)
    (m7 a2 j2 n0 c (m0e j3) (m4 a2 a7 (full j1 j2 a1a a1b a4b)) (m5 a2 j2 j2g (m0f j2 j3)))
    (m6b u1 j2 j2g (m6a u1 j2g)) (m6c u1 j2g n0), m2', c⟩
end SiegelZilberPink.AxSchanuelOnArc
