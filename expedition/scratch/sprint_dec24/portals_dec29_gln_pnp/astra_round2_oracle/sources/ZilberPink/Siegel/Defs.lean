import ZilberPink.Siegel.Statement

noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev SymplecticIndex (g : ℕ) := Fin g ⊕ Fin g
abbrev Lie (g : ℕ) := LieSubalgebra ℚ (Mat g ℚ)
abbrev LevelCharacteristic (g M : ℕ) := SymplecticIndex g → Fin M
abbrev MatrixTensorSquare₂ (g : ℕ) (R : Type) := Matrix (SymplecticIndex g × SymplecticIndex g) (SymplecticIndex g × SymplecticIndex g) R
variable {g : ℕ}

def ex (z : ℂ) : ℂ := exp (2 * Real.pi * I * z)
def th (τ : Pt g) (y : SymplecticIndex g → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def thetaNull₂ (M : ℕ) (τ : Pt g) (c : LevelCharacteristic g M) : ℂ := th τ fun i => ((c i : ℕ) : ℚ) / M
def thFormsOver (K : Set ℂ) (M : ℕ) : Set (Pt g → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial (LevelCharacteristic g M) ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
    f = fun τ => eval (thetaNull₂ M τ) P}
def thForms (M : ℕ) : Set (Pt g → ℂ) := thFormsOver Set.univ M
def Par {κ : Type} (x y : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ y = s • x
def stab (g M : ℕ) : Subgroup (Sp g) :=
  Subgroup.closure {γ | ∀ τ ∈ siegel g, Par (thetaNull₂ M τ) (thetaNull₂ M (act γ.1 τ))}
def orb (Γ : Subgroup (Sp g)) (X : Set (Pt g)) : Set (Pt g) := {τ | ∃ γ ∈ Γ, ∃ τ' ∈ X, τ = act γ.1 τ'}
def Lev (P : ℕ → Prop) : Prop := ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
def ratio (M : ℕ) (c₀ : LevelCharacteristic g M) (τ : Pt g) (c : LevelCharacteristic g M) : ℂ := thetaNull₂ M τ c / thetaNull₂ M τ c₀
def DegLe (F : Subfield ℂ) (M d : ℕ) (τ : Pt g) : Prop :=
  ∃ L : IntermediateField F ℂ, FiniteDimensional F L ∧ Module.finrank F L ≤ d ∧
    ∀ c₀ c, ratio M c₀ τ c ∈ L
def rationalSiegelAction (α : Mat g ℚ) (τ : Pt g) : Pt g :=
  ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₂) *
    ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂)⁻¹
def Reduced (c : ℝ) (τ : Pt g) : Prop :=
  τ ∈ siegel g ∧ (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ (τ i i).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m) ∧ ∀ i j, |(τ i j).re| ≤ 1 / 2

def cx (τ : Pt g) : Mat g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def toR (A : Mat g ℚ) : Mat g ℝ := A.map (Rat.cast : ℚ → ℝ)
def toQ (A : Mat g ℤ) : Mat g ℚ := A.map (Int.cast : ℤ → ℚ)
def IsSymplecticLie {R : Type} [CommRing R] (A : Mat g R) : Prop := Aᵀ * J (Fin g) R + J (Fin g) R * A = 0
def InSymplecticLieAlgebra₂ (𝔩 : Lie g) : Prop := ∀ A ∈ 𝔩, IsSymplecticLie A
abbrev rs (𝔩 : Lie g) : Submodule ℝ (Mat g ℝ) := realSpan (𝔩 : Set (Mat g ℚ))
def Nor (𝔩 : Lie g) (τ : Pt g) : Prop :=
  τ ∈ siegel g ∧ InSymplecticLieAlgebra₂ 𝔩 ∧ ∀ A ∈ 𝔩, cx τ * toR A - toR A * cx τ ∈ rs 𝔩
def anti (τ : Pt g) : Submodule ℝ (Mat g ℝ) :=
  LinearMap.ker (LinearMap.mulLeft ℝ (cx τ) + LinearMap.mulRight ℝ (cx τ))
def ws (𝔩 : Lie g) (τ₀ : Pt g) : Set (Pt g) := {τ ∈ siegel g | cx τ - cx τ₀ ∈ rs 𝔩}
def md (𝔩 : Lie g) (τ : Pt g) : ℕ := Module.finrank ℝ ↥(rs 𝔩 ⊓ anti τ) / 2
def Tight (𝔩 : Lie g) (τ : Pt g) : Prop := Nor 𝔩 τ ∧ ∀ 𝔩' : Lie g, rs 𝔩 ⊓ anti τ ≤ rs 𝔩' → 𝔩 ≤ 𝔩'
def Adm (𝔥 : Lie g) (τ : Pt g) : Prop := τ ∈ siegel g ∧ InSymplecticLieAlgebra₂ 𝔥 ∧ cx τ ∈ rs 𝔥
def mt (τ : Pt g) : Lie g := sInf {𝔥 | cx τ ∈ rs 𝔥}
def sd (τ : Pt g) : ℕ := md (mt τ) τ
def Den (U : Set (Mat g ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : Mat g ℤ, ∃ B : Mat g ℤ, toQ B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • toQ A - toQ B) * Y).trace = 0
def IsCMPoint₂ (τ : Pt g) : Prop := τ ∈ siegel g ∧ ∃ t : Mat g ℚ, IsSymplecticLie t ∧
  ∀ A : Mat g ℚ, IsSymplecticLie A → A * t = t * A → cx τ * toR A = toR A * cx τ

def Cong (N : ℕ) (A B : Mat g ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
structure Mark (σ : ℂ ≃+* ℂ) (τ τ' : Pt g) (u : ℕ → Mat g ℤ) : Prop where
  src : τ ∈ siegel g
  tgt : τ' ∈ siegel g
  coh : ∀ N N', 0 < N' → N ∣ N' → Cong N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    Cong N ((u N)ᵀ * J (Fin g) ℤ * u N) (k • J (Fin g) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : SymplecticIndex g → ℤ,
    σ (th τ fun i => (y i : ℚ) / N) = κ * th τ' fun i => ((u N' *ᵥ y) i : ℚ) / N
def Link (u₁ u₂ : ℕ → Mat g ℤ) (α β : Mat g ℚ) : Prop :=
  ∃ (D : ℕ) (A B : Mat g ℤ), 0 < D ∧ toQ A = (D : ℚ) • α ∧ toQ B = (D : ℚ) • β ∧
    ∀ N, 0 < N → Cong N (u₂ N * A) (B * u₁ N)
def Carry (u : ℕ → Mat g ℤ) (U U' : Set (Mat g ℚ)) : Prop :=
  ∀ N, 0 < N → ∀ A : Mat g ℤ, toQ A ∈ U → ∃ B : Mat g ℤ, toQ B ∈ U' ∧ Cong N (u N * A) (B * u N)

def Hol {κ : Type} (f : ℂ → κ → ℂ) : Prop := ∀ i, DifferentiableOn ℂ (fun t => f t i) (Metric.ball 0 1)
def RkLe {κ : Type} (r : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (r + 1) → κ, ∃ P : MvPolynomial (Fin (r + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (fun i => f t (j i)) P = 0
def ent {κ : Type} (A : ℂ → Matrix κ κ ℂ) (t : ℂ) (p : κ × κ) : ℂ := A t p.1 p.2
def Arc (τ : ℂ → Pt g) : Prop :=
  Hol (ent τ) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ siegel g) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, τ t ≠ τ 0
def app {R : Type} [CommRing R] (v : MatrixTensorSquare₂ g R) (Y : Mat g R) : Mat g R :=
  Matrix.of fun i j => ∑ q : SymplecticIndex g × SymplecticIndex g, v (i, j) q * Y q.1 q.2
def omL (τ : Pt g) : Matrix (Fin g) (SymplecticIndex g) ℂ := fromCols (1 : Pt g) (-τ)
def omR (τ : Pt g) : Matrix (SymplecticIndex g) (Fin g) ℂ := fromRows τ (1 : Pt g)
def Keeps (v : MatrixTensorSquare₂ g ℂ) (τ : Pt g) : Prop := ∀ Y : Mat g ℂ,
  (omL τ * Y * omR τ = 0 → omL τ * app v Y * omR τ = 0) ∧
  (omL τ * Y = 0 ∧ Y * omR τ = 0 → omL τ * app v Y = 0 ∧ app v Y * omR τ = 0)

structure Base (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (LevelCharacteristic g M))) : Prop where
  hol : ∀ i, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => thetaNull₂ M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ siegel g}
  card : ∀ T ∈ 𝒯, T.card = 4 ^ g
  mono : ∀ γ : Sp g, ∃ (π : LevelCharacteristic g M ≃ LevelCharacteristic g M) (ζ : LevelCharacteristic g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
    (∀ T ∈ 𝒯, T.map π.toEmbedding ∈ 𝒯) ∧ ∀ τ ∈ siegel g, ∃ s : ℂ, s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
      ∀ i, thetaNull₂ M (act γ.1 τ) (π i) = s * ζ i * thetaNull₂ M τ i
  chi : ∀ τ ∈ siegel g, ∃ T ∈ 𝒯, ∏ i ∈ T, thetaNull₂ M τ i ≠ 0
  decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ τ, Reduced c τ → (∃ i, δ ≤ ‖thetaNull₂ M τ i‖) ∧ (∀ i, ‖thetaNull₂ M τ i‖ ≤ C) ∧
    ∀ T ∈ 𝒯, ‖∏ i ∈ T, thetaNull₂ M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))
  image : ∀ x : LevelCharacteristic g M → ℂ, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial (LevelCharacteristic g M) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ siegel g, eval (thetaNull₂ M τ) P = 0) → eval x P = 0) → ∃ τ ∈ siegel g, Par (thetaNull₂ M τ) x
  sep : ∀ τ ∈ siegel g, ∀ τ' ∈ siegel g, Par (thetaNull₂ M τ) (thetaNull₂ M τ') → ∃ γ ∈ stab g M, τ' = act γ.1 τ
  cong : ∀ γ ∈ stab g M, Cong (2 * M) γ.1 1 ∨ Cong (2 * M) γ.1 (-1)
  immersionCondition : ∀ τ ∈ siegel g, ∀ (Δ : Pt g) (s : ℂ), Δ.IsSymm →
    (∀ i, deriv (fun t : ℂ => thetaNull₂ M (τ + t • Δ) i) 0 = s * thetaNull₂ M τ i) → Δ = 0
def ThetaBaseExists : Prop := ∀ g (c : ℝ), 0 < c → Lev fun M => 4 ∣ M ∧ ∃ 𝒯, Base g M c 𝒯
def SiegelReductionExists : Prop := ∀ g, ∃ c : ℝ, 0 < c ∧ ∀ τ ∈ siegel g, ∃ γ : Sp g, Reduced c (act γ.1 τ)
def ImmersedSubsetFillsVariety : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ)
  (n : ℕ) (A : Set (κ → ℂ)), P.IsPrime → vanishingIdeal ℂ A = P →
  (∀ q : Fin (n + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ P) →
  (∀ x ∈ closure A, eval x h ≠ 0 → x ∈ A) →
  (∀ x ∈ A, eval x h ≠ 0 → ∃ (Φ : (Fin n → ℂ) → κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
    DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
    ∀ w ∈ Metric.ball (0 : Fin n → ℂ) r, Φ w ∈ A) →
  ∀ x ∈ zeroLocus ℂ P, eval x h ≠ 0 → x ∈ A

def AxSchanuelOnArc : Prop := ∀ g, Lev fun M => ∀ (τ : ℂ → Pt g) (c₀ : LevelCharacteristic g M), Arc τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, thetaNull₂ M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, Nor 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ ws 𝔩 (τ 0)) ∧
    ∀ a b, RkLe a (ent τ) → RkLe b (fun t => ratio M c₀ (τ t)) → md 𝔩 (τ 0) + 1 ≤ a + b
def FixedPartForBranch : Prop := ∀ g, Lev fun M => ∀ W : Set (Pt g), Subvariety (thForms M) W →
  ∃ (B : Set (Pt g)) (h : Pt g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ thForms M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ orb (stab g M) B) ∧
    (∀ M', ∀ f ∈ thForms M', ∀ f' ∈ thForms M', (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) ∧
    (∀ τ ∈ B, Tight 𝔩 τ ∧ B ⊆ ws 𝔩 τ) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → Sp g),
      (∀ i, γ i ∈ stab g M ∧ ∀ τ ∈ B, act (γ i).1 τ ∈ B) ∧ ∀ Y : Mat g ℚ, IsSymplecticLie Y →
        A * Y - Y * A = ∑ i, c i • (toQ (γ i).1 * Y * toQ (γ i)⁻¹.1 - Y)
def ThetaPointCount : Prop := ∀ g, Lev fun M => ∀ (V : Set (Pt g)) (c ε : ℝ), Closed (thForms M) V → 0 < c → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (Pt g)) (v : Pt g → MatrixTensorSquare₂ g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ Reduced c p ∧ Keeps ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → Pt g) (w : ℂ → MatrixTensorSquare₂ g ℂ),
      Arc τ ∧ Hol (ent w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ RkLe 1 (ent w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ Keeps (w t) (τ t)
def ComplexityBoundOn (F : Subfield ℂ) (M : ℕ) (V : Set (Pt g)) : Prop := ∃ c κ : ℕ, ∀ d : ℕ, ∀ τ ∈ V, DegLe F M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), Adm 𝔥 τ ∧ md 𝔥 τ = sd τ ∧ Den (𝔥 : Set (Mat g ℚ)) N ∧ N ≤ c * d ^ κ
def SiegelComplexityBound : Prop := ∀ g, Lev fun M => ComplexityBoundOn ⊥ M (siegel g)

def GaloisMarkingExists : Prop := ∀ g, Lev fun M => ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ siegel g, ∃ τ' u, Mark σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def GaloisMarkingSymplecticCompat : Prop := ∀ g σ (τ τ' τ'' : Pt g) u u'' (α : Mat g ℚ), α ∈ symplecticGroup (Fin g) ℚ →
  Mark σ τ τ' u → Mark σ (rationalSiegelAction α τ) τ'' u'' →
    ∃ β ∈ symplecticGroup (Fin g) ℚ, Link u u'' α β ∧ τ'' = rationalSiegelAction β τ'
def GaloisMarkingInverse : Prop := ∀ g σ (τ τ' : Pt g) u, Mark σ τ τ' u →
  (∃ u', Mark σ.symm τ' τ u' ∧ ∀ N, 0 < N → Cong N (u' N * u N) 1) ∧
  ∀ φ : Mat g ℚ, cx τ * toR φ = toR φ * cx τ → ∃ φ', Link u u φ φ' ∧ cx τ' * toR φ' = toR φ' * cx τ'
def GaloisMarkingComposition : Prop := ∀ g, (∀ σ σ' (τ τ' τ'' : Pt g) u u', Mark σ τ τ' u → Mark σ' τ' τ'' u' →
    Mark (σ.trans σ') τ τ'' fun N => u' N * u N) ∧
  ∀ γ : Sp g, ∀ τ ∈ siegel g, Cong 4 γ.1 1 ∨ Cong 4 γ.1 (-1) → Mark (RingEquiv.refl ℂ) τ (act γ.1 τ) fun _ => γ.1
def WeaklySpecialAlgebraic : Prop := ∀ g, Lev fun M => ∀ (𝔩 : Lie g) τ, Nor 𝔩 τ →
  Subvariety (thForms M) (orb (stab g M) (ws 𝔩 τ)) ∧ dim (thForms M) (orb (stab g M) (ws 𝔩 τ)) = md 𝔩 τ
def WeaklySpecialConjugate : Prop := ∀ g σ (τ τ' : Pt g) u, Mark σ τ τ' u → sd τ' = sd τ ∧
  ∀ 𝔩 : Lie g, Tight 𝔩 τ → ∃ 𝔩' : Lie g, Tight 𝔩' τ' ∧ Carry u 𝔩 𝔩' ∧
    Module.finrank ℚ 𝔩' = Module.finrank ℚ 𝔩 ∧ md 𝔩' τ' = md 𝔩 τ ∧ (𝔩 ≤ mt τ → 𝔩' ≤ mt τ') ∧
    ∀ τ₁ ∈ ws 𝔩 τ, ∃ τ₁' ∈ ws 𝔩' τ', ∃ u₁, Mark σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : Sp g,
      Cong 4 γ.1 1 ∧ act γ.1 '' ws 𝔩' τ' = ws 𝔩' τ' ∧ Cong N (u₁ N) (γ.1 * u N)
def ReducedIntegralTensorBound : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔩 : Lie g) τ N, Reduced c τ → Nor 𝔩 τ →
  Den (𝔩 : Set (Mat g ℚ)) N → ∃ v : MatrixTensorSquare₂ g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : Mat g ℤ, toQ (app v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • toQ A - toQ (app v A)) * Y).trace = 0
def ZPth : Prop := ∀ g, Lev fun M => Sound (thForms M) (stab g M) ∧ OptFinite (thForms M) (stab g M)

end SiegelZilberPink
