import ZilberPink.Shimura.Reduction
import ZilberPink.AbelianType.Statements.ZilberPink

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.Lie
open Matrix Complex
variable {n : ℕ} (L : LieLat n)

def br (R : Type) [CommRing R] (x y : Fin n → R) : Fin n → R := ad L R x *ᵥ y
def Sub {R : Type} [Field R] (U : Submodule R (Fin n → R)) : Prop := ∀ x ∈ U, ∀ y ∈ U, br L R x y ∈ U
def Aut {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) : Prop := IsUnit g ∧ ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g

def qf (J : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(killingFormMatrix L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))
def pp (J : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (mulVecLin (1 + ad L ℝ J ^ 2))
def ball (J : Fin n → ℝ) : Set (Fin n → ℝ) := {b ∈ pp L J | (qf L J * (1 - ad L ℝ b ^ 2)).PosDef}
def Phi (J b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ J
def xi (J b : Fin n → ℝ) : Fin n → ℂ := cc b + I • cc (br L ℝ J b)
def ex2 (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ x + (2 : ℂ)⁻¹ • ad L ℂ x ^ 2
structure IsSpectralFrame (J b : Fin n → ℝ) {s : ℕ} (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ) : Prop where
  sum : b = ∑ a, t a • c a
  pos : ∀ a, 0 < t a ∧ c a ≠ 0 ∧ c a ∈ pp L J ∧ ad L ℝ (c a) ^ 3 *ᵥ J = ad L ℝ (c a) *ᵥ J
  ort : ∀ a a', a ≠ a' → br L ℝ (c a) (c a') = 0 ∧ br L ℝ (c a) (br L ℝ (c a') J) = 0
  signedSumWeightPolynomialEqZero : ∀ ε : Fin s → ℤˣ, let A := ad L ℝ (∑ a, ε a • c a); A * (A ^ 2 - 1) * ((4 : ℝ) • A ^ 2 - 1) = 0
def ExistsSpectralFrame : Prop := ∀ n (L : LieLat n), ∀ J ∈ pts L, ∀ b ∈ pp L J, ∃ (s : ℕ) (t : Fin s → ℝ) (c : Fin s → Fin n → ℝ),
  IsSpectralFrame L J b t c ∧ (b ∈ ball L J ↔ ∀ a, t a < 1) ∧ ∀ U, Sub L U → (∀ x ∈ U, br L ℝ J x ∈ U) → b ∈ U → ∀ a, c a ∈ U
def HarishChandraEmbedding : Prop := ∀ n (L : LieLat n), ∀ J ∈ pts L, Set.BijOn (Phi L J) (ball L J) (dom L J) ∧ Convex ℝ (ball L J) ∧
  Bornology.IsBounded (ball L J) ∧ IsClosed (dom L J) ∧ Module.finrank ℝ (pp L J) = 2 * complexDimension L J ∧
  (∀ J' ∈ dom L J, ∃ Y ∈ pp L J, Aut L (NormedSpace.exp (ad L ℝ Y)) ∧ J' = NormedSpace.exp (ad L ℝ Y) *ᵥ J) ∧
  ∀ b ∈ ball L J, Aut L (ex2 L (xi L J b)) ∧ (∀ B, IsFrame L J J B → IsFrame L J (Phi L J b) (ex2 L (xi L J b) * of B)) ∧
    ∀ U, Sub L U → (∀ x ∈ U, br L ℝ J x ∈ U) → (Phi L J b - J ∈ U ↔ b ∈ U)
def DomainChartAgreement : Prop := ∀ D : LieLatticeDatum, ∀ y ∈ D.X, dom D.L y = D.X ∧ pp D.L y = D.pp y ∧ ∀ b ∈ ball D.L y,
  D.co y (Phi D.L y b) = xi D.L y b ∧ D.Tr (xi D.L y b) y (Phi D.L y b)
def FrameNormFormula : Prop := ∀ n (L : LieLat n), ∀ J ∈ pts L, ∀ b ∈ ball L J, ∀ s (t : Fin s → ℝ) c, IsSpectralFrame L J b t c → ∀ B, IsFrame L J J B →
  ((ex2 L (xi L J b) * of B)ᴴ * killingFormMatrix L ℂ * (ex2 L (xi L J b) * of B)).det =
    (∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ killingFormMatrix L ℝ *ᵥ c a) : ℝ) * ((of B)ᴴ * killingFormMatrix L ℂ * of B).det
def NormaliserInParabolic : Prop := ∀ n (L : LieLat n) (K : Type) [Field K] [CharZero K], (pts L).Nonempty → ∀ U : Submodule K (Fin n → K),
  Sub L U → U ≠ ⊥ → (∀ x ∈ U, IsNilpotent (ad L K x)) → ∃ h : Fin n → K,
    let W := fun k : ℤ => Module.End.eigenspace (mulVecLin (ad L K h)) k
    ⨆ k, W k = ⊤ ∧ U ≤ ⨆ k > 0, W k ∧
      ∀ g, Aut L g → U.map (mulVecLin g) = U → (⨆ k > 0, W k).map (mulVecLin g) = ⨆ k > 0, W k

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
inductive Orb (ϖ : ι → ℤ) : (ι → ℤ) → Prop
  | z : Orb ϖ 0
  | s (m : ι → ℤ) (i : ι) : Orb ϖ m → Orb ϖ (m + Pi.single i ((ϖ - m ᵥ* A) i))
def Root (v : ι → ℤ) : Prop := ∃ i m, Orb A (A i) m ∧ v = Pi.single i 1 - m
def IsMinusculeCoweight (μ : ι → ℤ) : Prop := ∀ v, Root A v → |v ⬝ᵥ μ| ≤ 1
def IsMinusculeWeight (ϖ : ι → ℤ) : Prop := ϖ ≠ 0 ∧ IsMinusculeCoweight Aᵀ ϖ
def IsWeylOrbitTranslate (μ μ' : ι → ℤ) : Prop := ∃ m, Orb Aᵀ μ m ∧ μ' = μ - A *ᵥ m
def Two (ϖ μ : ι → ℤ) : Prop := ∀ m m', Orb A ϖ m → Orb A ϖ m' → (m - m') ⬝ᵥ μ ≤ 1
structure IsCartanMatrix : Prop where
  two : ∀ i, A i i = 2
  neg : ∀ i j, i ≠ j → A i j ≤ 0
  pos : ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ (A * diagonal d).PosDef
  con : ∀ S : Set ι, S.Nonempty → (∀ i ∈ S, ∀ j, A i j ≠ 0 → j ∈ S) → S = Set.univ
def IsReindexOf {r : ℕ} (B : Matrix (Fin r) (Fin r) ℤ) : Prop := ∃ e : ι ≃ Fin r, reindex e e A = B
def IsAbelianType (𝓜 : Set (ι → ℤ)) : Prop := ∃ ϖ, IsMinusculeWeight A ϖ ∧ ∀ μ ∈ 𝓜, Two A ϖ μ
end
open CartanMatrix in
def DynkinClassification : Prop := ∀ r (M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ), IsCartanMatrix M → IsReindexOf M (A (r + 1)) ∨ IsReindexOf M (B (r + 1)) ∨ IsReindexOf M (C (r + 1)) ∨
  (3 ≤ r ∧ IsReindexOf M (D (r + 1))) ∨ IsReindexOf M E₆ ∨ IsReindexOf M E₇ ∨ IsReindexOf M E₈ ∨ IsReindexOf M F₄ ∨ IsReindexOf M G₂
open CartanMatrix in
def MinusculeCoweightTable : Prop := ∀ r (M : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (Fin r → ℤ)), IsCartanMatrix M → (∀ μ ∈ 𝓜, IsMinusculeCoweight M μ) → (∃ μ ∈ 𝓜, μ ≠ 0) →
  IsAbelianType M 𝓜 ∨ IsReindexOf M E₆ ∨ IsReindexOf M E₇ ∨ (4 ≤ r ∧ IsReindexOf M (D r))

def IsGaloisComplexMultiplicationField (E : IntermediateField ℚ ℂ) : Prop := FiniteDimensional ℚ E ∧ (∃ a ∈ E, a.im ≠ 0) ∧
  ∀ σ : ℂ ≃+* ℂ, ∀ a ∈ E, σ a ∈ E ∧ σ (star a) = star (σ a)
structure Pin (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (U : Submodule ℚ (Fin n → ℚ)) where
  e : Fin r → Fin n → ℂ
  f : Fin r → Fin n → ℂ
  c : Fin r → ℂ
  μ : (ℂ ≃+* ℂ) → Fin r → ℤ
  car : IsCartanMatrix A ∧ 0 < r
  mem : ∀ i, e i ≠ 0 ∧ (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ star (e i) = c i • f i
  rel : ∀ i j, br L ℂ (br L ℂ (e j) (f j)) (e i) = A i j • e i ∧ (i ≠ j → br L ℂ (e i) (f j) = 0)
  hdg : ∀ (σ : ℂ ≃+* ℂ) i, br L ℂ (cc J) (σ ∘ e i) = (I * μ σ i) • σ ∘ e i
  tor : ∀ (σ : ℂ ≃+* ℂ) i j, br L ℂ (σ ∘ br L ℂ (e i) (f i)) (br L ℂ (e j) (f j)) = 0
  gen : IsLeast {W : Submodule ℂ (Fin n → ℂ) | Sub L W ∧ ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ e i ∈ W}
    (Submodule.span ℂ ((fun (x : Fin n → ℚ) k => (x k : ℂ)) '' U))
  idealCondition : ∀ W : Submodule ℂ (Fin n → ℂ), Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → ∀ (σ : ℂ ≃+* ℂ) i j,
    br L ℂ (σ ∘ e i) (e j) ∈ W
variable {L}
def Pin.Full {J E r U} {A : Matrix (Fin r) (Fin r) ℤ} (P : Pin L J E A U) : Prop := ∀ σ : ℂ ≃+* ℂ,
  (∀ a ∈ E, star a = a → σ a = a) ∨ ∀ i j, br L ℂ (σ ∘ P.e i) (P.e j) = 0 ∧ br L ℂ (σ ∘ P.e i) (P.f j) = 0
variable (L)
def Simple : Prop := 0 < n ∧ ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, br L ℚ x y ∈ U) → U = ⊥ ∨ U = ⊤
def Emb {m : ℕ} (L' : LieLat m) (φ : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  φ.rank = m ∧ ∀ x, φ * ad L' ℤ x = ad L ℤ (φ *ᵥ x) * φ
def intMatrixToReal₂ {a b : Type} (φ : Matrix a b ℤ) : Matrix a b ℝ := φ.map Int.cast
def PinningExists : Prop := ∀ n (L : LieLat n), ∀ J ∈ pts L, Simple L → ∃ J' ∈ dom L J, ∃ E r A, IsGaloisComplexMultiplicationField E ∧
  ∃ P : Pin L J' E (r := r) A ⊤, ∀ σ, IsMinusculeCoweight A (P.μ σ)
def CMFieldExtension : Prop := ∀ m (L' : LieLat m), ∀ J' ∈ pts L', ∀ E' r A (P' : Pin L' J' E' (r := r) A ⊤) E, IsGaloisComplexMultiplicationField E' → IsGaloisComplexMultiplicationField E → E' ≤ E →
  ∃ (n : ℕ) (L : LieLat n) (φ : Matrix (Fin n) (Fin m) ℤ), Emb L L' φ ∧ intMatrixToReal₂ φ *ᵥ J' ∈ pts L ∧
    ∃ P : Pin L (intMatrixToReal₂ φ *ᵥ J') E A ⊤, P.Full ∧ P.μ = P'.μ
def CocharacterChange : Prop := ∀ n (L : LieLat n), ∀ J ∈ pts L, ∀ E r A (P : Pin L J E (r := r) A ⊤), IsGaloisComplexMultiplicationField E → P.Full →
  ∀ μ : (ℂ ≃+* ℂ) → Fin r → ℤ, (∀ σ, IsWeylOrbitTranslate A (P.μ σ) (μ σ)) → (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) →
    ∃ J' ∈ dom L J, ∃ P' : Pin L J' E A ⊤, P'.Full ∧ P'.μ = μ
def AbelianTypeIffSiegelCover : Prop := ∀ n (L : LieLat n), ∀ J ∈ pts L, ∀ E r A (P : Pin L J E (r := r) A ⊤), IsGaloisComplexMultiplicationField E →
  ((J = 0 ∨ IsAbelianType A (Set.range P.μ)) ↔ ∃ g m, Nonempty (IsobaricSumTheory.Cover L J g m))
structure Leaf (J : Fin n → ℝ) (E : IntermediateField ℚ ℂ) (U : Submodule ℚ (Fin n → ℚ)) : Prop where
  pin : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : Pin L J E A U), 3 ≤ r ∧ P.Full ∧ IsAbelianType A (Set.range P.μ) ∧
    ∃ σ v w, Root A v ∧ Root A w ∧ v ⬝ᵥ P.μ σ = 1 ∧ w ⬝ᵥ P.μ σ = 1 ∧ v ≠ w ∧ ¬ Root A (v - w)
  inv : ∃ t : Matrix (Fin n) (Fin n) ℚ, Aut L t ∧ t * t = 1 ∧ (∀ x ∈ U, t *ᵥ x = x) ∧ ∀ x ∈ dom L J,
    t.map (Rat.cast : ℚ → ℝ) *ᵥ x = x ↔ x - J ∈ Submodule.span ℝ ((fun (y : Fin n → ℚ) k => (y k : ℝ)) '' U)
def NonAbelianTypeLeaf : Prop := ∀ n (L : LieLat n), ∀ J ∈ pts L, ∀ E r A (P : Pin L J E (r := r) A ⊤), IsGaloisComplexMultiplicationField E → P.Full → J ≠ 0 →
  ¬ IsAbelianType A (Set.range P.μ) → ∃ J' ∈ dom L J, ∃ U₁ U₂, Leaf L J' E U₁ ∧ Leaf L J' E U₂ ∧ ∃ y, br L ℝ y J' = 0 ∧
    let S := fun U : Submodule ℚ (Fin n → ℚ) => Submodule.span ℝ ((fun (x : Fin n → ℚ) k => (x k : ℝ)) '' U)
    pp L J' ≤ S U₁ ⊔ (S U₂).map (mulVecLin (NormedSpace.exp (ad L ℝ y)))
def PinnedSubalgebraDatum : Prop := ∀ n (L : LieLat n), ∀ J ∈ pts L, ∀ E r A U (P : Pin L J E (r := r) A U), IsGaloisComplexMultiplicationField E →
  ∃ (m : ℕ) (L' : LieLat m) (φ : Matrix (Fin n) (Fin m) ℤ), ∃ J' ∈ pts L', Emb L L' φ ∧ ad L ℝ (J - intMatrixToReal₂ φ *ᵥ J') * intMatrixToReal₂ φ = 0 ∧
    (∀ x, cz x ∈ U ↔ ∃ y, x = φ *ᵥ y) ∧ (fun y => J + intMatrixToReal₂ φ *ᵥ (y - J')) '' dom L' J' = {x ∈ dom L J | x - J ∈ rs U} ∧
    (∃ q : ℚ, 0 < q ∧ (intMatrixToReal₂ φ)ᵀ * killingFormMatrix L ℝ * intMatrixToReal₂ φ = q • killingFormMatrix L' ℝ) ∧ ∃ P' : Pin L' J' E A ⊤, P'.μ = P.μ ∧ (P.Full → P'.Full)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H)
def fix (x : 𝔤) : Submodule ℂ 𝔤 := ⨆ k : ℤ, Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) k
def nodes (𝔥 : LieSubalgebra ℂ 𝔤) : Set (Fin r → ℤ) := {μ | IsMinusculeCoweight b.A μ ∧ ∃ x ∈ 𝔥 ⊓ H, ∀ i, ⁅x, b.e i⁆ = μ i • b.e i}
def Red (H 𝔥 : LieSubalgebra ℂ 𝔤) : Prop := (∀ x ∈ 𝔥, (∀ y ∈ 𝔥, killingForm ℂ 𝔤 x y = 0) → x = 0) ∧
  (∀ x ∈ 𝔥, (∀ y ∈ 𝔥 ⊓ H, ⁅x, y⁆ = 0) → x ∈ H) ∧ (𝔥 ⊓ H).toSubmodule ≤ Submodule.span ℂ {x ∈ 𝔥 ⊓ H | fix x = ⊤}
end
def ForAllComplexLieAlgebraBases (P : ∀ {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {r : ℕ}, LieAlgebra.Basis (Fin r) H → Prop) :
    Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [LieAlgebra.IsSimple ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) r
  (b : LieAlgebra.Basis (Fin r) H), P b
def LR : Prop := ForAllComplexLieAlgebraBases fun {𝔤 _ _ H _} b => ∀ 𝔥, Red H 𝔥 → 𝔥 ≠ ⊤ → (∃ μ ∈ nodes b 𝔥, μ ≠ 0) → ¬ IsAbelianType b.A (nodes b 𝔥) →
  ∃ x ∈ 𝔥 ⊓ H, fix x ≠ ⊤ ∧ ∃ 𝔰 : LieSubalgebra ℂ 𝔤, 𝔰 ≠ ⊥ ∧ LieAlgebra.IsKilling ℂ 𝔰 ∧ 𝔥 ≤ 𝔰.normalizer ∧ 𝔰.toSubmodule ≤ fix x
def MinusculeModuleExists : Prop := ForAllComplexLieAlgebraBases fun {𝔤 _ _ _ r} b => ∀ ϖ, IsMinusculeWeight b.A ϖ → ∃ (s : Finset (Fin r → ℤ)) (ρ : 𝔤 →ₗ[ℂ] Matrix s s ℂ),
  (∀ m, m ∈ s ↔ Orb b.A ϖ m) ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ i,
    ρ (b.e i) = (of fun m m' : s => if m'.1 = m.1 + Pi.single i 1 then 1 else 0) ∧ ρ (b.f i) = (ρ (b.e i))ᵀ

def Split : Prop := ∃ S : Set (Fin n), (∀ i ∈ S, (L.c i).IsDiag) ∧ ∀ j, j ∈ S ↔ ∀ i ∈ S, L.c i j j = 0
def FiniteSplitLieLatticeClassification : Prop := ∀ n, ∃ (c : ℕ) (𝒮 : Set (LieLat n)), 𝒮.Finite ∧ (∀ L₀ ∈ 𝒮, Split L₀) ∧
  ∀ (R : Type) [CommRing R] [IsDomain R] [HenselianLocalRing R] [IsAlgClosed (IsLocalRing.ResidueField R)],
    IsUnit (c.factorial : R) → ∀ C : Fin n → Matrix (Fin n) (Fin n) R, (∀ i j k, C i k j = -C j k i) →
      (∀ i j, C i * C j - C j * C i = ∑ k, C i k j • C k) → IsUnit (of fun i j => (C i * C j).trace).det →
        ∃ L₀ ∈ 𝒮, ∃ P : Matrix (Fin n) (Fin n) R, IsUnit P ∧ ∀ x, P * ad L₀ R x = (∑ k, (P *ᵥ x) k • C k) * P

end ShimuraZilberPink.Lie
