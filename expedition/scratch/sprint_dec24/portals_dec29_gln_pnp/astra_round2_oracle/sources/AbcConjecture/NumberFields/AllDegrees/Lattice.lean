import AbcConjecture.NumberFields.AllDegrees.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module
open scoped nonZeroDivisors InnerProductSpace

def IsDualVector {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E) (y : E) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ⟪y, x⟫_ℝ = m

def ShortVector : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), 0 < d → LinearIndependent ℝ b →
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ^ d ≤ √d ^ d * ∏ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖

def IsKorkineZolotarev {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} (b : Fin d → E) : Prop :=
  ∀ i, ∀ x ∈ Submodule.span ℤ (Set.range b), x ∉ Submodule.span ℝ (b '' Set.Iio i) →
    ∀ y ∈ Submodule.span ℝ (b '' Set.Iio i), ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ ‖x - y‖

def ExistsKorkineZolotarev : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    ∃ b' : Fin d → E, LinearIndependent ℝ b' ∧ Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      IsKorkineZolotarev b'

def GramSchmidtUpper : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E) (ρ : ℝ), LinearIndependent ℝ b →
    IsKorkineZolotarev b → (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 →
      IsDualVector (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) →
    ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ d * ρ

def GramSchmidtLower : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    IsKorkineZolotarev b → ∀ i j, i ≤ j → ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤
      Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖InnerProductSpace.gramSchmidt ℝ b j‖

def NearestPlane : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    ∀ y ∈ Submodule.span ℝ (Set.range b), ∃ x ∈ Submodule.span ℤ (Set.range b),
      ‖y - x‖ ^ 2 ≤ (∑ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2) / 4

def IsUnitriangular {R : Type} [Zero R] [One R] {d : ℕ} (N : Matrix (Fin d) (Fin d) R) : Prop :=
  (∀ i, N i i = 1) ∧ ∀ i j, i < j → N i j = 0

def UnipotentReduction : Prop :=
  ∀ (d : ℕ) (N : Matrix (Fin d) (Fin d) ℝ), IsUnitriangular N → ∃ U : Matrix (Fin d) (Fin d) ℤ, IsUnitriangular U ∧
    ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ Nat.clog 2 d ∧
      |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ Nat.clog 2 d

section Field
variable (F : Type) [Field F] [NumberField F]

def coverRadius : ℝ := 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDisc F)

def basisLoss : ℝ := Real.exp (4 * (1 + Real.log (finrank ℚ F)) ^ 2)

structure IsGoodBasis (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) : Prop where
  house_le : ∀ j, house ((ω j : 𝓞 F) : F) ≤ basisLoss F * Real.exp (logRootDisc F)
  repr_le : ∀ (a : 𝓞 F) i, |(ω.repr a i : ℝ)| ≤ basisLoss F * house (a : F)
end Field

def IdealCovering : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult → ∀ x : mixedEmbedding.mixedSpace F, ∃ u ∈ I,
      ∀ w, mixedEmbedding.normAtPlace w (x - mixedEmbedding F u) ≤ coverRadius F * N w

def BalancedElement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, coverRadius F * N w ≤ w u ∧ w u ≤ 3 * coverRadius F * N w

def SmallRemainder : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ coverRadius F * w (u : F)

def ExistsGoodBasis : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ ω, IsGoodBasis F ω

def jetRow {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (I J : Finset (Fin r)) : R :=
  if I ⊆ J then ∏ i ∈ J \ I, s i else 0

abbrev JetIndex (n r : ℕ) : Type := {I : Finset (Fin r) // 1 ≤ I.card ∧ I.card < n}

structure Generators (F : Type) [Field F] [NumberField F] (n K : ℕ) (H : ℝ) where
  r : ℕ
  r_le : (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (finrank ℚ F))
  s : Fin r → 𝓞 F
  house_le : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp H
  off : ∀ i (w : InfinitePlace F), 2 * (K : ℝ) + 4 ≤ w (s i)
  rel : JetIndex n r → Finset (Fin r) → ℤ
  rel_le : ∀ A J, |(rel A J : ℝ)| ≤ Real.exp H
  rel_zero : ∀ A, ∑ J, (rel A J : 𝓞 F) * jetRow s ∅ J = 0
  jac_ne : (Matrix.of fun I A : JetIndex n r => ∑ J, (rel A J : 𝓞 F) * jetRow s I.1 J).det ≠ 0
  express : ∀ (Λ : Type) [Fintype Λ] (z : Λ → 𝓞 F), ∃ (m : 𝓞 F) (c : Λ → Finset (Fin r) → ℤ), m ≠ 0 ∧
    house (m : F) ≤ Real.exp ((Fintype.card Λ + 1) * H) ∧
    ∀ l, m * z l = ∑ J, (c l J : 𝓞 F) * jetRow s ∅ J ∧ (z l = 0 → c l = 0) ∧
      ∀ J, |(c l J : ℝ)| ≤ Real.exp ((Fintype.card Λ + 1) * H) * max 1 (house ((z l : 𝓞 F) : F))

def generatorSize (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  400 * n ^ 4 * (1 + Real.log (finrank ℚ F)) ^ 3 * (1 + logRootDisc F + Real.log (K + 1))

def CubeCode : Prop := ∀ n r d : ℕ, d * (r + 1) ^ (2 * n - 2) ≤ 2 ^ r →
  ∃ v : Fin d → Finset (Fin r), Pairwise fun a b => 2 * n - 1 ≤ (symmDiff (v a) (v b)).card

def CubeJets : Prop := ∀ (n r d : ℕ) (v : Fin d → Finset (Fin r)),
  (Pairwise fun a b => 2 * n - 1 ≤ (symmDiff (v a) (v b)).card) →
  LinearIndependent ℂ fun (x : Fin d × {I : Finset (Fin r) // I.card < n}) (J : Finset (Fin r)) =>
    jetRow (fun i => if i ∈ v x.1 then (1 : ℂ) else 0) x.2.1 J

def JetsOnto {F : Type} [Field F] [NumberField F] (n : ℕ) {r : ℕ} (s : Fin r → 𝓞 F) : Prop :=
  ∀ y : {I : Finset (Fin r) // I.card < n} → F, ∃ c : Finset (Fin r) → ℚ,
    ∀ I, ∑ J, (c J : F) * ((jetRow s I.1 J : 𝓞 F) : F) = y I

def SmallJetPoint : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)),
    finrank ℚ F * (r + 1) ^ (2 * n - 2) ≤ 2 ^ r → ∃ s : Fin r → 𝓞 F, JetsOnto n s ∧
      ∀ i j, |ω.repr (s i) j| ≤ (finrank ℚ F * (r + 1) ^ n : ℕ)

def JetsOntoShift : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) (s : Fin r → 𝓞 F) (c : ℤ), JetsOnto n s → JetsOnto n fun i => s i + (c : 𝓞 F)

def ExistsGenerators : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n → Nonempty (Generators F n K (generatorSize F n K))

end AbcNumberFields.DegreeFree
