module
public import AbcConjecture.NumberFields.Vojta.SharpDiscriminant.Defs
public import AbcConjecture.NumberFields.Vojta.Bertini.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Sharp.Limit
open NumberField Module AbcVojtaHyperbolicity Filter MvPolynomial

def HeightLaws : Prop := (∀ (F : Type) [Field F] [NumberField F], ht (0 : F) = 0 ∧ ht (1 : F) = 0 ∧ ∀ x y : F,
    0 ≤ ht x ∧ ht (x + y) ≤ ht x + ht y + 1 ∧ ht (x * y) ≤ ht x + ht y ∧ ht (-x) = ht x ∧ ht x⁻¹ = ht x) ∧
  ∀ q : ℚ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], ht (q : F) ≤ C

def ValueLaws : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : Ambient U J F), (∀ q : ℚ, ∀ᶠ i in U, 𝔸.val i q = q) ∧ (∀ x, ∀ᶠ i in U, 𝔸.val i (-x) = -𝔸.val i x) ∧
    (∀ x, ∀ᶠ i in U, 𝔸.val i x⁻¹ = (𝔸.val i x)⁻¹) ∧ (∀ x, x ≠ 0 → ∀ᶠ i in U, 𝔸.val i x ≠ 0) ∧
    (∀ x y, (∀ᶠ i in U, 𝔸.val i x = 𝔸.val i y) → x = y) ∧
    (∀ (τ : Type) (t : Finset τ) (v : τ → 𝔸.L), ∀ᶠ i in U,
      𝔸.val i (∑ k ∈ t, v k) = ∑ k ∈ t, 𝔸.val i (v k) ∧ 𝔸.val i (∏ k ∈ t, v k) = ∏ k ∈ t, 𝔸.val i (v k)) ∧
    (∀ (τ : Type) (v : τ → 𝔸.L) (f : MvPolynomial τ ℤ), ∀ᶠ i in U,
      𝔸.val i (aeval v f) = aeval (fun k => 𝔸.val i (v k)) f) ∧
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (M : Matrix τ τ 𝔸.L), ∀ᶠ i in U,
      𝔸.val i M.det = (M.map (𝔸.val i)).det

def SlowField : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : Ambient U J F), Tendsto J U atTop → ∃ κ : IntermediateField ℚ 𝔸.L, ∀ x, x ∈ κ ↔ 𝔸.Slow x

def PointsAlong : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : Ambient U J F) (K : Type) [Field K] (ι : K →+* 𝔸.L) (G : Finset K),
    ∀ᶠ i in U, ∃ z : Point K (F i), ∀ g ∈ G, g ∈ z.A ∧ z.val g = 𝔸.val i (ι g)

def NoSmallRelation : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] (𝔸 : Ambient U J F) (K : Type) [Field K] [CharZero K] (ι : K →+* 𝔸.L)
  (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K), Tendsto J U atTop → (∀ y, 𝔸.Slow y → ∃ x ∈ κ, ι x = y) →
    AlgebraicIndependent κ T → ∀ e : ℕ, ∃ c > (0 : ℝ), ∀ᶠ i in U, ∀ H : MvPolynomial (Fin s) (F i),
      H.totalDegree ≤ e → (∀ α, ht (H.coeff α) ≤ c * J i) → eval (fun k => 𝔸.val i (ι (T k))) H = 0 → H = 0

def GeneratedField : Prop := ∀ (L : Type) [Field L] [CharZero L] (κ : IntermediateField ℚ L) (y : Finset L),
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ι : K →+* L) (κ' : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
    (∀ x, x ∈ κ' ↔ ι x ∈ κ) ∧ (⊤ : IntermediateField κ' K).FG ∧ IsTranscendenceBasis κ' T ∧
      ι.fieldRange = Subfield.closure ((κ : Set L) ∪ y)

def VerticalExpansion : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → Bertini.IsDual κ D T →
    ∀ E : Derivation ℚ K K, (∀ x ∈ κ, E x = 0) → E = ∑ j, E (T j) • D j

def FiniteConstants : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (τ : Type) [Finite τ] (y : τ → K), IsTranscendenceBasis κ T →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (j : K₀ →+* K) (κ₀ : IntermediateField ℚ K₀) (T₀ : Fin s → K₀)
      (y₀ : τ → K₀), κ₀.FG ∧ (⊤ : IntermediateField κ₀ K₀).FG ∧ IsTranscendenceBasis κ₀ T₀ ∧ j ∘ T₀ = T ∧ j ∘ y₀ = y ∧
        ∀ x ∈ κ₀, j x ∈ κ

def DualRestricts : Prop := ∀ (K₀ K : Type) [Field K₀] [CharZero K₀] [Field K] [CharZero K] (j : K₀ →+* K)
  (κ₀ : IntermediateField ℚ K₀) (κ : IntermediateField ℚ K) (s : ℕ) (T₀ : Fin s → K₀) (D₀ : Fin s → Derivation ℚ K₀ K₀)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ₀ T₀ → (∀ x ∈ κ₀, j x ∈ κ) → Bertini.IsDual κ₀ D₀ T₀ →
    Bertini.IsDual κ D (j ∘ T₀) → ∀ a x, j (D₀ a x) = D a (j x)

def PrimePlaces : Prop := ∃ e : FinitePlace ℚ ≃ Nat.Primes, ∀ w : FinitePlace ℚ,
  Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ, w x = absAt (some (e w)) x

open Classical in
def RationalFrameSum : Prop := ∀ (B τ : Type) [Finite B] [Finite τ] (j : B → ℚ) (u : B → τ → ℚ), (∀ β k, u β k ≠ 0) →
  ∀ b : Option Nat.Primes → B, ∃ a b', frameSum j u a b' = ∑ᶠ w, (Real.log (absAt w (j (b w))) -
    w.elim 0 fun q => if ∃ k, absAt w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0)

def AmbientExistsOf : Prop := HeightLaws → AmbientExists
def SlowFieldOf : Prop := HeightLaws → ValueLaws → SlowField
def PointsAlongOf : Prop := ValueLaws → PointsAlong
def NoSmallRelationOf : Prop := ValueLaws → NoSmallRelation
def DerivationsOf : Prop := Bertini.DerivationExt → VerticalExpansion ∧ DualRestricts
def SheetExistsOf : Prop := DualExists → SlowField → GeneratedField → VerticalExpansion → SheetExists
def RationalFrameSumOf : Prop := PrimePlaces → RationalFrameSum
def FrameBoundAlongSequenceOfParts : Prop :=
  ValueLaws → PointsAlong → NoSmallRelation → FiniteConstants → DualRestricts → RationalFrameSum → FrameBoundAlongSequenceOf

theorem limit_of (dual : DualExists) (ext : Bertini.DerivationExt) (height : HeightLaws) (value : ValueLaws)
    (generated : GeneratedField) (constants : FiniteConstants) (primes : PrimePlaces) (ambient : AmbientExistsOf)
    (slow : SlowFieldOf) (points : PointsAlongOf) (relation : NoSmallRelationOf) (derivations : DerivationsOf)
    (sheet : SheetExistsOf) (sum : RationalFrameSumOf) (gate : FrameBoundAlongSequenceOfParts) :
    AmbientExists ∧ SheetExists ∧ FrameBoundAlongSequenceOf :=
  ⟨ambient height, sheet dual (slow height value) generated (derivations ext).1,
    gate value (points value) (relation value) constants (derivations ext).2 (sum primes)⟩

end AbcNumberFields.V.Sharp.Limit
