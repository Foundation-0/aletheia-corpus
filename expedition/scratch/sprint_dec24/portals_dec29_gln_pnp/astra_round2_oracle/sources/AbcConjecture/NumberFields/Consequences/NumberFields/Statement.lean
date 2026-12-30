module
public import AbcConjecture.NumberFields.Foundations.Statement

@[expose] public section

namespace AbcCons

open NumberField IsDedekindDomain Module Polynomial AbcVojtaHyperbolicity

def formEval {R : Type} [CommRing R] (n : ℕ) (f : R[X]) (x z : R) : R :=
  ∑ i ∈ Finset.range (n + 1), f.coeff i * x ^ i * z ^ (n - i)

noncomputable def projRootCount {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]
    (n : ℕ) (f : R[X]) : ℕ :=
  (f.rootSet K).ncard + if f.natDegree < n then 1 else 0

def HallLang : Prop :=
  ∃ c : ℝ, ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def Thue : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ projRootCount ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → formEval n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)

def ThueMahler : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ projRootCount ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      formEval n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)

def SchinzelTijdeman : Prop :=
  ∀ f : ℤ[X], 2 ≤ (f.rootSet ℂ).ncard →
    ∃ c : ℕ, ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c

def HallLangOf : Prop := Uniform → HallLang

def ThueOf : Prop := Uniform → Thue

def ThueMahlerOf : Prop := Uniform → ThueMahler

def SchinzelTijdemanOfUniform : Prop := Uniform → SchinzelTijdeman

section Field

variable {F : Type} [Field F] [NumberField F]

noncomputable def logNormSum (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F

def IsSIntegral (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v ∉ S, v.valuation F x ≤ 1

def IsSUnit (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  x ≠ 0 ∧ ∀ v ∉ S, v.valuation F x = 1

def IsPowerOutside (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F) : Prop :=
  ∀ v ∉ S, ∃ w : F, w ≠ 0 ∧ v.valuation F (z / w ^ r) = 1

def NoCommonPrimeOutside (S : Finset (HeightOneSpectrum (𝓞 F))) (x y z : F) : Prop :=
  ∀ v ∉ S, v.valuation F x = 1 ∨ v.valuation F y = 1 ∨ v.valuation F z = 1

noncomputable def coeffHeightSum (f : F[X]) : ℝ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), ht (f.coeff i)

end Field

def SUnitAt (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b u v : F), a ≠ 0 → b ≠ 0 →
      IsSUnit S u → IsSUnit S v → a * u + b * v = 1 →
      ht u ≤ c * (1 + ht a + ht b + Real.log |(discr F : ℝ)| + logNormSum S)

def SUnitLinear : Prop := ∀ d, ∃ c, SUnitAt d c

def SUnitLinearOf : Prop := UniformAt 1 → SUnitLinear

def SuperellipticWith (d k : ℕ) (M : Set ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.Monic → f.natDegree = k → Squarefree f → (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (x y : F), m ∈ M →
      IsSIntegral S x → IsSIntegral S y → y ^ m = f.eval x →
      ht x ≤ c * (1 + coeffHeightSum f + Real.log |(discr F : ℝ)| + logNormSum S)

def Superelliptic : Prop :=
  (∀ d k, 2 ≤ k → ∃ c, SuperellipticWith d k {m | 3 ≤ m} c) ∧
    (∀ d k, 3 ≤ k → ∃ c, SuperellipticWith d k {2} c)

def SuperellipticOf : Prop := Uniform → Superelliptic

def ThueMahlerAt (d n : ℕ) (ε c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ projRootCount (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (μ w x z : F), μ ≠ 0 → IsSUnit S w → z ≠ 0 →
      IsSIntegral S x → IsSIntegral S z → formEval n f x z = μ * w →
      ht (x / z) ≤ (1 + ε) * (logNormSum S + ht μ) +
        c * (1 + coeffHeightSum f + Real.log |(discr F : ℝ)|)

def ThueMahlerField : Prop := ∀ d n : ℕ, ∀ ε : ℝ, 3 ≤ n → 0 < ε → ∃ c, ThueMahlerAt d n ε c

def ThueMahlerFieldOf : Prop := Uniform → ThueMahlerField

def GenFermatAt (d : ℕ) (K : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b c x y z : F) (p q r : ℕ),
      a ≠ 0 → b ≠ 0 → c ≠ 0 → x ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < p → 0 < q → 0 < r →
      (1 : ℝ) / p + 1 / q + 1 / r < 1 →
      IsSIntegral S x → IsSIntegral S y → IsSIntegral S z → NoCommonPrimeOutside S x y z →
      a * x ^ p + b * y ^ q = c * z ^ r →
      ht (a * x ^ p / (c * z ^ r)) ≤
        K * (1 + ht a + ht b + ht c + Real.log |(discr F : ℝ)| + logNormSum S)

def GenFermatField : Prop := ∀ d, ∃ K, GenFermatAt d K

def GenFermatFieldOf : Prop := UniformAt (1 / 50) → GenFermatField

def RootExtraction : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F),
    1 ≤ r → z ≠ 0 → IsPowerOutside S r z →
    ∃ k e : F, e ≠ 0 ∧ z = k * e ^ r ∧ IsIntegral ℤ k ∧
      ht k ≤ ((r : ℝ) - 1) * logNormSum S + 2 * r * (1 + Real.log |(discr F : ℝ)|)

def DiscAdjoin : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (ρ : L),
    IntermediateField.adjoin F ({ρ} : Set L) = ⊤ →
    Real.log |(discr L : ℝ)| ≤ finrank F L * Real.log |(discr F : ℝ)| +
      2 * finrank ℚ F * (finrank F L : ℝ) ^ 2 * ((finrank ℚ F * finrank F L + 1) * ht ρ + 1)

def SUnitStage : Prop := ∀ (d : ℕ) (A : ℝ), HeightBoundAtDegree d 1 A → SUnitAt d (|A| + 5)

def CubicSplitAt (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a e₁ e₂ e₃ x y : F), a ≠ 0 →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      IsSIntegral S x → IsSIntegral S y → y ^ 2 = a * ((x - e₁) * (x - e₂) * (x - e₃)) →
      ht x ≤ c * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + logNormSum S)

def SiegelSquaresAt (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (e₁ e₂ e₃ x α₁ α₂ α₃ : F),
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      IsSIntegral S α₁ → IsSIntegral S α₂ → IsSIntegral S α₃ →
      α₁ ^ 2 = x - e₁ → α₂ ^ 2 = x - e₂ → α₃ ^ 2 = x - e₃ →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + logNormSum S)

def SiegelSquaresStage : Prop := SUnitLinear → ∀ d, ∃ c, SiegelSquaresAt d c

def CubicSplitStage : Prop :=
  RootExtraction → DiscAdjoin → (∀ d, ∃ c, SiegelSquaresAt d c) → ∀ d, ∃ c, CubicSplitAt d c

def HyperellipticOfCubicSplit : Prop :=
  RootExtraction → DiscAdjoin → (∀ d, ∃ c, CubicSplitAt d c) →
    ∀ d k, 3 ≤ k → ∃ c, SuperellipticWith d k {2} c

def TwoRootPowerAt (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (e₁ e₂ x : F), 3 ≤ m →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → e₁ ≠ e₂ → IsSIntegral S x → x ≠ e₁ → x ≠ e₂ →
      IsPowerOutside S m (x - e₁) → IsPowerOutside S m (x - e₂) →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + Real.log |(discr F : ℝ)| + logNormSum S)

def TwoRootPowerStage : Prop := ∀ (d : ℕ) (A : ℝ), HeightBoundAtDegree d (1 / 4) A → TwoRootPowerAt d (20 * |A| + 100)

def SuperellipticHighStage : Prop :=
  DiscAdjoin → (∀ d, ∃ c, TwoRootPowerAt d c) →
    ∀ d k, 2 ≤ k → ∃ c, SuperellipticWith d k {m | 3 ≤ m} c

def ThueMahlerFieldStage : Prop := DiscAdjoin → ThueMahlerFieldOf

def GenFermatStage : Prop := ∀ (d : ℕ) (A : ℝ), HeightBoundAtDegree d (1 / 50) A → GenFermatAt d (1000 * |A| + 5000)

def HallLangDescent : Prop := (∃ c, SuperellipticWith 1 3 {2} c) → HallLang

def ThueDescent : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, ThueMahlerAt 1 n 1 c) → Thue

def ThueMahlerDescent : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, ThueMahlerAt 1 n 1 c) → ThueMahler

def SchinzelTijdemanDescent : Prop := DiscAdjoin → (∀ d, ∃ c, TwoRootPowerAt d c) → SchinzelTijdeman

theorem sUnitLinearOf_of_stages (h : SUnitStage) : SUnitLinearOf := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

theorem superellipticOf_of_stages (h1 : RootExtraction) (h2 : DiscAdjoin) (h3 : SUnitStage)
    (h3a : SiegelSquaresStage) (h4 : CubicSplitStage) (h5 : HyperellipticOfCubicSplit)
    (h6 : TwoRootPowerStage) (h7 : SuperellipticHighStage) : SuperellipticOf := fun hU =>
  ⟨h7 h2 (fun d => by
      obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
      exact ⟨_, h6 d A hA⟩),
    h5 h1 h2 (h4 h1 h2 (h3a (sUnitLinearOf_of_stages h3 (hU 1 one_pos))))⟩

theorem hallLangOf_of_stages (h1 : RootExtraction) (h2 : DiscAdjoin) (h3 : SUnitStage)
    (h3a : SiegelSquaresStage) (h4 : CubicSplitStage) (h5 : HyperellipticOfCubicSplit)
    (h6 : TwoRootPowerStage) (h7 : SuperellipticHighStage) (h8 : HallLangDescent) :
    HallLangOf := fun hU =>
  h8 ((superellipticOf_of_stages h1 h2 h3 h3a h4 h5 h6 h7 hU).2 1 3 le_rfl)

theorem thueMahlerFieldOf_of_stages (h2 : DiscAdjoin) (h : ThueMahlerFieldStage) :
    ThueMahlerFieldOf := h h2

theorem thueOf_of_stages (h2 : DiscAdjoin) (h : ThueMahlerFieldStage) (hd : ThueDescent) :
    ThueOf := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem thueMahlerOf_of_stages (h2 : DiscAdjoin) (h : ThueMahlerFieldStage)
    (hd : ThueMahlerDescent) : ThueMahlerOf := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem schinzelTijdemanOfUniform_of_stages (h2 : DiscAdjoin) (h6 : TwoRootPowerStage)
    (hd : SchinzelTijdemanDescent) : SchinzelTijdemanOfUniform := fun hU => hd h2 (fun d => by
  obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
  exact ⟨_, h6 d A hA⟩)

theorem genFermatFieldOf_of_stages (h : GenFermatStage) : GenFermatFieldOf := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

end AbcCons
