module
public import AbcConjecture.NumberFields.Vojta.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Preperiodic
open NumberField Height IsDedekindDomain Real Module MvPolynomial
variable {F : Type} [Field F]

def bracket (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0
def crossRatio (a b c u : Fin 2 → F) : F := bracket a u * bracket b c / (bracket a b * bracket u c)
def Distinct {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → bracket (x i) (x j) ≠ 0
def crossRatioAt {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F := crossRatio (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))
def cyclicForm {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, bracket (x (σ i)) (x (σ (finRotate k i))))⁻¹

structure RatMap (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0
namespace RatMap
variable {δ : ℕ} (f : RatMap F δ)
def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)
def IsPreperiodic (x : Fin 2 → F) : Prop := x ≠ 0 ∧ ∃ i j : ℕ, i < j ∧ bracket (f.lift^[i] x) (f.lift^[j] x) = 0
def CountLe (B : ℕ) : Prop := {P : Projectivization F (Fin 2 → F) | f.IsPreperiodic P.rep}.encard ≤ B
variable [NumberField F]
def size : ℝ := logHeight (fun p : Fin 2 × Fin (δ + 1) =>
  (f.form p.1).coeff (Finsupp.single (0 : Fin 2) (p.2 : ℕ) + Finsupp.single (1 : Fin 2) (δ - (p.2 : ℕ)))) + finrank ℚ F
def Conj (g : RatMap F δ) (M : GL (Fin 2) F) : Prop := ∀ x, g.lift (M.val.mulVec x) = M.val.mulVec (f.lift x)
def Framed : Prop := f.IsPreperiodic ![0, 1] ∧ f.IsPreperiodic ![1, 1] ∧ f.IsPreperiodic ![1, 0]
def Minimal : Prop := f.Framed ∧ ∀ g M, f.Conj g M → g.Framed → f.size ≤ g.size
def Normal : Prop := f.Minimal ∧ IntermediateField.adjoin ℚ {t : F | f.IsPreperiodic ![t, 1]} = ⊤
end RatMap

def UniformBound : Prop := ∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : RatMap F δ, f.CountLe B
def FieldBound : Prop := ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F], ∃ B, ∀ f : RatMap F δ, f.CountLe B
def FieldTorsionBound : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], ∃ B : ℕ,
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B
def TorsionBound : Prop := ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], finrank ℚ F = d →
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B

variable [NumberField F] {k : ℕ}
def collisions (x : Fin k → Fin 2 → F) : ℝ := ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
  (_ : ∃ q, v.valuation F (crossRatioAt x q) ≠ 1), log (Ideal.absNorm v.asIdeal)
def crossRatioSum (x : Fin k → Fin 2 → F) : ℝ := ∑ q, logHeight₁ (crossRatioAt x q)
def MultiForm (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e

def Braid : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), MultiForm G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, Distinct x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (cyclicForm x) ≤ collisions x + ε * crossRatioSum x + log |(discr F : ℝ)| + C
def BraidWeak : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), MultiForm G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, Distinct x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (cyclicForm x) ≤ collisions x + ε * crossRatioSum x + C * (1 + log |(discr F : ℝ)|)
def Configuration : Prop := ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F),
  Distinct x → crossRatioSum x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (cyclicForm x) - collisions x) +
    10 * k ^ 2 * collisions x + C * finrank ℚ F
def Reduction : Prop := (∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : RatMap F δ, f.Normal → f.CountLe B) → UniformBound
def ReductionField : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ B : ℕ), 2 ≤ B →
  (∀ f : RatMap F δ, f.Minimal → f.CountLe B) → ∀ f : RatMap F δ, f.CountLe B
def OrbitHeight : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : RatMap F δ) x,
  f.IsPreperiodic x → logHeight x ≤ C * f.size
def Discriminant : Prop := ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ → log |(discr F : ℝ)| ≤ C * J
def Fekete : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : RatMap F δ)
  (x : Fin (δ ^ j) → Fin 2 → F), Distinct x → (∀ i, f.IsPreperiodic (x i)) → collisions x ≤ C * δ ^ j * j * f.size
def choice {δ : ℕ} (f : RatMap F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i
def Spread : Prop := ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : RatMap F δ),
  f.Minimal → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.IsPreperiodic (u i)) →
    (∀ s, Distinct (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ crossRatioSum (choice f u s)
def Generic : Prop := ∀ δ, 1 ≤ δ → ∀ k e, ∃ B, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, MultiForm G e →
  ∀ (F : Type) [Field F] [NumberField F] (f : RatMap F δ), ¬ f.CountLe B → ∃ u : Fin k → Fin 2 → F,
    (∀ i, f.IsPreperiodic (u i)) ∧ ∀ s, Distinct (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0
def Northcott : Prop := ∀ (d : ℕ) (J : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  {t : F | logHeight₁ t ≤ J}.encard ≤ B
def Glue : Prop := Braid → Configuration → Reduction → OrbitHeight → Discriminant → Fekete → Spread → Generic →
  Northcott → UniformBound
def GlueField : Prop := BraidWeak → Configuration → ReductionField → OrbitHeight → Fekete → Spread → Generic →
  Northcott → FieldBound
def BraidOfVojta : Prop := (AbcVojtaHyperbolicity.VojtaSharp → Braid) ∧ (AbcVojtaHyperbolicity.VojtaWeak → BraidWeak)
def TorsionOfCount : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (B : ℕ),
  (∀ f : RatMap F 4, f.CountLe B) → ∀ (E : WeierstrassCurve F) [E.IsElliptic],
    {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ (2 * B : ℕ)
end AbcNumberFields.Preperiodic
