module
public import AbcConjecture.NumberFields.Vojta.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.UniformBound

open NumberField Height IsDedekindDomain Real Module MvPolynomial

variable {F : Type} [Field F]

def bracket (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0

def crossRatio (a b c u : Fin 2 → F) : F := bracket a u * bracket b c / (bracket a b * bracket u c)

def Distinct {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → bracket (x i) (x j) ≠ 0

def crossRatioAt {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F :=
  crossRatio (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))

def cyclicForm {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, bracket (x (σ i)) (x (σ (finRotate k i))))⁻¹

structure RatMap (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0

namespace RatMap

variable {δ : ℕ} (f : RatMap F δ)

def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)

def IsPreperiodic (x : Fin 2 → F) : Prop :=
  x ≠ 0 ∧ ∃ i j, i < j ∧ bracket (f.lift^[i] x) (f.lift^[j] x) = 0

def CountLe (B : ℕ) : Prop :=
  {P : Projectivization F (Fin 2 → F) | f.IsPreperiodic P.rep}.encard ≤ B

def Conj (g : RatMap F δ) (M : GL (Fin 2) F) : Prop :=
  ∀ x, g.lift ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) = (M : Matrix (Fin 2) (Fin 2) F).mulVec (f.lift x)

def Framed : Prop := f.IsPreperiodic ![0, 1] ∧ f.IsPreperiodic ![1, 1] ∧ f.IsPreperiodic ![1, 0]

variable [NumberField F]

def size : ℝ :=
  logHeight (fun p : Fin 2 × Fin (δ + 1) =>
    (f.form p.1).coeff (Finsupp.single 0 (p.2 : ℕ) + Finsupp.single 1 (δ - p.2))) + finrank ℚ F

def Normal : Prop :=
  f.Framed ∧ (∀ g M, f.Conj g M → g.Framed → f.size ≤ g.size) ∧
    IntermediateField.adjoin ℚ {t : F | f.IsPreperiodic ![t, 1]} = ⊤

end RatMap

def choice {δ k : ℕ} (f : RatMap F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i

def MultiForm {k : ℕ} (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e

variable [NumberField F] {k : ℕ}

def collisions (x : Fin k → Fin 2 → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ q, v.valuation F (crossRatioAt x q) ≠ 1),
    log (Ideal.absNorm v.asIdeal)

def crossRatioSum (x : Fin k → Fin 2 → F) : ℝ := ∑ q : Fin 4 ↪ Fin k, logHeight₁ (crossRatioAt x q)

def PreperiodicBound : Prop :=
  ∀ δ, 2 ≤ δ → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : RatMap F δ, f.CountLe B

end AbcNumberFields.UniformBound
