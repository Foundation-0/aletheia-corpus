import Motives.Shtukas.AbelianVarieties.Statement.TateModule

noncomputable section
namespace ShtukaTheory.Abelian
open Matrix Polynomial Filter
open scoped BigOperators ComplexConjugate

abbrev HomologyBasisIndex (g : ℕ) := Fin g ⊕ Fin g

section
variable {ι K : Type} [Field K]

def Same (P Q : ι → K) : Prop := P ≠ 0 ∧ ∃ c : K, P = c • Q

def HaveSameReduction (v : AbsoluteValue K ℝ) (P Q : ι → K) : Prop :=
  ∃ k l, ∀ i j, v (P i * Q j - P j * Q i) < v (P k) * v (Q l)

def Near (v : AbsoluteValue K ℝ) (x y : ι → K) : Prop := ∀ i, v (x i) ≤ 1 ∧ v (x i - y i) < 1

def height [CharZero K] [Fintype ι] (x : ι → K) : ℝ := 1 + ∑ i, NumberField.absLogHeight₁ (x i)

abbrev intMat (R : Type) [Ring R] {κ : Type} (f : Matrix ι κ ℤ) : Matrix ι κ R := f.map Int.cast

end

variable (ℓ : ℕ) [Fact ℓ.Prime]

structure Family (g : ℕ) where
  m : ℕ
  n : ℕ
  base : Ideal (MvPolynomial (Fin m) ℚ)
  p₀ : ℕ
  torsion (x : Fin m → Qbar) : (HomologyBasisIndex g → ℚ_[ℓ]) → Fin (n + 1) → Qbar
  gal (σ : GalQ) (x : Fin m → Qbar) : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]
  red (v : AbsoluteValue Qbar ℝ) (x y : Fin m → Qbar) : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]
  period (z : Fin m → ℂ) : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin g)
  theta (z : Fin m → ℂ) : EuclideanSpace ℂ (Fin g) → Fin (n + 1) → ℂ
  betti (x : Fin m → Qbar) (e : Qbar →+* ℂ) : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]

namespace Family
variable {ℓ} {g g' : ℕ} (X : Family ℓ g) (Y : Family ℓ g')

def IsPointOfBase {K : Type} [Field K] [CharZero K] (x : Fin X.m → K) : Prop := ∀ f ∈ X.base, MvPolynomial.aeval x f = 0

structure Basic : Prop where
  smooth : Algebra.Smooth ℚ (MvPolynomial (Fin X.m) ℚ ⧸ X.base)
  irreducible : (X.base.map (MvPolynomial.map (algebraMap ℚ Qbar))).IsPrime
  lt_p₀ : ℓ < X.p₀
  gal_torsion {x} (σ : GalQ) (a) : X.IsPointOfBase x →
    Same (σ ∘ X.torsion x a) (X.torsion (σ ∘ x) ((X.gal σ x).map (↑) *ᵥ a))
  red_torsion {p v x y} (a b) : IsPrimeOver p v → X.p₀ ≤ p → X.IsPointOfBase x → X.IsPointOfBase y → Near v x y →
    (HaveSameReduction v (X.torsion x a) (X.torsion y b) ↔ ‖(X.red v x y).map (↑) *ᵥ a - b‖ ≤ 1)
  gal_pairing {x} (σ : GalQ) : X.IsPointOfBase x →
    (X.gal σ x)ᵀ * J (Fin g) ℤ_[ℓ] * X.gal σ x = (cyclotomicCharacter Qbar ℓ σ.toRingEquiv : ℤ_[ℓ]) • J (Fin g) ℤ_[ℓ]
  red_pairing {p v x y} : IsPrimeOver p v → X.p₀ ≤ p → X.IsPointOfBase x → X.IsPointOfBase y → Near v x y →
    X.red v x y ∈ symplecticGroup (Fin g) ℤ_[ℓ]
  principal {z} : X.IsPointOfBase z → ∃ ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, ψ.det = 1 ∧
    ∀ a b, (inner ℂ (X.period z a) (X.period z b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b
  theta_same {z} (a b) : X.IsPointOfBase z →
    (Same (X.theta z (X.period z a)) (X.theta z (X.period z b)) ↔ ∀ i, ∃ k : ℤ, a i - b i = k)
  theta_conj {z} : X.IsPointOfBase z → ∃ S : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, ∀ a,
    ‖X.period (conj ∘ z) (intMat ℝ S *ᵥ a)‖ = ‖X.period z a‖ ∧
    Same (conj ∘ X.theta z (X.period z a)) (X.theta (conj ∘ z) (X.period (conj ∘ z) (intMat ℝ S *ᵥ a)))
  betti_torsion {x} (e : Qbar →+* ℂ) (a : HomologyBasisIndex g → ℤ) (j : ℕ) : X.IsPointOfBase x →
    Same (e ∘ X.torsion x ((X.betti x e).map (↑) *ᵥ fun i => a i / ℓ ^ j))
      (X.theta (e ∘ x) (X.period (e ∘ x) fun i => a i / ℓ ^ j))

def IsHomAt (x : Fin X.m → Qbar) (y : Fin Y.m → Qbar) (e : Qbar →+* ℂ) (c : ℝ) (u : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ_[ℓ]) : Prop :=
  ∃ (f : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ) (L : EuclideanSpace ℂ (Fin g) →L[ℂ] EuclideanSpace ℂ (Fin g')), ‖L‖ ≤ c ∧
    (∀ a, L (X.period (e ∘ x) a) = Y.period (e ∘ y) (intMat ℝ f *ᵥ a)) ∧ u * X.betti x e = Y.betti y e * intMat ℤ_[ℓ] f

structure Arithmetic : Prop where
  weil {p v x f σ} : IsPrimeOver p v → X.p₀ ≤ p → X.IsPointOfBase x → (∀ i, v (x i) ≤ 1) → IsFrob v (p ^ f) σ → σ ∘ x = x →
    Module.End.IsSemisimple (toLin' ((X.gal σ x).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))) ∧
    ∃ P : ℤ[X], (X.gal σ x).charpoly = P.map (Int.castRingHom _) ∧ ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = p ^ f
  masser : ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (x : Fin X.m → K) (a : (K →+* ℂ) → HomologyBasisIndex g → ℤ),
    X.IsPointOfBase x → (∀ e, a e ≠ 0) → 𝔼 e : K →+* ℂ, (‖X.period (e ∘ x) fun i => a e i‖ ^ 2)⁻¹ ≤ C * height x
  masserWustholz : ∃ C : ℕ, ∀ (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] (x), X.IsPointOfBase x → (∀ i, x i ∈ K) →
    ∃ b : ℕ, 0 < b ∧ b ≤ C * (Module.finrank ℚ K * height x) ^ C ∧ ∀ (j : ℕ) (u : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]),
      (∀ σ ∈ K.fixingSubgroup, ∃ w, X.gal σ x * u - u * X.gal σ x = ℓ ^ j • w) →
      ∃ w, ∀ σ ∈ K.fixingSubgroup, Commute (X.gal σ x) (b • u + ℓ ^ j • w)
  monodromy (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] (j : ℕ) {f} : f ∉ X.base →
    ∃ x : Fin X.m → Qbar, X.IsPointOfBase x ∧ MvPolynomial.aeval x f ≠ 0 ∧ ∀ s ∈ symplecticGroup (Fin g) ℤ_[ℓ],
      ∃ σ ∈ K.fixingSubgroup, σ ∘ x = x ∧ ∃ w, X.gal σ x = s + ℓ ^ j • w

end Family

structure Ordinary (p : ℕ) (P : ℤ[X]) : Prop where
  monic : P.Monic
  separable : (P.map (Int.castRingHom ℚ)).Separable
  weil (z : ℂ) : aeval z P = 0 → ‖z‖ ^ 2 = p
  slopes {v} (a : Qbar) : IsPrimeOver p v → aeval a P = 0 → v a = 1 ∨ v a = (p : ℝ)⁻¹

structure DeligneModule (g p : ℕ) (P : ℤ[X]) (j : ℝ[X]) where
  F : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ
  ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ
  root : aeval F P = 0
  alternating : ψᵀ = -ψ
  principal : ψ.det = 1
  similitude : Fᵀ * ψ * F = p • ψ
  positive (a : HomologyBasisIndex g → ℝ) : a ≠ 0 → 0 < (aeval (intMat ℝ F) j *ᵥ a) ⬝ᵥ intMat ℝ ψ *ᵥ a

namespace Family
variable {ℓ} {g p : ℕ} {P : ℤ[X]} {j : ℝ[X]} (X : Family ℓ g)

structure IsSimilar (D : DeligneModule g p P j) (x : Fin X.m → Qbar) (e : Qbar →+* ℂ) (c : ℝ)
    (f : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℝ) : Prop where
  complex (a) : X.period (e ∘ x) (f *ᵥ aeval (intMat ℝ D.F) j *ᵥ a) = Complex.I • X.period (e ∘ x) (f *ᵥ a)
  length (a) : ‖X.period (e ∘ x) (f *ᵥ a)‖ ^ 2 = c * ((aeval (intMat ℝ D.F) j *ᵥ a) ⬝ᵥ intMat ℝ D.ψ *ᵥ a)

structure IsLift (D : DeligneModule g p P j) (v : AbsoluteValue Qbar ℝ) (e : Qbar →+* ℂ) (x : Fin X.m → Qbar)
    (f : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) : Prop where
  on : X.IsPointOfBase x
  unit : IsUnit f
  similar : X.IsSimilar D x e 1 (intMat ℝ f)
  integral (i) : v (x i) ≤ 1
  fixed {σ} : IsFrob v p σ → σ ∘ x = x
  frobenius {σ} : IsFrob v p σ → X.gal σ x * X.betti x e * intMat ℤ_[ℓ] f = X.betti x e * intMat ℤ_[ℓ] (f * D.F)
  conjugate (σ : GalQ) : (∀ a : Qbar, aeval a P = 0 → σ a = a) →
    ∃ (θ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℚ) (c : ℝ) (I I' : Submodule ℤ (Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℚ)) (s : ℚ_[ℓ][X]),
      IsUnit θ ∧ X.IsSimilar D (σ ∘ x) e c (θ.map (↑)) ∧
      (∀ a ∈ I, a ∈ Algebra.adjoin ℚ {intMat ℚ D.F} ∧ ∃ u, θ * a = intMat ℚ u) ∧
      (∀ a ∈ I', a ∈ Algebra.adjoin ℚ {intMat ℚ D.F} ∧ ∃ u, a * θ⁻¹ = intMat ℚ u) ∧
      I * I' = (Algebra.adjoin ℤ {intMat ℚ D.F, p • (intMat ℚ D.F)⁻¹}).toSubmodule ∧
      (X.gal σ x * X.betti x e * intMat ℤ_[ℓ] f).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) =
        (X.betti (σ ∘ x) e).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) * θ.map ((↑) : ℚ → ℚ_[ℓ]) * aeval (intMat ℚ_[ℓ] D.F) s

end Family

structure Moduli where
  family (g : ℕ) : Family ℓ g
  basic {g} : 0 < g → (family g).Basic
  arithmetic {g} : 0 < g → (family g).Arithmetic
  rigid {g g' x y c u} (e e') : 0 < g → 0 < g' → (family g).IsPointOfBase x → (family g').IsPointOfBase y →
    (family g).IsHomAt (family g') x y e c u → (family g).IsHomAt (family g') x y e' c u
  algebraic {g} (K : Type) [Field K] [NumberField K] [Algebra K Qbar] {x : Fin (family g).m → K} :
    0 < g → (family g).IsPointOfBase x → ∃ (A : AbelianVariety K) (ρ : Representation ℚ_[ℓ] Gal(Qbar/K) (HomologyBasisIndex g → ℚ_[ℓ])),
      Nonempty (TateModule A ρ) ∧ ∀ (σ : Gal(Qbar/K)) (τ : GalQ), (∀ a, σ a = τ a) →
        ρ σ = toLin' (((family g).gal τ (algebraMap K Qbar ∘ x)).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))
  bound (g p : ℕ) : ℝ
  tsimerman (g : ℕ) {ε : ℝ} : 0 < ε → ∀ᶠ p : ℕ in atTop, bound g p ≤ (p : ℝ) ^ ε
  deligne {p v P} (e : Qbar →+* ℂ) : IsPrimeOver p v → Ordinary p P →
    ∃ j : ℝ[X], P.map (Int.castRingHom ℝ) ∣ j ^ 2 + 1 ∧ ∀ g, 0 < g → (family g).p₀ ≤ p →
      ∀ D : DeligneModule g p P j, ∃ x f, (family g).IsLift D v e x f ∧ height x ≤ bound g p

end ShtukaTheory.Abelian
