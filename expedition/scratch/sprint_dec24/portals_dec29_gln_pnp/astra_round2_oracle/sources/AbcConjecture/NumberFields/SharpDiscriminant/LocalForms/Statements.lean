module
public import AbcConjecture.NumberFields.SharpDiscriminant.LocalForms.Frames

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Forms
open MvPolynomial WittJetsTheory AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Aux

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def ChartForm {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ) (q : JetPolynomial₂ R s m)
    (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ Rf : MvPolynomial (LogVar s m) R, (∀ a, Rf.coeff a ∈ V) ∧ WeightedDegreeLe (logWeight p) κ Rf ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A) (u : WittVector p A)
      (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) → IsUnit (u.coeff 0) →
      (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N * eval₂ f.toRingHom (fun v => (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (logVal p u u' t) Rf

def ChartFormZero : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : JetPolynomial₂ R s m),
  (∀ b, q.coeff b ∈ V) → WeightedDegreeLe (wW p) W q → ChartForm p K V (2 * W) q 0 0 0

def ChartFormFine : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : JetPolynomial₂ R s m),
  (∀ b, q.coeff b ∈ V) → WeightedDegreeLe (wW p) W q → ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
    WeightedDegreeLe (wD p i₀) N (chartZ p R m e i₀ q) → ChartForm p K V (4 * W) q e 0 (min N W)

def ChartFormDoubleWeight : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R) (q : JetPolynomial₂ R s m),
  (∀ b, q.coeff b ∈ V) → WeightedDegreeLe (wW p) W q → ∀ e : Fin s → ℤ, ChartForm p K V (2 * W) q e 1 W

def NormPow : Prop := ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ) (x u u' : WittVector p A) (x' a : A),
  x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 → (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
  ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
    ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
      (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j

def HomogEval : Prop := ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A) (d : ι → ℕ) (N : ℕ)
  (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ), WeightedDegreeLe d N q →
  (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
  z i₀ ^ N * eval₂ f y q = eval₂ f z (∑ b ∈ q.support, C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
    ∏ v ∈ b.support, G v ^ b v)

def HilbertBound : Prop := ∀ (s g ρ : ℕ) (R G : Type) [CommRing R] [Algebra K R] (T : Fin s → R) (gen : G → R)
  (δ : MvPolynomial (Fin s) K) (ω : Fin (ρ + 1) → R), ω 0 = 1 → IsUnit (aeval T δ) → δ.totalDegree ≤ g → 0 < g →
  (∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) →
  ∃ Φ : Deg K R s ((ρ + 1) * g ^ s), ∀ D, Φ.F D = (restrictTotalDegree G K D).map (aeval gen).toLinearMap

def LocalFormsOf : Prop := Auxiliary p K → ChartFormZero p K → ChartFormFine p K → ChartFormDoubleWeight p K →
  HilbertBound K → LocalForms p K

def ChartFormZeroOf : Prop := HomogEval → ChartFormZero p K

def ChartFormFineOf : Prop := NormPow p → HomogEval → ChartFormFine p K

def ChartFormDoubleWeightOf : Prop := NormPow p → HomogEval → ChartFormDoubleWeight p K

end AbcNumberFields.SharpDiscriminant.Forms
