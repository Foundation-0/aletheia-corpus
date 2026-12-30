module
public import AbcConjecture.NumberFields.Vojta.Effective.Bound
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.Statements
public import AbcConjecture.NumberFields.SharpDiscriminant.LocalForms.Statements
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.RationalSystems

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial WittJetsTheory AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Aux AbcNumberFields.SharpDiscriminant.Forms AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.SharpDiscriminant.Rat (Jet wittEval)
open AbcNumberFields.SharpDiscriminant.Core (Eqn)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def levelWeight (j : ℕ) : ℕ := p ^ j * (m + 1 - j)

def Above {ι S : Type} [CommRing S] (w : ℕ) (P : O S fun _ : ι => m + 1) : Prop :=
  ∀ a ∈ P.support, w ≤ Finsupp.weight (fun v => levelWeight p m v.1.2) a

def part {ι S : Type} [CommRing S] (w : ℕ) (P : O S fun _ : ι => m + 1) : O S fun _ : ι => m + 1 :=
  weightedHomogeneousComponent (fun v => levelWeight p m v.1.2) w P

def lin {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) :
    (O S fun _ : ι => m + 1) →ₐ[S] O S fun _ : κ => m + 1 :=
  aeval fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩

def shift {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : Pt p ι S) (Q : Jet K (m + 1) ι) :
    O S fun _ : ι => m + 1 := ev K _ (Pt.map (C : S →+* O S fun _ : ι => m + 1) x + uni p _ S) Q

def Linear {ι κ S : Type} [Fintype κ] [CommRing S] (x : Pt p ι S) (J : ι → κ → S)
    (x' : Pt p ι (O S fun _ : κ => m + 1)) : Prop := ∀ v : Var fun _ : ι => m + 1, Above p m (levelWeight p m v.1.2 + 1)
  ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2 - lin p m J (X v))

def Slides (K : Type) [Field K] {ι κ S : Type} [Fintype κ] [CommRing S] [Algebra K S] (x : Pt p ι S) (J : ι → κ → S) :
    Prop := ∀ t, ∃ x', Linear p m x J x' ∧ ∀ f : Jet K (m + 1) ι, ev K _ x f = 0 → Above p m t (ev K _ x' f)

def jacobian {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R] (ρ : ν → MvPolynomial (σ ⊕ ν) R) :
    MvPolynomial (σ ⊕ ν) R :=
  (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det

def VanishesOn (K : Type) [Field K] {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ : ℕ) (Q : Jet K (m + 1) (σ ⊕ ν)) : Prop :=
  ∃ E : ℕ, (wittEval p K (uni p (fun _ : σ ⊕ ν => m + 1) K) (jacobian ρ)).coeff 0 ^ E * Q ∈ Ideal.span
    (ev K (fun _ : ν => m + 1) (fun i => wittEval p K (uni p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) ''
      {P | P ∈ weightedDegreeGE p (fun _ : ν => m + 1) K 1 θ})

def TorusForm (K : Type) [Field K] {ι : Type} [Fintype ι] (Q : Jet K (m + 1) ι) (D k : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  ∃ R ∈ weightedDegreeLE p (fun _ : Option ι ⊕ ι => m + 1) K 1 k, ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : Pt p ι A)
    (u : WittVector p A) (t : ι → A), (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
    (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) → (∀ l, Eqn (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
    u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l)) R

def Kind {ι : Type} [Fintype ι] (D W : ℕ) (e : ι → ℤ) (ε N : ℕ) : Prop :=
  (e = 0 ∧ ε = 0 ∧ N = 0) ∨ ((∃ l, ¬ (p : ℤ) ∣ e l) ∧ ε = 0 ∧ N = D + 2 * ∑ l, (e l).natAbs) ∨
    (ε = 1 ∧ N = W + ∑ l, (e l).natAbs)

def IsAuxiliary (K : Type) [Field K] {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (D W θ : ℕ) (Q : Jet K (m + 1) (σ ⊕ ν)) : Prop :=
  Q ≠ 0 ∧ (∀ a ∈ Q.support, ∀ l, tw p a l ≤ (D + 1) * p ^ m) ∧ VanishesOn p m K ρ θ Q ∧
    ∀ e ε N, Kind p D W e ε N → TorusForm p m K Q D (5 * W + D + 3 * ∑ l, (e l).natAbs) e ε N
end Defs

def MassTailDouble : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 →
  x ^ p ^ 2 ^ l = 2⁻¹ → ∀ (i : Fin s) (y : ℕ),
    2 ^ 2 ^ y * jetMass p (m := 2 ^ l) x (fun b => Finsupp.weight (wD p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      16 * jetMass p (s := s) (m := 2 ^ l) x (fun _ => True)

def TorusCount : Prop := ∀ (p : ℕ) [Fact p.Prime] (s l y H : ℕ), 0 < s → 2 * 2 ^ l ≤ p → 64 * s * H ≤ 2 ^ 2 ^ y →
  ∃ w₀ : ℕ, (∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (wW p) b ≤ w₀ ∧
      (l + 10 * s + 10 + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (wD p i₀) b}.ncard) +
    H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (wW p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (wD p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard <
    {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (wW p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (wD p i) b ≤ (l + 10 * s + 10) * p ^ 2 ^ l}.ncard

def InverseJets : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (s m g : ℕ)
  (f : Fin s → MvPolynomial (Fin s) (WittVector p K)), (∀ i, (f i).totalDegree ≤ g) →
  ∃ η : Fin s × Fin m → JetPolynomial₂ (MvPolynomial (Fin s) K) s m, (∀ v, WeightedDegreeLe (wW p) (wW p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (s + 1) * (g + 1) * wW p v) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin s) A) (v : Fin s × Fin m),
      (wittEval p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 ^ (2 * wW p v) * (x v.1).coeff (v.2 + 1) =
        eval₂ (aeval fun l => (x l).coeff 0).toRingHom (fun v' => (wittEval p K x (f v'.1)).coeff (v'.2 + 1)) (η v)

def TorusAuxiliary : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y : ℕ), 0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
    ∃ Q, IsAuxiliary p (2 ^ l) K ρ (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10)) (card ν * (l - y - 4)) Q

def InitialForm : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι κ : Type) [Field K] [CommRing S] [Algebra K S]
  [Fintype κ] (Q : Jet K (m + 1) ι) (x : Pt p ι S) (J : ι → κ → S) (x' : Pt p ι (O S fun _ : κ => m + 1)) (w : ℕ),
  Above p m w (shift p m x Q) → Linear p m x J x' →
    Above p m w (ev K _ x' Q) ∧ part p m w (ev K _ x' Q) = lin p m J (part p m w (shift p m x Q))

def LinearLaws : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (S ι κ : Type) [CommRing S] [CharP S p] [Fintype ι] [Fintype κ]
  (x : Pt p ι S) (J : ι → κ → S), (Linear p m x J fun l => WittVector.map C (x l) +
      ∑ k, WittVector.teichmuller p (C (J l k)) * uni p (fun _ : κ => m + 1) S k) ∧
    ∀ x', Linear p m x J x' → ∀ (μ : Type) (f : μ → MvPolynomial ι (WittVector p S)),
      Linear p m (fun i => eval x (f i)) (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k)
        fun i => eval₂ (WittVector.map C) x' (f i)

def EtaleDeformation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t : ℕ) (Ω ι κ : Type) [Field Ω] [CharP Ω p] [Fintype ι]
  [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : Pt p ι Ω) (J : ι → κ → Ω),
  (∀ i ∉ T, Eqn (m + 1) (eval x (ρ i)) 0) →
  EtaleAt T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  (∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    ∃ x', Linear p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m, Above p m t ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)

def GenericSlides : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ : Type) [Field K] [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p K)) (x : Pt p ι Ω)
  (J : ι → κ → Ω), (∀ i ∉ T, Eqn (m + 1) (wittEval p K x (ρ i)) 0) →
  EtaleAt T (fun i => (ρ i).map WittVector.constantCoeff) (fun l => (x l).coeff 0) →
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  (∀ i ∉ T, ∀ k, ∑ l, (wittEval p K x (pderiv l (ρ i))).coeff 0 * J l k = 0) →
    Slides p m K x J

def Invariance : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι κ μ : Type) [Field K] [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype ι] [Fintype κ] [Fintype μ] (Q : Jet K (m + 1) ι) (x : Pt p ι Ω) (J : ι → κ → Ω) (w : ℕ),
  Above p m w (shift p m x Q) → Slides p m K x J → ∀ (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] (ν : ι → μ → Ω')
    (b : κ → μ → Ω'), lin p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a)
      ((part p m w (shift p m x Q)).map (algebraMap Ω Ω')) = lin p m ν ((part p m w (shift p m x Q)).map (algebraMap Ω Ω'))

def NormalOrder : Prop := ∀ (p : ℕ) [Fact p.Prime] (m θ : ℕ) (K Ω σ ν μ : Type) [Field K] [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : Jet K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) Ω)
  (v : σ ⊕ ν → μ → Ω) (c : ν → Ω) (w : ℕ), VanishesOn p m K ρ θ Q → (∀ i, Eqn (m + 1) (wittEval p K x (ρ i)) 0) →
  (wittEval p K x (jacobian ρ)).coeff 0 ≠ 0 →
  (∀ i a, ∑ l, (wittEval p K x (pderiv l (ρ i))).coeff 0 * v l a = 0) → Above p m w (shift p m x Q) →
    ∀ I ∈ (lin p m (fun l => Sum.elim (v l) fun k => if l = .inr k then c k else 0) (part p m w (shift p m x Q))).support,
      θ * p ^ m ≤ ∑ k, tw p I (.inr k)

def Triangular : Prop := ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ) (S : Type) [CommRing S] (P : O S fun _ : Fin n => m + 1)
  (I : Mon fun _ : Fin n => m + 1) (a : Fin n → Fin n → S), (∀ I' ∈ P.support, toLex (tw p I') ≤ toLex (tw p I)) →
  (∀ i j, j < i → a i j = 0) → (lin p m a P).coeff I = (∏ i, a i i ^ tw p I i) * P.coeff I

def ChartCoefficient : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι μ : Type) [Field K] [CharP K p] [Fintype ι]
  [Fintype μ] (Q : Jet K (m + 1) ι) (D k θ : ℕ) (e : ι → ℤ) (ε N : ℕ) (I : Mon fun _ : μ => m + 1),
  TorusForm p m K Q D k e ε N → deg p 1 I ≤ θ → ∃ R ∈ weightedDegreeLE p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ),
    ∀ (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : Pt p ι Ω) (u : WittVector p Ω) (y : Option ι × μ → WittVector p Ω)
      (w : ℕ), (∀ l, (x l).coeff 0 ≠ 0) → u.coeff 0 ≠ 0 → (∀ l, t l * u' l = u ^ ε) →
      (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
      Above p m w (shift p m x Q) → Finsupp.weight (fun v => levelWeight p m v.1.2) I = w →
      u.coeff 0 ^ (N * p ^ m) * (lin p m (fun l a => (x l).coeff 0 *
          ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0)) (part p m w (shift p m x Q))).coeff I =
        (∏ l, (x l).coeff 0) ^ (D * p ^ m) * ev K _ (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) R

abbrev Entry (ι : Type) (r' r : ℕ) : Type := ((Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r)) ⊕ Option (Fin r)

def Adapted {σ κ Ω : Type} [DecidableEq σ] [Fintype κ] [Field Ω] {r' r : ℕ} (A : σ ⊕ Fin r → κ → Ω)
    (ν : σ ⊕ Fin r → Fin r' → Ω) (y : σ ⊕ Fin r → Fin r' ⊕ Fin r → Ω) (π : Option (Fin r) → Ω) : Prop :=
  (∀ a, ∃ b : κ → Ω, ∀ l, y l (.inl a) = π none * ν l a + ∑ k, A l k * b k) ∧
    ∀ j, ∃ (b : κ → Ω) (b' : Fin r' → Ω) (c : Fin r → Ω), c j = 1 ∧ (∀ i, j < i → c i = 0) ∧
      ∀ l, π (some j) * y l (.inr j) = ∑ k, A l k * b k + ∑ a, ν l a * b' a + Sum.elim (fun _ => 0) c l

def TensorSection : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω σ κ : Type) [Field K] [CharP K p] [Field Ω]
  [Algebra K Ω] [Fintype σ] [DecidableEq σ] [Fintype κ] (r' r D W l' : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) (WittVector p K)) (Q : Jet K (m + 1) (σ ⊕ Fin r))
  (x : Pt p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
  (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω), IsAuxiliary p m K ρ D W (l' + (r - 1) * (D + 1)) Q →
  (∀ i, wittEval p K x (ρ i) = 0) → (wittEval p K x (jacobian ρ)).coeff 0 ≠ 0 → (∀ l, (x l).coeff 0 ≠ 0) →
  (Slides p m K x fun l k => (x l).coeff 0 * A l k) →
  (∀ i a, ∑ l, (wittEval p K x (pderiv l (ρ i)) * x l * ν (l, a)).coeff 0 = 0) →
  (∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω), ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a, (ν (.inl s, a)).coeff 0 * b' a) →
  let θ := card (σ ⊕ Fin r) * (D + 1)
  ∃ Q' ∈ weightedDegreeLE p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K 1 (3 * θ : ℕ), ev K _ (Sum.elim x ν) Q' ≠ 0 ∧
    ∀ (e : σ ⊕ Fin r → ℤ) (ε N : ℕ) (e₀ : ℤ), Kind p D W e ε N → ¬ (p : ℤ) ∣ e₀ →
      ∃ R ∈ weightedDegreeLE p (fun _ : Entry (σ ⊕ Fin r) r' r => m + 1) K 1 (5 * W + D + 3 * ∑ l, (e l).natAbs + 3 * θ : ℕ),
        ∀ (Ω' : Type) [Field Ω'] [Algebra K Ω'] [Algebra Ω Ω'] [IsScalarTower K Ω Ω'] (u' t : Pt p (σ ⊕ Fin r) Ω')
          (u β : WittVector p Ω') (y : Option (σ ⊕ Fin r) × (Fin r' ⊕ Fin r) → WittVector p Ω')
          (π : Option (Fin r) → WittVector p Ω'), let x' := Pt.map (algebraMap Ω Ω') x
          u.coeff 0 ≠ 0 → (∀ o, (π o).coeff 0 ≠ 0) → (∀ l, t l * u' l = u ^ ε) →
          (∀ l, x' l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) → (ε ≠ 0 → ∀ a, y (none, a) = 0) →
          Adapted (fun l k => algebraMap Ω Ω' (A l k)) (fun l a => algebraMap Ω Ω' ((ν (l, a)).coeff 0))
            (fun l a => ((y (some l, a)).coeff 0 + e l * (y (none, a)).coeff 0 / u.coeff 0) / e₀)
            (fun o => (π o).coeff 0) →
          β * π none ^ θ * u ^ N = (∏ l, x' l) ^ D * (∏ j, π (some j)) ^ l' →
          algebraMap Ω Ω' (ev K _ (Sum.elim x ν) Q') = β.coeff 0 ^ p ^ m *
            ev K _ (Sum.elim (Sum.elim (Sum.elim (fun o : Option (σ ⊕ Fin r) => o.elim u u') t) y) π) R

def TorusCountOf : Prop := (∀ (p : ℕ) [Fact p.Prime], MassTails p) → MassTailDouble → TorusCount
def TorusAuxiliaryOf : Prop := (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ChartSubst p K ∧
  ChartFormZero p K ∧ ChartFormFine p K ∧ ChartFormDoubleWeight p K) → TorusCount → InverseJets → TorusAuxiliary
def EtaleDeformationOf : Prop := LinearLaws → EtaleDeformation
def GenericSlidesOf : Prop := EtaleDeformation → GenericSlides
def InvarianceOf : Prop := LinearLaws → InitialForm → Invariance
def NormalOrderOf : Prop := LinearLaws → InitialForm → EtaleDeformation → NormalOrder
def ChartCoefficientOf : Prop := LinearLaws → InitialForm → ChartCoefficient
def TensorSectionOf : Prop := Invariance → NormalOrder → Triangular → ChartCoefficient → TensorSection

end AbcNumberFields.V.Four
