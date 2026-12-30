module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial WittJetsTheory AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Aux AbcNumberFields.SharpDiscriminant.Forms AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.SharpDiscriminant.Rat (Jet wittEval)
open Fintype (card)

def levelZeroVar {ι : Type} (m : ℕ) (i : ι) : Var fun _ : ι => m + 1 := ⟨(i, 0), Nat.succ_pos m⟩

def levelSuccVar {ι : Type} (m : ℕ) (v : ι × Fin m) : Var fun _ : ι => m + 1 :=
  ⟨(v.1, (v.2 : ℕ) + 1), by simp⟩

def normedLift (p : ℕ) (K : Type) [Field K] {ι : Type} {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : JetPolynomial₂ (MvPolynomial (Fin n) K) n m) : Jet K (m + 1) ι :=
  ∑ b ∈ q.support, rename (fun i => levelZeroVar m (e.symm i)) (q.coeff b) *
    (∏ i, X (levelZeroVar m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (wD p i) b)) *
    ∏ v ∈ b.support, X (levelSuccVar m (e.symm v.1, v.2)) ^ b v

def levelZeroCoeffs (p : ℕ) (K : Type) [Field K] (n m : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  restrictSupport K {a | ∀ i, a i ≤ p ^ m}

def graphSystem {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (i : Fin n) : MvPolynomial (Fin n) (WittVector p K) :=
  Sum.elim (fun _ => X i) (fun k => rename e (ρ k)) (e.symm i)

def levelZeroJacobian {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) : MvPolynomial (Fin n) K :=
  ((Matrix.of fun i j => pderiv j (f i)).det).map (WittVector.constantCoeff (p := p) (R := K))

def inTargetJets (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → JetPolynomial₂ (MvPolynomial (Fin n) K) n m) (q : JetPolynomial₂ (MvPolynomial (Fin n) K) n m) :
    JetPolynomial₂ (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ q.support, C (q.coeff b * (∏ i, X i ^ (D * p ^ m - Finsupp.weight (wD p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (wW p) b)) * ∏ v ∈ b.support, η v ^ b v

def AuxiliaryRoom : Prop := ∀ g δ l y n : ℕ, n ≤ g → (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y

def AuxiliaryUnknown : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (g δ l y : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν))), ChartSubst p K → TorusCount →
  ∀ η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) →
    JetPolynomial₂ (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ v, WeightedDegreeLe (wW p) (wW p v) (η v) ∧ ∀ b, ((η v).coeff b).totalDegree ≤
    4 * (card (σ ⊕ ν) + 1) * (2 ^ δ + 1) * wW p v) →
  0 < card ν → card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p →
  (g + 1) * (2 * l + δ + 10 * g + 20) ≤ 2 ^ y →
  let n := card (σ ⊕ ν); let m := 2 ^ l; let D := l + 10 * g + 10; let W := g * 2 ^ l * D
  ∃ q : JetPolynomial₂ (MvPolynomial (Fin n) K) n m, q ≠ 0 ∧ (∀ b, q.coeff b ∈ levelZeroCoeffs p K n m) ∧
    (∀ b ∈ q.support, ∀ i, Finsupp.weight (wD p i) b ≤ (l + 10 * n + 10) * p ^ m) ∧
    WeightedDegreeLe (wW p) (W * p ^ m) q ∧
    (∀ (e' : Fin n → ℤ) i₀, WeightedDegreeLe (wD p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (chartZ p _ m e' i₀ q)) ∧
    ∀ b, (∃ i, Finsupp.weight (wD p i) b + (y + 4) * p ^ m < l * p ^ m) →
      (inTargetJets p K D (W * p ^ m) (levelZeroJacobian (p := p) (graphSystem e ρ)) η q).coeff b = 0

def NormedLiftTowers : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [DecidableEq ι]
  (n : ℕ) (e : ι ≃ Fin n) (m D : ℕ) (q : JetPolynomial₂ (MvPolynomial (Fin n) K) n m),
  (∀ b, q.coeff b ∈ levelZeroCoeffs p K n m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (wD p i) b ≤ D * p ^ m) →
    ∀ a ∈ (normedLift p K e m D q).support, ∀ l, tw p a l ≤ (D + 1) * p ^ m

def NormedLiftNeZero : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ)
  (e : ι ≃ Fin n) (m D : ℕ) (q : JetPolynomial₂ (MvPolynomial (Fin n) K) n m),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (wD p i) b ≤ D * p ^ m) → q ≠ 0 → normedLift p K e m D q ≠ 0

def NormedLiftVanishes : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (l y D w : ℕ) (e : σ ⊕ ν ≃ Fin (card (σ ⊕ ν)))
  (η : Fin (card (σ ⊕ ν)) × Fin (2 ^ l) → JetPolynomial₂ (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l)),
  (∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin (card (σ ⊕ ν))) A)
      (v : Fin (card (σ ⊕ ν)) × Fin (2 ^ l)),
    (wittEval p K x (Matrix.of fun i j => pderiv j (graphSystem e ρ i)).det).coeff 0 ^ (2 * wW p v) *
      (x v.1).coeff (v.2 + 1) = eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (wittEval p K x (graphSystem e ρ v'.1)).coeff (v'.2 + 1)) (η v)) →
  ∀ q : JetPolynomial₂ (MvPolynomial (Fin (card (σ ⊕ ν))) K) (card (σ ⊕ ν)) (2 ^ l),
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (wD p i) b ≤ D * p ^ (2 ^ l)) → WeightedDegreeLe (wW p) w q →
  (∀ b, (∃ i, Finsupp.weight (wD p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
    (inTargetJets p K D w (levelZeroJacobian (p := p) (graphSystem e ρ)) η q).coeff b = 0) →
  VanishesOn p (2 ^ l) K ρ (card ν * (l - y - 4)) (normedLift p K e (2 ^ l) D q)

def NormedLiftForms : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
  ChartFormZero p K ∧ ChartFormFine p K ∧ ChartFormDoubleWeight p K →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin (card ι)) (l g m D W : ℕ)
    (q : JetPolynomial₂ (MvPolynomial (Fin (card ι)) K) (card ι) m),
  card ι ≤ g → l + 10 * card ι + 10 ≤ D → card ι ≤ W → (∀ b, q.coeff b ∈ levelZeroCoeffs p K (card ι) m) →
  (∀ b ∈ q.support, ∀ i, Finsupp.weight (wD p i) b ≤ D * p ^ m) → WeightedDegreeLe (wW p) (W * p ^ m) q →
  (∀ (e' : Fin (card ι) → ℤ) i₀, WeightedDegreeLe (wD p i₀) ((l + 10 * card ι + 10 + ∑ i, (e' i).natAbs) * p ^ m)
      (chartZ p _ m e' i₀ q)) →
  ∀ e' ε N, Kind p D W e' ε N →
    TorusForm p m K (normedLift p K e m D q) D (5 * W + D + 3 * ∑ l, (e' l).natAbs) e' ε N

def TorusAuxiliaryOfParts : Prop := AuxiliaryUnknown → NormedLiftTowers → NormedLiftNeZero →
  NormedLiftVanishes → NormedLiftForms → TorusAuxiliaryOf

end AbcNumberFields.V.Four
