import AbcConjecture.NumberFields.Effective.Fiber.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Fiber
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep

def ExistsDatum : Prop :=
  ∀ {A : Arith} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (z : σ → ℝ) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    IsConfiguration₂ Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.Fin' y → HarderNarasimhan.IsIntegerLabel y ρ →
    Nonempty (Datum Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

def ExistsDatumOfLaw : Prop :=
  ∀ {A : Arith} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π' : ℝ),
    (∀ δ, Loc (Z δ)) → 0 ≤ π' → (∀ v, tv (law Z) (law (variableShear Z α γ 1 (N v))) ≤ π') → Function.Injective N →
    (∀ v, |N v| ≤ H) → 1 ≤ H → A.Fin' y → HarderNarasimhan.IsIntegerLabel y ρ → Nonempty (Datum Z α γ y ρ k N H π')

def TotalVariationShearOfFresh : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (α γ : σ) (I I' : Finset Name) (x c π : ℝ) (χ : ℤ),
    α ≠ γ → Fresh (fun _ : Unit => Z α) (fun _ => x) I' → Disjoint I I' → (∀ δ, δ ≠ α → DependsOn (Z δ) (I : Set Name)) →
    pr (fun ω => Real.exp c < |(Z γ ω : ℝ)|) ≤ π → tv (law Z) (law (variableShear Z α γ 1 χ)) ≤ π + 2 * |(χ : ℝ)| * Real.exp (c - x)

def OffNodesOfAdmissible : Prop :=
  ∀ {A : Arith} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IVar} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') (s : ℤ × ℤ), F.IsAdmissibleFiberPoint s → F.E.Off (qq s)

def FibFin : Prop :=
  ∀ {A : Arith} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IVar} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : Degree A} {n : ℕ} (S : Lev d n) (s : ℤ × ℤ),
    A.Fin' y → F.IsAdmissibleFiberPoint s → A.Fin' (F.fib s) ∧ HarderNarasimhan.IsIntegerLabel (F.fib s) (k * ρ) ∧ (F.fib s).mean = k * y.mean ∧
      d.D (F.fib s) ≤ F.tot S + (k * ρ : ℝ) ^ 2 * ht s

def NrmFibEq : Prop :=
  ∀ {A : Arith} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IVar} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.IsAdmissibleFiberPoint s → F.IsAdmissibleFiberPoint s' → nrm (F.fib s).ctr = nrm (F.fib s').ctr

def FibRep : Prop :=
  ∀ {A : Arith} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IVar} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : Degree A} {n : ℕ} (S : Lev d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.Fin' y → IsRep S Z a y e p m →
    Interlace (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin → F.IsAdmissibleFiberPoint s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := mass n S.κ (fun j => a (α, j)) - mass n S.κ (fun j => a (γ, j)) + S.eCB k (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.tot S / S.η + 2 * (k + 1) * T
    IsRep S (variableShear Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fib s) (δ / k + √(2 * μ / k)) (p - π') m' ∧
      ∀ m'', Fam S Z (p - π') m'' → m' + m'' < S.W.card →
        k * gd S a 0 ^ 2 - μ - δ * gd S a 0 ≤ nrm (F.fib s).ctr * gd S a 0 ∧ nrm (F.fib s).ctr ≤ k * gd S a 0 + δ

def CurveAt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ) (ζ : Comb W n) (κ κ₁ : ℝ) (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → NameSampleSpace → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    IsZeta ζ κ κ₁ l → CurveBoundAt ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → Unif (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v) (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (hS (K := AlgebraicClosure (ZMod p)) p (fun v => ptK (N v : ZMod p)) u (ptK ((s₁ : ZMod p) / s₂))) ≤ b →
    let Es := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := nrm (ζ E a)
    let δ := k * e₀ + b
    let μ := mass n κ (fun j => a (α, j)) - mass n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ ip x (ζ Es a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ Es a) ≤ δ / k + √(2 * μ / k) ∧
      nrm x ≤ k * r + δ

def RedFib : Prop :=
  ∀ {A : Arith} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IVar} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : Degree A} {n : ℕ} (S : Lev d n) (s : ℤ × ℤ) (T : ℝ),
    F.IsAdmissibleFiberPoint s → 2 * H < S.pmin → ht s + Real.log (H + 1) ≤ T →
    S.Most (4 * (k * ρ) * F.tot S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.reduceFiltration P (F.fib s)) (hS (K := AlgebraicClosure (ZMod P)) P (fun v => ptK (N v : ZMod P))
        (fun v => A.reduceFiltration P (F.E.z v)) (ptK ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

def StepFib : Prop :=
  ∀ {A : Arith} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IVar} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : Degree A} {n : ℕ} (S : Lev d n),
    A.Fin' y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.tot S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).nu (m • (k : ℝ≥0)⁻¹ • F.fib (0, 1))) ((A.pl ℓ).nu (m • (k : ℝ≥0)⁻¹ • F.fib ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (nrm (F.fib (0, 1)).ctr / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

def MassSub : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → Interlace a a' →
    0 ≤ mass n κ a - mass n κ a' ∧ mass n κ a - mass n κ a' ≤ n * κ

def FibreClassLaws : Prop := CurveAt ∧ RedFib ∧ ExistsDatumOfLaw ∧ TotalVariationShearOfFresh ∧ ExistsDatum ∧ OffNodesOfAdmissible ∧ FibFin ∧ NrmFibEq ∧ FibRep ∧ StepFib ∧ MassSub

def NumFib : Prop :=
  ∀ {A : Arith} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IVar} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : Degree A} {n : ℕ} (S : Lev d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    Num S b J t → Big n b C S.c₀ J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.Fin' y → IsRep S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → Interlace (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.IsAdmissibleFiberPoint s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.tot S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.fib s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      IsRep S (variableShear Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fib s) (e + 1 + S.lam * √(n / k)) (p - π') (m + J ^ 5)

def FiberLemmas : Prop := CurveAt ∧ RedFib ∧ ExistsDatum ∧ OffNodesOfAdmissible ∧ FibFin ∧ NrmFibEq ∧ FibRep ∧ StepFib ∧ MassSub

def FibNum : Prop := NumFib

end AbcNumberFields.E.Fiber
