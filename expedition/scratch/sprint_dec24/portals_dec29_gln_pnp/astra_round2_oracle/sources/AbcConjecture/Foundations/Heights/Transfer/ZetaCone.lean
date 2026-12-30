module

public import AbcConjecture.Foundations.Heights.LimitSpace.Defs
public import AbcConjecture.Foundations.JetTheory.Jets
public import AbcConjecture.Foundations.JetTheory.TripodFiberFormula

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

section Fibres
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ}
open Classical in
def hI [Infinite K] (hM : M.mass = 1) (N : Fin k → OnePoint K) (z : Fin k → M.F) (s : K × K) : M.F :=
  if h : ∃ D : HarderNarasimhan.Data M k, (∀ v, D.g v = HarderNarasimhan.nodeMat (N v)) ∧ D.z = z then (h.choose.h hM).fib s else 0
open Classical in
def hS [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Fin k → OnePoint K) (z : Fin k → M.F)
    (s : OnePoint K) : M.F :=
  JetTheory.hInf p (Finset.univ.image N) (Function.extend N z 0) s
def N3 (K : Type) [Field K] : Fin 3 → OnePoint K := ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty]
def rc (ρ : ℕ) (x : M.F) : M.F := (x.round 1 0 one_pos).clip ρ
def lab (W : LeveledPartitionPartyModel K) (l : ℝ≥0) {Γ : Type} (Z : NameSampleSpace → Γ) : W.M.F := l • W.F (LeveledPartitionParty.F (Setoid.ker Z))
end Fibres

variable {p : ℕ} [Fact p.Prime] [NeZero p]
def ptK (s : ZMod p) : OnePoint (AlgebraicClosure (ZMod p)) := (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s :)
def reduceModPrime {n : ℕ} (x : ZMod (p ^ n)) : ZMod p := (x.val : ZMod p)

def Comb (W : JetTheory.ResData p) (n : ℕ) : Type 1 :=
  ∀ {σ : Type} [Fintype σ], (σ → NameSampleSpace → ZMod (p ^ n)) → (σ × Fin n → ℝ≥0) → W.M.F

structure IsZeta {W : JetTheory.ResData p} {n : ℕ} (ζ : Comb W n) (κ κ₁ : ℝ) (l : ℝ≥0) : Prop where
  add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a b,
    Unif (fun ω α => E α ω) → ζ E (a + b) = ζ E a ⊞₂ ζ E b
  smul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) (t : ℝ≥0) a,
    Unif (fun ω α => E α ω) → ζ E (t • a) = t • ζ E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a b, Unif (fun ω α => E α ω) →
    HCone.ip (ζ E a) (ζ E b) = ∑ x, ∑ y, (a x : ℝ) * gram σ n κ x y * b y
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → NameSampleSpace → ZMod (p ^ n)) (i : τ ↪ σ) a,
    Unif (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → ζ E a = ζ (E ∘ i) fun q => a (i q.1, q.2)
  equi : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a (g : GG),
    Unif (fun ω α => E α ω) → g • ζ E a = ζ (fun α => variableMap₂ g (E α)) a
  shear : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a (α γ : σ) (β χ : ZMod (p ^ n)),
    α ≠ γ → IsUnit β → Unif (fun ω α => E α ω) → (∀ m, lev (fun j => a (α, j)) m ≤ lev (fun j => a (γ, j)) m) →
    ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a = ζ E a
  shift_invariant : ∀ {Δ : Type} (E : NameSampleSpace → ZMod (p ^ n)) (Z : NameSampleSpace → Δ) (f : Δ → ZMod (p ^ n)) a, Unif E → Indep E Z →
    ∑ j, a ((), j) ≤ 1 →
    ζ (fun _ : Unit => fun ω => E ω + f (Z ω)) a ⊞₂ lab W l Z = ζ (fun _ : Unit => E) a ⊞₂ lab W l Z
  mod : ∀ (E E' : NameSampleSpace → ZMod (p ^ n)) a, Unif E → Unif E' →
    dist (ζ (fun _ : Unit => E) a) (ζ (fun _ : Unit => E') a) ≤
      4 * (l * ∑ j, a ((), j)) * √(JetTheory.H fun ω => E ω - E' ω)
  massF : ∀ {Δ : Type} (E : NameSampleSpace → ZMod (p ^ n)) (Z : NameSampleSpace → Δ) a, Unif E → Indep E Z →
    HCone.ip (ζ (fun _ : Unit => E) a) (lab W 1 fun ω => (E ω, Z ω)) = mass n κ₁ fun j => a ((), j)
  inX : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a,
    Unif (fun ω α => E α ω) → JetTheory.HasWordLimitSteps W (ζ E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) (Z : NameSampleSpace → Δ) a b
    (y y' : W.M.F), Unif (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → JetTheory.FixX W Z y → JetTheory.FixX W Z y' →
    dist (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') ^ 2 = dist (ζ E a) (ζ E b) ^ 2 + dist y y' ^ 2
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a,
    Unif (fun ω α => E α ω) → (ζ E a).mean = 0
  tail : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a (A : ℝ≥0),
    Unif (fun ω α => E α ω) → (A * dist (ζ E a) ((ζ E a).clip A)) ^ 2 ≤ 3 * HCone.nrm (ζ E a) ^ 4

def CurveBoundAt {W : JetTheory.ResData p} {n : ℕ} (ζ : Comb W n) (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ) (e : ℝ) : Prop :=
  ∀ (E : σ → NameSampleSpace → ZMod (p ^ n)) (N : Fin k → ZMod (p ^ n)) (β χ : ZMod (p ^ n)) (s : ZMod p),
    Unif (fun ω α => E α ω) → Function.Injective (fun v => reduceModPrime (N v)) → IsUnit β → s * reduceModPrime β = reduceModPrime χ →
    k * HCone.nrm (ζ E a) ^ 2 - (mass n κ (fun j => a (α, j)) - mass n κ fun j => a (γ, j)) - e ≤
      HCone.ip (hS p (fun v => ptK (reduceModPrime (N v)))
          (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (ptK s))
        (ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a)

def tile {W : JetTheory.ResData p} {n η Λ} (𝒥 : JetTheory.Jets W n η Λ) : Comb W n :=
  fun E a => 𝒥.comb E fun q => a (q.1, q.2.2) * (JetTheory.lo η q.2.1).toNNReal

end AbcFoundations.Heights
