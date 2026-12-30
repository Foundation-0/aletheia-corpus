module

public import AbcConjecture.Foundations.JetTheory.Jets
public import AbcConjecture.Foundations.JetTheory.CutAndMeetMaps
public import AbcConjecture.Foundations.JetTheory.Lifts.Variables

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

section HZ
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
open Classical in
def hZ {k : ℕ} (c : Fin k → ℤ) (z : Fin k → M.F) (s : ℤ) : M.F :=
  hInf p (Finset.univ.image fun i => ((c i : K) : OnePoint K))
    (fun v => if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0) ((s : K) : OnePoint K)
end HZ

def n3 : Fin 3 → ℕ := ![0, 2, 3]
def thetaNNReal (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal
def hiN (η l : ℝ) : ℝ≥0 := (hi η l).toNNReal
def loNNReal (η l : ℝ) : ℝ≥0 := (lo η l).toNNReal
def ln {m : ℕ} (E₁ E₂ : NameSampleSpace → ZMod m) (s : ℤ) : NameSampleSpace → ZMod m := fun ω => E₁ ω + (s : ZMod m) * E₂ ω
def boxConvexCombination {X : Type} [MetricSpace X] [HCone X] [Hadamard X] (α : ℝ) (x y : X) : X :=
  (1 - α).toNNReal • x ⊞₂ α.toNNReal • y

variable {p : ℕ} [Fact p.Prime] [NeZero p]
structure Tower (W : ResData p) (n : ℕ) (lam η : ℝ) where
  G : ℕ → (NameSampleSpace → ZMod (p ^ n)) → W.M.F
  q : ℕ → (NameSampleSpace → ZMod (p ^ n)) → W.M.F
  f : ℕ → (NameSampleSpace → ZMod (p ^ n)) → W.M.F
  G_zero : ∀ E, Unif E → G 0 E = 0
  GIsNormalPoint : ∀ j ≤ n, IsNormalPoint (G j)
  G_flat : ∀ j ≤ n, ShiftLe (G j) (G j)
  G_neg : ∀ j ≤ n, ∀ E, Unif E → G j (fun ω => -E ω) = G j E
  G_mod : ∀ j ≤ n, ∀ E E', Unif E → Unif E' → (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  G_le : ∀ j ≤ n, ShiftLe (G j) (FZ W)
  G_nrm : ∀ j ≤ n, ∀ E, Unif E → nrm (G j E) ^ 2 = j * wd η ∧ HasSubGaussianMoments (G j E)
  mix_normalPoint : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, IsNormalPoint fun E => boxConvexCombination α (G j E) (G (j + 1) E)
  mix_le : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, ShiftLe (fun E => boxConvexCombination α (G j E) (G (j + 1) E)) (FZ W)
  mix_nrm : ∀ j < n, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ E, Unif E → HasSubGaussianMoments (boxConvexCombination α (G j E) (G (j + 1) E)) ∧
    nrm (boxConvexCombination α (G j E) (G (j + 1) E)) ^ 2 ≤ (j + 1) * wd η ∧
    dist (boxConvexCombination α (G j E) (G (j + 1) E)) (G (j + 1) E) ^ 2 = (1 - α) ^ 2 * wd η
  q_normalPoint : ∀ j < n, IsNormalPoint (q j)
  q_le : ∀ j < n, ShiftLe (q j) fun E => hiN η lam • FZ W E
  q_nrm : ∀ j < n, ∀ E, Unif E → nrm (q j E) ≤ 2 * lam * √(n + 1)
  f_normalPoint : ∀ j < n, IsNormalPoint (f j)
  f_le : ∀ j < n, ShiftLe (f j) (FZ W)
  f_nrm : ∀ j < n, ∀ E, Unif E → nrm (f j E) ^ 2 = Real.log p + j * wd η
  Phi_subG : ∀ j < n, ∀ E₁ E₂, Unif (pair E₁ E₂) → HasSubGaussianMoments (q j E₁ ⊞₂ hiN η lam • G j E₂)
  Phi_mod : ∀ j < n, ∀ E₁ E₂ (s s' : ℤ), Unif (pair E₁ E₂) → (p : ℤ) ∣ s - s' →
    q j (ln E₁ E₂ s) ⊞₂ hiN η lam • G j E₂ = q j (ln E₁ E₂ s') ⊞₂ hiN η lam • G j E₂
  cut_nodes : ∀ j < n, ∀ (r : (NameSampleSpace → ZMod (p ^ n)) → W.M.F), r = f j ∨ r = G (j + 1) → ∀ E₁ E₂, Unif (pair E₁ E₂) →
    let x := fun v : Fin 3 => lam.toNNReal • r (ln E₁ E₂ (n3 v)) ⊞₂ lam.toNNReal • G j E₂
    let u := hZ p (fun v => (n3 v : ℤ)) x 6
    InInvariantPolarCone u ∧ cut W (thetaNNReal η lam) u = q j (ln E₁ E₂ 6) ⊞₂ hiN η lam • G j E₂ ∧
    ∀ {Δ : Type} (Z : NameSampleSpace → Δ) (y : Fin 3 → W.M.F), Indep (pair E₁ E₂) Z → (∀ v, Fix Z (y v)) →
      hZ p (fun v => (n3 v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ hZ p (fun v => (n3 v : ℤ)) y 6
  meet_near : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ E, Unif E → InInvariantPolarCone (meet W lam.toNNReal (fun E' => ρ • q j E') E) ∧
    dist (meet W lam.toNNReal (fun E' => ρ • q j E') E) (lam.toNNReal • G (j + 1) E) ^ 2 ≤ lam ^ 2 / ρ
  prZ_line : ∀ j < n, ∀ ϱ : ℝ≥0, lam ≤ ϱ → ∀ E E', Unif (pair E E') →
    prZ E (lam.toNNReal • FZ W (ln E E' p) ⊞₂ ϱ • G j E') = lam.toNNReal • f j E
  nodes_mix : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) (α : ℝ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → 2 * Real.exp (wd η) / k ≤ α → α ≤ 1 → Unif (pair E₁ E₂) →
    let x := fun v : Fin k => loNNReal η lam • (boxConvexCombination α (G j (ln E₁ E₂ (c v))) (G (j + 1) (ln E₁ E₂ (c v))) ⊞₂ G j E₂)
    (∀ v, (k * nrm (x v)) ^ 2 - nrm (hZ p c x s) ^ 2 ≤ 2 * k * lo η lam * (hi η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * loNNReal η lam)⁻¹ • hZ p c x s)
      (boxConvexCombination (α - 1 / k) (G j (ln E₁ E₂ s)) (G (j + 1) (ln E₁ E₂ s)) ⊞₂ boxConvexCombination (1 / k) (G j E₂) (G (j + 1) E₂)) ≤
        η * √(2 * wd η) / k
  nodes_Phi : ∀ j < n, ∀ (k : ℕ) (c : Fin k → ℤ) (s : ℤ) E₁ E₂, 3 ≤ k →
    Function.Injective (fun i => (c i : ZMod p)) → Unif (pair E₁ E₂) →
    dist (hZ p c (fun v => q j (ln E₁ E₂ (c v)) ⊞₂ hiN η lam • G j E₂) s)
      ((k : ℝ≥0) • (q j (ln E₁ E₂ s) ⊞₂ hiN η lam • G j E₂)) ≤ 7 * lam * √(wd η)

def Tower.TowerInterpolant {W : ResData p} {n : ℕ} {lam η : ℝ} (T : Tower W n lam η) (j : ℕ) (α : ℝ) (E : NameSampleSpace → ZMod (p ^ n)) :
    W.M.F := boxConvexCombination α (T.G j E) (T.G (j + 1) E)

structure Site (Wb : ResData p) (n : ℕ) (lam η : ℝ) where
  W : ResData p
  [dense : W.IsDense]
  φ : W.M.toPP.Hom Wb.M.toPP
  lg : ∀ S : W.M.Sub Unit, FiniteLengthSystem.lg (M := Wb.M) (φ.app Unit S) = FiniteLengthSystem.lg S
  inc_g : ∀ (g : Ren) (y : W.M.F), FiniteLengthSystem.mapFiltration₂ φ lg (g • y) = g • FiniteLengthSystem.mapFiltration₂ φ lg y
  inc_F : ∀ x : LeveledPartitionParty Name, x.Plus → FiniteLengthSystem.mapFiltration₂ φ lg (W.F x) = Wb.F x
  T : Tower W n lam η
attribute [instance] Site.dense
def Site.inc {Wb : ResData p} {n : ℕ} {lam η : ℝ} (S : Site Wb n lam η) (y : S.W.M.F) : Wb.M.F := FiniteLengthSystem.mapFiltration₂ S.φ S.lg y

end AbcFoundations.JetTheory
