module

public import AbcConjecture.Foundations.JetTheory.LevelInduction
import AbcConjecture.Foundations.JetTheory.WindowStep.RaisingLevel
import AbcConjecture.Foundations.JetTheory.WindowStep.Lifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p}

def mix {n : ℕ} (x y : UniformVariablePoint W n) (α : ℝ≥0) : UniformVariablePoint W n := fun E => (1 - α) • x E ⊞₂ α • y E
abbrev UniformVariablePoint.mul {n : ℕ} (c : ℝ≥0) (x : UniformVariablePoint W n) : UniformVariablePoint W n := fun E => c • x E

structure Window (D : Digits W) (n : ℕ) (η l : ℝ) where
  G : ℕ → UniformVariablePoint W n
  f : ℕ → UniformVariablePoint W n
  q : ℕ → UniformVariablePoint W n
  G_zero : ∀ E, G 0 E = 0
  GWindowIsNormalPoint : ∀ j ≤ n, IsNormalPoint (G j)
  G_mod : ∀ j ≤ n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) → G j E = G j E'
  G_unit : ∀ j ≤ n, ∀ (β : (ZMod (p ^ n))ˣ) E, Unif E → G j (fun ω => β * E ω) = G j E
  G_le : ∀ j j', j ≤ j' → j' ≤ n → ShiftLe (G j) (G j')
  G_le_F : ∀ j ≤ n, ShiftLe (G j) (FZ W)
  G_mass : ∀ j ≤ n, ∀ E, Unif E → ip (FZ W E) (G j E) = j * wd η ∧ nrm (G j E) ^ 2 = j * wd η
  G_near : ∀ j ≤ n, ∀ E, Unif E →
    Near (ResidueFiltrationSum W n E) (G j E) (digitSum D n (fun i => if i < j then windowIndicator η l else 0) E)
  G_shift : ∀ j < n, ∀ L L', Unif (pair L L') →
    G (j + 1) (fun ω => L ω + p * L' ω) ⊞₂ G j L' = G (j + 1) L ⊞₂ G j L'
  f_normalPoint : ∀ j < n, IsNormalPoint (f j)
  f_le_F : ∀ j < n, ShiftLe (f j) (FZ W)
  f_nrm : ∀ j < n, ∀ E, Unif E → nrm (f j E) ^ 2 = Real.log p + j * wd η
  f_mod : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → f j E = f j E'
  f_flat : ∀ j < n, ShiftLe (f j) (f j)
  f_shift : ∀ j < n, ∀ L L', Unif (pair L L') → f j (fun ω => L ω + p * L' ω) ⊞₂ G j L' = f j L ⊞₂ G j L'
  G_le_f : ∀ j < n, ShiftLe (G (j + 1)) (f j)
  q_normalPoint : ∀ j < n, IsNormalPoint (q j)
  q_mod : ∀ j < n, ∀ E E', (∀ ω, (p : ZMod (p ^ n)) ^ (j + 1) ∣ E ω - E' ω) → q j E = q j E'
  q_unit : ∀ j < n, ∀ (β : (ZMod (p ^ n))ˣ) E, Unif E → q j (fun ω => β * E ω) = q j E
  q_flat : ∀ j < n, ShiftLe (q j) (q j)
  q_le : ∀ j < n, ShiftLe (q j) fun E => WindowUpperEndNNReal η l • FZ W E
  q_nrm : ∀ j < n, ∀ E, Unif E → nrm (q j E) ≤ 2 * l * √(n + 1)
  q_shift : ∀ j < n, ∀ L L', Unif (pair L L') →
    q j (fun ω => L ω + p * L' ω) ⊞₂ WindowUpperEndNNReal η l • G j L' = q j L ⊞₂ WindowUpperEndNNReal η l • G j L'
  mix_normalPoint : ∀ j < n, ∀ α ≤ 1, IsNormalPoint (mix (G j) (G (j + 1)) α) ∧ ShiftLe (mix (G j) (G (j + 1)) α) (FZ W) ∧
    ShiftLe (G j) (mix (G j) (G (j + 1)) α)
  innerMixture : ∀ j < n, ∀ α ≤ 1, ∀ α' ≤ 1, ∀ E, Unif E →
    ip (mix (G j) (G (j + 1)) α E) (mix (G j) (G (j + 1)) α' E) = (j + α * α') * wd η
  mix_shift : ∀ j < n, ∀ α ≤ 1, ∀ L L', Unif (pair L L') →
    mix (G j) (G (j + 1)) α (fun ω => L ω + p * L' ω) ⊞₂ G j L' = mix (G j) (G (j + 1)) α L ⊞₂ G j L'
  subG : ∀ j < n, ∀ α ≤ 1, ∀ E E', Unif (pair E E') → HasSubGaussianMoments (mix (G j) (G (j + 1)) α E) ∧ HasSubGaussianMoments (q j E) ∧
    HasSubGaussianMoments (mix (G j) (G (j + 1)) α E ⊞₂ G j E') ∧ HasSubGaussianMoments (q j E ⊞₂ WindowUpperEndNNReal η l • G j E')
  curve_cut_eq : ∀ j < n, ∀ x, x = f j ∨ x = G (j + 1) → ∀ E₁ E₂, Unif (pair E₁ E₂) →
    let X := lab (UniformVariablePoint.mul l.toNNReal x) (UniformVariablePoint.mul l.toNNReal (G j)) E₁ E₂
    (∀ {Δ : Type} (Z : NameSampleSpace → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (pair E₁ E₂) Z → (∀ v ∈ C, Fix Z (y v)) →
      hR p C (fun v => X v ⊞₂ y v) s = hR p C X s ⊞₂ hR p C y s) ∧
    InInvariantPolarCone (hR p (NodesZeroTwoThree p) X (6 : ZMod p)) ∧
    cut W (theta η l) (hR p (NodesZeroTwoThree p) X (6 : ZMod p)) = lab (q j) (UniformVariablePoint.mul (WindowUpperEndNNReal η l) (G j)) E₁ E₂ (6 : ZMod p)
  meet_near_jet : ∀ j < n, ∀ ρ : ℝ≥0, 1 ≤ ρ → IsNormalPoint (meet W l.toNNReal (UniformVariablePoint.mul ρ (q j))) ∧ ∀ E, Unif E →
    dist (meet W l.toNNReal (UniformVariablePoint.mul ρ (q j)) E) (l.toNNReal • G (j + 1) E) ^ 2 ≤ l ^ 2 / ρ
  proj_shift_eq : ∀ j < n, ∀ c ϱ : ℝ≥0, c ≤ ϱ → ∀ E E' : NameSampleSpace → ZMod (p ^ n), Unif (pair E E') →
    prZ E (c • FZ W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G j E') = c • f j E
  curve_mix_estimate : ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, Unif (pair E₁ E₂) →
    2 * Real.exp (wd η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • lab (mix (G j) (G (j + 1)) α) (G j) E₁ E₂ v
    nrm (hR p C x s) ^ 2 = C.card ^ 2 * nrm (x s) ^ 2 - 2 * C.card * α * lo η l * (hi η l - lo η l) +
      (hi η l ^ 2 - lo η l ^ 2) ∧
    dist (hR p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • hR p C x s)
      (lab (mix (G j) (G (j + 1)) (α - (C.card : ℝ≥0)⁻¹)) (mix (G j) (G (j + 1)) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * wd η) / C.card
  curve_q_near : ∀ j < n, ∀ (C : Finset (OnePoint (ZMod p))) E₁ E₂ s, Unif (pair E₁ E₂) → 3 ≤ C.card →
    let Φ := lab (q j) (UniformVariablePoint.mul (WindowUpperEndNNReal η l) (G j)) E₁ E₂
    dist (hR p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(wd η)

open WindowStep in
private theorem Levels.le_up [W.IsDense] {D : Digits W} {η l : ℝ} (h : Par p η l) (T : Levels D η l) {n j j' : ℕ}
    (hj : j ≤ j') (hn : j' ≤ n) : ShiftLe ((T.G j).up n) ((T.G j').up n) := by
  induction j', hj using Nat.le_induction with
  | base => exact WindowStep.le_up hn (T.good j).flat
  | succ i hi ih =>
    obtain ⟨O, hG', -⟩ := T.step i
    have hi' := i.le_succ.trans hn
    have step := WindowStep.le_up hn ((O.lift_G h (T.good i)).mono h (T.good i) hG' le_rfl fun _ _ => zero_le)
    rw [up_up i.le_succ hn] at step
    exact ShiftLe.trans (isNormalPoint_up (hi.trans hi') (T.good j).isNormalPoint₂).eqv (isNormalPoint_up hi' (T.good i).isNormalPoint₂)
      (isNormalPoint_up hn (T.good (i + 1)).isNormalPoint₂).eqv (ih hi') step
namespace WindowStep
variable {j n : ℕ}
private theorem mix_up (x y : UniformVariablePoint W j) (α : ℝ≥0) : mix (x.up n) (y.up n) α = (mix x y α).up n := rfl
private theorem mul_up (c : ℝ≥0) (x : UniformVariablePoint W j) : UniformVariablePoint.mul c (x.up n) = (UniformVariablePoint.mul c x).up n := rfl

variable [W.IsDense] {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j} {O : InvMember D η l G} (h : Par p η l) (hG : Good D η l j G)
  (hj : j + 1 ≤ n) {G' q x : UniformVariablePoint W (j + 1)} {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)}
include h hG hj
private theorem lift_shift {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : Unif (pair E₁ E₂)) :
    x.up n (fun ω => E₁ ω + p * E₂ ω) ⊞₂ ϱ • G.up n E₂ = x.up n E₁ ⊞₂ ϱ • G.up n E₂ := by
  rw [← up_up j.le_succ hj G]
  exact shift_up (y := UniformVariablePoint.mul ϱ (G.up (j + 1))) hj (fun _ _ => hx.shift h hG le_rfl) hE
private theorem subGaussian_of_lift {ϱ : ℝ≥0} {γ} (hx : O.Lift ϱ γ x) (hE : Unif (pair E₁ E₂)) :
    HasSubGaussianMoments (x.up n E₁) ∧ HasSubGaussianMoments (x.up n E₁ ⊞₂ ϱ • G.up n E₂) := by
  rw [← up_up j.le_succ hj G]
  exact hx.subGaussian_lift h hG (O.lift_smul_G h hG ϱ) (unif_red_pair hj hj hE)
private theorem exists_mix (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ x, O.Lift 1 (α • windowIndicator η l) x ∧ mix (G.up n) (G'.up n) α = x.up n :=
  ⟨_, lift_mix h hG hG' hα, by rw [← up_up j.le_succ hj G, mix_up]; rfl⟩

variable (hG' : O.Lift 1 (windowIndicator η l) G') (hq : O.Lift (WindowUpperEndNNReal η l) (psi η l) q)
section Mix
variable {α α' : ℝ≥0} (hα : α ≤ 1)
include hG' hα
private theorem mix_normalPoint : IsNormalPoint (mix (G.up n) (G'.up n) α) ∧ ShiftLe (mix (G.up n) (G'.up n) α) (FZ W) ∧
    ShiftLe (G.up n) (mix (G.up n) (G'.up n) α) := by
  obtain ⟨x, hx, e⟩ := exists_mix h hG hj hG' hα
  rw [e, ← up_up j.le_succ hj G]
  exact ⟨isNormalPoint_up hj hx.isNormalPoint₂, up_le_varFiltration hj hx.isNormalPoint₂.eqv (by simpa only [one_smul] using hx.le),
    le_up hj ((O.lift_G h hG).mono h hG hx le_rfl fun _ _ => zero_le)⟩
private theorem inner_mix_mix (hα' : α' ≤ 1) (hE : Unif E₁) :
    ip (mix (G.up n) (G'.up n) α E₁) (mix (G.up n) (G'.up n) α' E₁) = (j + α * α') * wd η := by
  rw [← up_up j.le_succ hj G]
  exact inner_convex_combination_up h hG hG' hα hα' (unif_red hj hE)
private theorem mix_shift (hE : Unif (pair E₁ E₂)) :
    mix (G.up n) (G'.up n) α (fun ω => E₁ ω + p * E₂ ω) ⊞₂ G.up n E₂ = mix (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂ := by
  obtain ⟨x, hx, e⟩ := exists_mix h hG hj hG' hα
  simpa only [one_smul, e] using lift_shift h hG hj hx hE
include hq in
private theorem subGaussian₂ (hE : Unif (pair E₁ E₂)) : HasSubGaussianMoments (mix (G.up n) (G'.up n) α E₁) ∧ HasSubGaussianMoments (q.up n E₁) ∧
    HasSubGaussianMoments (mix (G.up n) (G'.up n) α E₁ ⊞₂ G.up n E₂) ∧ HasSubGaussianMoments (q.up n E₁ ⊞₂ WindowUpperEndNNReal η l • G.up n E₂) := by
  obtain ⟨x, hx, e⟩ := exists_mix h hG hj hG' hα
  have sub := subGaussian_of_lift h hG hj hx hE
  rw [one_smul, ← e] at sub
  exact ⟨sub.1, (subGaussian_of_lift h hG hj hq hE).1, sub.2, (subGaussian_of_lift h hG hj hq hE).2⟩
private theorem curve_mix_estimate (C : Finset (OnePoint (ZMod p))) (s) (hE : Unif (pair E₁ E₂))
    (hC : 2 * Real.exp (wd η) ≤ C.card * (α : ℝ)) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • lab (mix (G.up n) (G'.up n) α) (G.up n) E₁ E₂ v
    nrm (hR p C x s) ^ 2 = C.card ^ 2 * nrm (x s) ^ 2 - 2 * C.card * α * lo η l * (hi η l - lo η l) +
      (hi η l ^ 2 - lo η l ^ 2) ∧
    dist (hR p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • hR p C x s) (lab (mix (G.up n) (G'.up n) (α - (C.card : ℝ≥0)⁻¹))
      (mix (G.up n) (G'.up n) (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤ η * √(2 * wd η) / C.card := by
  rw [← up_up j.le_succ hj G, mix_up, mix_up, mix_up, label_up hj, label_up hj]
  exact hG'.curve_nrm_mix h hG (unif_red_pair hj hj hE) C hα hC s
end Mix

include hq
include hG' in
private theorem curve_cut_eq {x : UniformVariablePoint W n} (hx : x = (fOf G).up n ∨ x = G'.up n) (hE : Unif (pair E₁ E₂)) :
    let X := lab (UniformVariablePoint.mul l.toNNReal x) (UniformVariablePoint.mul l.toNNReal (G.up n)) E₁ E₂
    (∀ {Δ : Type} (Z : NameSampleSpace → Δ) (y : OnePoint (ZMod p) → W.M.F) (C : Finset (OnePoint (ZMod p))) s,
      Indep (pair E₁ E₂) Z → (∀ v ∈ C, Fix Z (y v)) →
      hR p C (fun v => X v ⊞₂ y v) s = hR p C X s ⊞₂ hR p C y s) ∧
    InInvariantPolarCone (hR p (NodesZeroTwoThree p) X (6 : ZMod p)) ∧ cut W (theta η l) (hR p (NodesZeroTwoThree p) X (6 : ZMod p)) =
      lab (q.up n) (UniformVariablePoint.mul (WindowUpperEndNNReal η l) (G.up n)) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨x', rfl, hx'⟩ : ∃ x' : UniformVariablePoint W (j + 1), x = x'.up n ∧ (x' = fOf G ∨ x' = G') :=
    hx.elim (⟨_, ·, .inl rfl⟩) (⟨_, ·, .inr rfl⟩)
  obtain ⟨S, hS, hA, lift⟩ := lift_label h hG hG' hx'
  have u := unif_red_pair hj hj hE
  have low : FunOf (pair (red p (j + 1) ∘ E₁) (red p (j + 1) ∘ E₂)) (pair E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (red p (j + 1) a.1, red p (j + 1) a.2)) e
  rw [← up_up j.le_succ hj G, mul_up _ x', mul_up l.toNNReal (G.up _), mul_up (WindowUpperEndNNReal η l), label_up hj, label_up hj]
  exact ⟨fun Z y C s hZ hy => lift.curve_box_indep h hG u C (hZ.mono low fun _ _ e => e) y hy s, curve_six h hG hq hS hA lift u⟩
private theorem meet_near_jet {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (near : ∀ L, Unif L →
      dist (meet W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ) :
    IsNormalPoint (meet W l.toNNReal (UniformVariablePoint.mul ρ (q.up n))) ∧ ∀ E, Unif E →
      dist (meet W l.toNNReal (UniformVariablePoint.mul ρ (q.up n)) E) (l.toNNReal • G'.up n E) ^ 2 ≤ l ^ 2 / ρ := by
  have eqv : Eqv (UniformVariablePoint.mul ρ q) := hq.isNormalPoint₂.eqv.smul ρ
  rw [mul_up]
  refine ⟨⟨meet_eqv (eqv.comp (balanced_red hj)) _, fun E hE => ?_⟩, fun E hE => ?_⟩ <;> rw [meet_up hj eqv _ hE]
  exacts [(O.meet_lift h hG hq hρ).isNormalPoint₂.inN _ (unif_red hj hE), near _ (unif_red hj hE)]
private theorem curve_q_near (C : Finset (OnePoint (ZMod p))) (s) (hE : Unif (pair E₁ E₂)) (hC : 3 ≤ C.card) :
    let Φ := lab (q.up n) (UniformVariablePoint.mul (WindowUpperEndNNReal η l) (G.up n)) E₁ E₂
    dist (hR p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(wd η) := by
  rw [← up_up j.le_succ hj G, mul_up, label_up hj]
  exact hq.curve_dist_label h hG (unif_red_pair hj hj hE) C hC s
end WindowStep

end AbcFoundations.JetTheory
