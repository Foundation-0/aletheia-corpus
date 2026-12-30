module

public import AbcConjecture.Foundations.JetTheory.WindowStep.HighDigits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.WindowStep
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {i j n : ℕ}

def redHom (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) := AddMonoidHom.mk' (red p j) (red_add h)
theorem redHom_surjective (h : j ≤ n) : Function.Surjective (redHom (p := p) h) := fun y =>
  (ZMod.castHom_surjective (pow_dvd_pow p h) y).imp fun x hx => (red_eq_cast h x).trans hx
theorem redHom_eq_zero (h : j ≤ n) (x : ZMod (p ^ n)) : redHom h x = 0 ↔ (p : ZMod (p ^ n)) ^ j ∣ x := by
  rw [← map_zero (redHom h), ← sub_zero x, ← red_eq_iff h, sub_zero]
  rfl
theorem red_natCast (h : j ≤ n) (m : ℕ) : red p j (m : ZMod (p ^ n)) = m := by rw [red_eq_cast h, map_natCast]

variable {E E' : NameSampleSpace → ZMod (p ^ n)}
theorem unif_red (h : j ≤ n) (hE : Unif E) : Unif (red p j ∘ E) := hE.comp (balanced_red h)
theorem unif_red_pair (h : i ≤ n) (h' : j ≤ n) (hE : Unif (pair E E')) : Unif (pair (red p i ∘ E) (red p j ∘ E')) :=
  unif_pair_iff.2 ⟨unif_red h hE.fst, unif_red h' hE.snd,
    hE.indep.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem red_comp_add (h : j ≤ n) (E E' : NameSampleSpace → ZMod (p ^ n)) :
    (red p j ∘ fun ω => E ω + E' ω) = fun ω => (red p j ∘ E) ω + (red p j ∘ E') ω := funext fun _ => red_add h _ _
theorem red_comp_shift (h : j ≤ n) (E E' : NameSampleSpace → ZMod (p ^ n)) :
    (red p j ∘ fun ω => E ω + (p : ZMod (p ^ n)) * E' ω) =
      fun ω => (red p j ∘ E) ω + (p : ZMod (p ^ j)) * (red p j ∘ E') ω :=
  funext fun _ => by simp only [Function.comp_apply, red_add h, red_mul h, red_natCast h]

variable {x y : UniformVariablePoint W j}
theorem up_up (h : i ≤ j) (h' : j ≤ n) (x : UniformVariablePoint W i) : (x.up j).up n = x.up n :=
  funext fun _ => congrArg x (funext fun _ => red_red h h' _)
theorem up_mod (h : j ≤ n) (x : UniformVariablePoint W j) (e : ∀ ω, (p : ZMod (p ^ n)) ^ j ∣ E ω - E' ω) : x.up n E = x.up n E' :=
  congrArg x (funext fun ω => (red_eq_iff h _ _).2 (e ω))
theorem isNormalPoint_up (h : j ≤ n) (hx : IsNormalPoint x) : IsNormalPoint (x.up n) :=
  ⟨hx.eqv.comp (balanced_red h), fun _ hE => hx.inN _ (unif_red h hE)⟩
theorem le_up (h : j ≤ n) (le : ShiftLe x y) : ShiftLe (x.up n) (y.up n) := fun E E' hE => by
  rw [UniformVariablePoint.up, red_comp_add h]
  exact le _ _ (unif_red_pair h h hE)
theorem unit_up (h : j ≤ n) (hx : ∀ (β : (ZMod (p ^ j))ˣ) E, Unif E → x (fun ω => β * E ω) = x E)
    (β : (ZMod (p ^ n))ˣ) (hE : Unif E) : x.up n (fun ω => β * E ω) = x.up n E := by
  obtain ⟨β', hβ⟩ := isUnit_red h β.isUnit
  simpa only [UniformVariablePoint.up, Function.comp_def, red_mul h, hβ] using hx β' _ (unif_red h hE)
theorem shift_up (h : j ≤ n)
    (hx : ∀ L L', Unif (pair L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L') (hE : Unif (pair E E')) :
    x.up n (fun ω => E ω + p * E' ω) ⊞₂ y.up n E' = x.up n E ⊞₂ y.up n E' := by
  rw [UniformVariablePoint.up, red_comp_shift h]
  exact hx _ _ (unif_red_pair h h hE)
theorem label_up (h : j ≤ n) (x y : UniformVariablePoint W j) (E₁ E₂ : NameSampleSpace → ZMod (p ^ n)) :
    lab (x.up n) (y.up n) E₁ E₂ = lab x y (red p j ∘ E₁) (red p j ∘ E₂) := funext fun s => by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe s =>
    refine congrArg (x · ⊞₂ _) (funext fun ω => ?_)
    simp only [planeLine, Function.comp_apply, red_add h, red_mul h, red_natCast h]

variable [W.IsDense]
theorem le_F_up (h : j ≤ n) (hx : Eqv x) {ϱ : ℝ≥0} (le : ShiftLe x fun E => ϱ • FZ W E) :
    ShiftLe (x.up n) fun E => ϱ • FZ W E := fun E E' hE => by
  rw [UniformVariablePoint.up, red_comp_add h]
  exact shift_box_eq hx le (unif_red h hE.fst) (hE.indep.mono (fun _ _ => congrArg _) fun _ _ e => e) (red p j)
theorem up_le_varFiltration (h : j ≤ n) (hx : Eqv x) (le : ShiftLe x (FZ W)) : ShiftLe (x.up n) (FZ W) := by
  simpa only [one_smul] using le_F_up h hx (ϱ := 1) (by simpa only [one_smul] using le)
theorem meet_up (h : j ≤ n) (hy : Eqv y) (c : ℝ≥0) (hE : Unif E) :
    meet W c (y.up n) E = meet W c y (red p j ∘ E) :=
  meet_comp (redHom_surjective h) hy c hE
theorem proj_shift_up {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G) (hn : j + 1 ≤ n)
    {c ϱ : ℝ≥0} (hϱ : c ≤ ϱ) (hE : Unif (pair E E')) :
    prZ E (c • FZ W (fun ω => E ω + p * E' ω) ⊞₂ ϱ • G.up n E') = c • (fOf G).up n E := by
  have hj := j.le_succ.trans hn
  have u := unif_red_pair hn hj hE
  have maps : ∀ x, redHom hj x = 0 → redHom hn (AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x) = 0 := fun x hx => by
    rw [redHom_eq_zero] at hx ⊢
    rw [pow_succ']
    exact mul_dvd_mul_left _ hx
  have onto : ∀ y, redHom hn y = 0 → ∃ x, redHom hj x = 0 ∧ AddMonoidHom.mulLeft (p : ZMod (p ^ n)) x = y :=
    fun y hy => by
      obtain ⟨t, rfl⟩ := (redHom_eq_zero hn y).1 hy
      exact ⟨p ^ j * t, (redHom_eq_zero hj _).2 (dvd_mul_right _ _), by rw [pow_succ', mul_assoc]; rfl⟩
  have fix : Fix (redHom hj ∘ E') (ϱ • G.up n E') := (cone_fix _).1.smul ϱ _ (hG.isNormalPoint₂.eqv.fix u.snd)
  have low : (fun ω => redHom hn (E ω + AddMonoidHom.mulLeft (p : ZMod (p ^ n)) (E' ω))) =
      fun ω => (red p (j + 1) ∘ E) ω + up p j ((red p j ∘ E') ω) := funext fun ω => by
    rw [Function.comp_apply, Function.comp_apply, ← red_red j.le_succ hn, up_red]
    exact congrFun (red_comp_shift hn E E') ω
  have drop := proj_varFiltration_comp (redHom_surjective hn) (redHom_surjective hj) maps onto hE c fix
  rw [low] at drop
  exact drop.trans (hG.proj_up_box h hϱ u)

end AbcFoundations.JetTheory.WindowStep
