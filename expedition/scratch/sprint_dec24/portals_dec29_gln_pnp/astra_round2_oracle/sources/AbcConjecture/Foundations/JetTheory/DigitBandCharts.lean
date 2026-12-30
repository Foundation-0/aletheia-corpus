module

public import AbcConjecture.Foundations.JetTheory.DigitChart.Defs
import AbcConjecture.Foundations.JetTheory.DigitChart.DigitModel
import AbcConjecture.Foundations.JetTheory.DigitChart.DigitUpperBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p}

variable [W.IsDense] {D : Digits W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
theorem residueRay_frame_invariant {n : ℕ} {E : σ → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : XiV W n (fun α => lin (g α) E) = XiV W n E ∧
      XiV W n E = finsetBoxSum (Finset.range n) fun i => FZ W fun ω α => red p i (E α ω) :=
  ⟨(sameLow_lin E hg).xiV hE, residueRay_eq_finsetBox hE⟩
theorem exists_residueRay_opposite {n : ℕ} {E : σ → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω) {B : Blk}
    (hB : B.GeneratesBlock fun ω α => E α ω) : ∃ Ξ', Fil.Opp (XiV W n E) Ξ' ∧ (InInvariantPolarCone (XiV W n E) ∧ B.LivesOnBlock (XiV W n E)) ∧
      (InInvariantPolarCone Ξ' ∧ B.LivesOnBlock Ξ') ∧ (∀ y, B.Off W y → Fil.Keeps (XiV W n E) Ξ' y) ∧
      ∀ i < n, ∀ y, Fix (fun ω α => dig p i (E α ω)) y → Fil.Keeps (XiV W n E) Ξ' y :=
  exists_residueRay_opposite_highDigits hE hB
theorem chart {n : ℕ} {E : σ → NameSampleSpace → ZMod (p ^ (n + 1))} (hE : Unif fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0) (hγ : ∀ α i, IsBoundedBorelProfile p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, Fix (lin (g α) E) (x α))
    (h : ∀ α, Near (ResidueFiltrationSum W (n + 1) (lin (g α) E)) (x α) (digitSum D (n + 1) (γ α) (lin (g α) E))) (hp : 3 ≤ p) :
    Near (XiV W (n + 1) E) (finsetBoxSum Finset.univ x) (finsetBoxSum Finset.univ fun α =>
      finsetBoxSum (Finset.range (n + 1)) fun i => D.band (γ α i) (digitOfLinearForm i (g α) E)) := by
  have e : ∀ α, (finsetBoxSum (Finset.range (n + 1)) fun i => D.band (γ α i) (digitOfLinearForm i (g α) E)) =
      digitSum D (n + 1) (γ α) (flatLin (g α) E) :=
    fun α => finsetBoxSum_congr₃ fun i hi => by rw [digit_comp_flatLin _ _ (Finset.mem_range.1 hi)]
  simpa only [e] using chart_flatLin hE hg hγ hx h hp
theorem near_sub {n : ℕ} {E : σ → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : Fix (fun ω β => E (i β) ω) x) (hy : Fix (fun ω β => E (i β) ω) y) :
    Near (XiV W n E) x y ↔ Near (XiV W n (E ∘ i)) x y := by
  rw [Near, Near, dRay_sub hE i hx hy]
theorem digit_label_curve_norm_le_and_shape (h : Par p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : IsBoundedBorelProfile p γ) {q y : UniformVariablePoint W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (nq : ∀ L, Unif L → Near (ResidueFiltrationSum W (j + 1) L) (q L) (dg D η l j ϱ γ L))
    (ny : ∀ L, Unif L → Near (ResidueFiltrationSum W (j + 1) L) (y L) (dg D η l j ϱ 0 L)) {E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))}
    (hE : Unif (pair E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    nrm (hR p C (lab q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * wd η) + ∫ μ, (curve_formula_nrm C).choose μ (γ μ) ∂logMeasure₂ p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * wd η) + ∫ μ, (curve_formula_nrm C).choose μ (γ μ) ∂logMeasure₂ p ≤
        nrm (hR p C (lab q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      Near (XiV W (j + 1) ![E₁, E₂]) (hR p C (lab q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • DigitModelSum D η l j E₁ E₂ ⊞₂ digitModelCurve D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, InInvariantPolarCone (hR p C (lab q y E₁ E₂) s ⊞₂ t • XiV W (j + 1) ![E₁, E₂])) :=
  digit_label_curve_norm_le_and_near hE h hγ hq hy nq ny C s
theorem Good.meet_smul_eq (h : Par p η l) {j : ℕ} {G : UniformVariablePoint W j} (hG : Good D η l j G) {c ϱ : ℝ≥0} (hϱ : c ≤ ϱ)
    {E : NameSampleSpace → ZMod (p ^ j)} (hE : Unif E) : meet W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', h₂, ind⟩ := exists_indep (ZMod (p ^ j)) hE.1
  have hE' : Unif (pair E E') := unif_pair_iff.2 ⟨hE, h₂, ind.symm⟩
  obtain ⟨hL, indL⟩ := ind.symm.shear hE fun a => Equiv.addRight a
  change Unif fun ω => E ω + E' ω at hL
  change Indep (fun ω => E ω + E' ω) E' at indL
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.isNormalPoint₂.eqv g E hE]
  have fix := fun L hL => hG.isNormalPoint₂.eqv.fix (E := L) hL
  rw [meet_eq eqv c hE']
  obtain ⟨mem, sq, -, -, close⟩ := proj_cone (cone_fix E).1 (cone_fix E).2 (ϱ • G E' ⊞₂ c • FZ W fun ω => E ω + E' ω)
  have upper : nrm (prZ E (ϱ • G E' ⊞₂ c • FZ W fun ω => E ω + E' ω)) ^ 2 ≤
      nrm (c • G E) * nrm (prZ E (ϱ • G E' ⊞₂ c • FZ W fun ω => E ω + E' ω)) := by
    refine sq.symm.trans_le ?_
    cases j with
    | succ n =>
      have := hG.inner_FZ_add_box_le_norm_mul hE' h hϱ mem
      rwa [box_comm (c • _)] at this
    | zero =>
      have zero : ∀ L, Unif L → G L = 0 := fun L hL => nrm_eq_zero.1 (by simpa using hG.nrm_sq h hL)
      have zero' : FZ W (fun ω => E ω + E' ω) = 0 := by rw [← digitSum_one (D := D) hL]; exact finsetBoxSum_empty₃ _
      rw [zero E' h₂, zero E hE, zero', HCone.smul_zero, HCone.smul_zero, box_zero, coneInner_zero_left, nrm_zero, zero_mul]
  have lower : nrm (c • G E) ^ 2 ≤ ip (ϱ • G E' ⊞₂ c • FZ W fun ω => E ω + E' ω) (c • G E) := by
    have nC : IsNormalPoint (LevelPoint₆ D η l j) := isNormalPoint_digitSum fun _ => (IsBoundedBorelProfile.const 1).sub (isBoundedBorelProfile_windowIndicator (p := p) η l).1
    have fC := (cone_fix _).1.smul c _ (nC.eqv.fix hL)
    have flat : c • G (fun ω => E ω + E' ω) ⊞₂ ϱ • G E' = c • G E ⊞₂ ϱ • G E' := by
      rw [← add_tsub_cancel_of_le hϱ, ← box_smul_smul, ← box_smul_smul, ← smul_box, ← smul_box, hG.flat E E' hE']
    rw [← (hG.compl h hL).1, smul_box, (N_cancel_var indL.symm ((hG.isNormalPoint₂.inN _ h₂).smul ϱ)
      ((cone_fix _).1.smul ϱ _ (fix _ h₂)) ((cone_fix _).1.smul c _ (fix _ hL)) fC).2, box_comm (ϱ • _), flat, coneInner_comm]
    have pos : ∀ u, InPlus u → 0 ≤ ip (c • G E) u := fun u hu => by
      rw [coneInner_smul_left]
      exact mul_nonneg c.2 (inner_nonneg_of_le_self hG.isNormalPoint₂ hG.flat hE hu)
    have e₁ := coneInner_box_superadditive (c • G E) (c • G E ⊞₂ ϱ • G E') (c • LevelPoint₆ D η l j fun ω => E ω + E' ω)
    have e₂ := coneInner_box_superadditive (c • G E) (c • G E) (ϱ • G E')
    rw [coneInner_self] at e₂
    linarith [pos _ (fC.inPlus hL.1), pos _ (((cone_fix _).1.smul ϱ _ (fix _ h₂)).inPlus h₂.1)]
  have := close _ ((cone_fix E).1.smul c _ (fix E hE))
  rw [prZ] at upper ⊢
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (nrm (c • G E) - nrm (proj {y | Fix E y} (ϱ • G E' ⊞₂ c • FZ W fun ω => E ω + E' ω)))]
theorem Good.proj_up_box (h : Par p η l) {j : ℕ} {G : UniformVariablePoint W j} (hG : Good D η l j G) {c ϱ : ℝ≥0} (hϱ : c ≤ ϱ)
    {E : NameSampleSpace → ZMod (p ^ (j + 1))} {E' : NameSampleSpace → ZMod (p ^ j)} (hE : Unif (pair E E')) :
    prZ E (c • FZ W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • fOf G E := by
  obtain ⟨h₁, h₂, h₁₂⟩ := unif_pair_iff.1 hE
  have split : Unif (pair (dig p 0 ∘ E) (hiD p j ∘ E)) :=
    h₁.comp (balanced_equiv (Equiv.ofBijective _ (bijective_digit_hiD j)))
  obtain ⟨u₀, u₁, ind⟩ := unif_pair_iff.1 split
  have back : FunOf E (pair (dig p 0 ∘ E) (hiD p j ∘ E)) := fun _ _ e => (bijective_digit_hiD j).1 e
  have forth : FunOf (pair (dig p 0 ∘ E) (hiD p j ∘ E)) E := fun _ _ e => by simp [e]
  have ind₀ : Indep (dig p 0 ∘ E) (pair E' (hiD p j ∘ E)) :=
    ((h₁₂.symm.mono (fun _ _ e => e) forth).assoc ind).2
  have ind₁ : Indep (hiD p j ∘ E) E' := h₁₂.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hL := (ind₁.shear u₁ fun a => Equiv.addRight a).1
  change Unif fun ω => (hiD p j ∘ E) ω + E' ω at hL
  have low : FunOf (fun ω => (hiD p j ∘ E) ω + E' ω) (pair E' (hiD p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have eF : FZ W (fun ω => E ω + up p j (E' ω)) = FZ W (dig p 0 ∘ E) ⊞₂ FZ W fun ω => (hiD p j ∘ E) ω + E' ω := by
    rw [← (varFiltration_pair (ind₀.mono (fun _ _ e => e) low)).1]
    refine varFiltration_congr (fun ω ω' e => (bijective_digit_hiD j).1 ?_) fun ω ω' e => ?_
    · simp only [hiD_add_up]
      exact e
    · have := congrArg (fun a => (dig p 0 a, hiD p j a)) e
      simp only [hiD_add_up] at this
      exact this
  have n₀ := (inInvariantPolarCone_variableFiltration (W := W) u₀.1).smul c
  have f₀ := (cone_fix _).1.smul c _ (fix_varFiltration (W := W) u₀.1)
  have fL := (cone_fix _).1.smul c _ ((fix_varFiltration (W := W) hL.1).mono low)
  have fG := (cone_fix (pair E' (hiD p j ∘ E))).1.smul ϱ _ ((hG.isNormalPoint₂.eqv.fix h₂).mono fun _ _ => congrArg Prod.fst)
  have eqv : Eqv fun E => ϱ • G E := fun g E hE => by rw [smul_comm, hG.isNormalPoint₂.eqv g E hE]
  rw [eF, smul_box, ← (N_cancel_var ind₀ n₀ f₀ fL fG).2, proj_congr_of_funOf back forth,
    proj_pair_box_left ind₀ (fun _ _ => congrArg Prod.snd) n₀ f₀ ((cone_fix _).1.box _ fL _ fG), box_comm _ (ϱ • _),
    ← meet_eq eqv c (unif_pair_iff.2 ⟨u₁, h₂, ind₁⟩), hG.meet_smul_eq h hϱ u₁, fOf, smul_box]

end AbcFoundations.JetTheory
