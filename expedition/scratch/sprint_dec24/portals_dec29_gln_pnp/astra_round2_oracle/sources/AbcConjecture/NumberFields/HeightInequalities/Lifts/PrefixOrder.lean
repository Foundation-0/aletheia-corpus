import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone AbcFoundations.JetTheory.GradedStructure

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {j : ℕ}

private theorem line_one_eq_add {m : ℕ} (E₁ E₂ : NameSampleSpace → ZMod m) : ln E₁ E₂ 1 = fun ω => E₁ ω + E₂ ω :=
  funext fun _ => by simp [ln]

private theorem line_zero_eq_base {m : ℕ} (E₁ E₂ : NameSampleSpace → ZMod m) : ln E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [ln]

private theorem uniform_indep_digit_higherDigits {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L) :
    Unif (dig p 0 ∘ L) ∧ Unif (hiD p j ∘ L) ∧ Indep (dig p 0 ∘ L) (hiD p j ∘ L) :=
  unif_pair_iff.1 (unif_bij hL (bijective_digit_hiD j))

private theorem isNormalPoint_prefix {c : ℝ≥0} {x : UniformVariablePoint W j} (hx : IsNormalPoint x) : IsNormalPoint (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := uniform_indep_digit_higherDigits hL
  · simp only [pre]
    rw [g_box, smul_comm, smul_varFiltration g e.1, hx.eqv g _ L₁]
    rfl
  · exact (N_box_var ind ((inInvariantPolarCone_variableFiltration e.1).smul c) ((cone_fix _).1.smul c _ (fix_varFiltration e.1)) (hx.eqv.fix L₁)).2
      (hx.inN _ L₁)

omit [W.IsDense] in
private theorem smul_FZ (c : ℝ≥0) : IsNormalPoint fun E : NameSampleSpace → ZMod (p ^ j) => c • FZ W E :=
  ⟨fun g E hE => by rw [smul_comm, smul_varFiltration g hE.1], fun _ hE => (inInvariantPolarCone_variableFiltration hE.1).smul c⟩

omit [W.IsDense] in
private theorem prefix_smul_FZ (c : ℝ≥0) {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L) :
    pre c (fun E : NameSampleSpace → ZMod (p ^ j) => c • FZ W E) L = c • FZ W L := by
  have split : FZ W L = FZ W (dig p 0 ∘ L) ⊞₂ FZ W (hiD p j ∘ L) :=
    (varFiltration_congr (fun _ _ e => (bijective_digit_hiD j).1 e) (funOf_comp (fun y => (dig p 0 y, hiD p j y)) L)).trans
      (varFiltration_pair (uniform_indep_digit_higherDigits hL).2.2).1
  simp only [pre]
  rw [split, smul_box]

private theorem pre_le (hBox : PrefixBox) {c : ℝ≥0} {x x' : UniformVariablePoint W j} (hx : IsNormalPoint x) (hF : ShiftLe x fun E => c • FZ W E)
    (hx' : IsNormalPoint x') (h : ShiftLe x x') : ShiftLe (pre c x) (pre c x') := by
  intro L L' hL
  have one := hBox hx hF hx' L L' hL 1
  have zero := hBox hx hF hx' L L' hL 0
  rw [line_one_eq_add, line_one_eq_add, h _ _ (unif_pair_map hL (balanced_hiD j) (balanced_hiD j))] at one
  rw [line_zero_eq_base, line_zero_eq_base] at zero
  rw [one, zero]

theorem prefixOrder_of (hPrefixBox : PrefixBox) : PrefixOrder := by
  intro p _ _ W _ j c x hx hF
  refine ⟨isNormalPoint_prefix hx, fun L L' hL => ?_, fun x' hx' h => pre_le hPrefixBox hx hF hx' h⟩
  have := pre_le hPrefixBox hx hF (smul_FZ c) hF L L' hL
  rwa [prefix_smul_FZ c (unif_pair_iff.1 hL).2.1] at this

end AbcNumberFields.E.LiftsP
