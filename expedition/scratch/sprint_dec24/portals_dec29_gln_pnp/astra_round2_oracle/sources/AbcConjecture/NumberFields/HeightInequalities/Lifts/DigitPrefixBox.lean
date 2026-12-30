import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut AbcFoundations.JetTheory.GradedStructure HCone

variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

private theorem unif_lowDigits_highDigits {L L' : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif (pair L L')) :
    Unif (pair (dig p 0 ∘ L) (dig p 0 ∘ L')) ∧ Unif (pair (hiD p j ∘ L) (hiD p j ∘ L')) ∧
      Indep (pair (dig p 0 ∘ L) (dig p 0 ∘ L')) (pair (hiD p j ∘ L) (hiD p j ∘ L')) :=
  unif_pair_iff.1 ((unif_bij hL ((bijective_digit_hiD j).prodMap (bijective_digit_hiD j))).comp
    (balanced_equiv (Equiv.prodProdProdComm _ _ _ _)))

private theorem split_pair_smul [W.IsDense] (c : ℝ≥0) {L L' : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif (pair L L'))
    {x y : W.M.F} (hx : Fix (hiD p j ∘ L) x) (hy : Fix (hiD p j ∘ L') y) :
    (c • FZ W (dig p 0 ∘ L) ⊞₂ x) ⊞₂ (c • FZ W (dig p 0 ∘ L') ⊞₂ y) =
      c • FZ W (pair (dig p 0 ∘ L) (dig p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    c • FZ W (pair (dig p 0 ∘ L) (dig p 0 ∘ L')) ⊞₂ (x ⊞₂ y) =
      (c • FZ W (pair (dig p 0 ∘ L) (dig p 0 ∘ L')) ⊞₂ x) ⊞₂ y := by
  obtain ⟨low, -, ind⟩ := unif_lowDigits_highDigits hL
  obtain ⟨e, e', ind'⟩ := unif_pair_iff.1 low
  have hx := hx.mono (funOf_fst _ (hiD p j ∘ L'))
  have hy := hy.mono (funOf_snd (hiD p j ∘ L) _)
  have sm : c • FZ W (pair (dig p 0 ∘ L) (dig p 0 ∘ L')) =
      c • FZ W (dig p 0 ∘ L) ⊞₂ c • FZ W (dig p 0 ∘ L') := by
    rw [(varFiltration_pair ind').1, smul_box]
  refine ⟨?_, (N_cancel_var ind ((inInvariantPolarCone_variableFiltration low.1).smul c) (fix_smul (fix_varFiltration low.1) c) hx hy).2⟩
  rw [sm]
  exact (N_prod_var ind ((inInvariantPolarCone_variableFiltration e.1).smul c) ((inInvariantPolarCone_variableFiltration e'.1).smul c) (sm ▸ (inInvariantPolarCone_variableFiltration low.1).smul c)
    (fix_smul ((fix_varFiltration e.1).mono (funOf_fst _ _)) c) (fix_smul ((fix_varFiltration e'.1).mono (funOf_snd _ _)) c) hx hy).2.2

private theorem higherDigits_line (s : ℤ) : ∃ κ : ZMod p × ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    hiD p j (x + (s : ZMod (p ^ (j + 1))) * y) = hiD p j x + (s : ZMod (p ^ j)) * hiD p j y + κ (dig p 0 x, dig p 0 y) := by
  obtain ⟨κ₁, h₁⟩ := hiD_add (p := p) j
  obtain ⟨κ₂, h₂⟩ := hiD_mul (p := p) j (s : ZMod (p ^ (j + 1)))
  refine ⟨fun a => κ₁ a.1 (dig p 0 (s : ZMod (p ^ (j + 1))) * a.2) + κ₂ a.2, fun x y => ?_⟩
  rw [h₁, h₂, digit_zero_mul, red_eq_cast (Nat.le_succ j), map_intCast]
  ring

private theorem FZ_lowestDigit_line (A₁ A₂ : NameSampleSpace → ZMod (p ^ (j + 1))) (s : ℤ) :
    FZ W (pair (dig p 0 ∘ ln A₁ A₂ s) (dig p 0 ∘ A₂)) = FZ W (pair (dig p 0 ∘ A₁) (dig p 0 ∘ A₂)) := by
  refine varFiltration_congr (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [pair, ln, Prod.mk.injEq, Function.comp, digit_zero_add, digit_zero_mul] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨by simpa [e.2] using e.1, e.2⟩

theorem prefixBox : PrefixBox := by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL := uniform_pair_linearForm_right hA s
  obtain ⟨-, highL, -⟩ := unif_lowDigits_highDigits hL
  obtain ⟨uL, u₂, -⟩ := unif_pair_iff.1 highL
  obtain ⟨low, high, ind⟩ := unif_lowDigits_highDigits hA
  obtain ⟨-, uA₂, -⟩ := unif_pair_iff.1 high
  obtain ⟨s₁, s₂⟩ := split_pair_smul c hL (hx.eqv.fix uL) (hx'.eqv.fix u₂)
  obtain ⟨κ, hκ⟩ := higherDigits_line (p := p) (j := j) s
  set Zl := pair (dig p 0 ∘ A₁) (dig p 0 ∘ A₂)
  set H := ln (hiD p j ∘ A₁) (hiD p j ∘ A₂) s
  have uH : Unif H := (unif_pair_iff.1 (uniform_pair_linearForm_right high s)).1
  have fH : FunOf H (pair (hiD p j ∘ A₁) (hiD p j ∘ A₂)) := funOf_linearForm (funOf_fst _ _) (funOf_snd _ _) s
  have eH : hiD p j ∘ ln A₁ A₂ s = fun ω => H ω + κ (Zl ω) := funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry : c • FZ W Zl ⊞₂ x (fun ω => H ω + κ (Zl ω)) = c • FZ W Zl ⊞₂ x H := by
    rw [box_comm, shift_box_eq hx.eqv hxF uH (ind.symm.mono fH fun _ _ e => e) κ, box_comm]
  show (c • FZ W (dig p 0 ∘ ln A₁ A₂ s) ⊞₂ x (hiD p j ∘ ln A₁ A₂ s)) ⊞₂
      (c • FZ W (dig p 0 ∘ A₂) ⊞₂ x' (hiD p j ∘ A₂)) = _
  rw [s₁, s₂, FZ_lowestDigit_line, eH, carry]
  exact (N_cancel_var ind ((inInvariantPolarCone_variableFiltration low.1).smul c) (fix_smul (fix_varFiltration low.1) c) ((hx.eqv.fix uH).mono fH)
    ((hx'.eqv.fix uA₂).mono (funOf_snd _ _))).2.symm

end AbcNumberFields.E.LiftsP
