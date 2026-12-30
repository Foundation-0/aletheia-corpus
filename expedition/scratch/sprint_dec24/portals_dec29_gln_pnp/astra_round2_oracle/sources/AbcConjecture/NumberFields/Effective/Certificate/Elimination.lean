import AbcConjecture.NumberFields.Effective.Certificate.Statement
import AbcConjecture.NumberFields.Effective.Certificate.Computability

noncomputable section
namespace AbcNumberFields.E.Cert.CertificateElimination
open MvPolynomial AbcFoundations.WittJets.WittPolynomials AbcNumberFields.E.Cert

section copies
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem bar_X (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    bar p dep K (X l) = X (Elimination.bot h0 l) ^ p ^ (dep l - 1) := by
  rw [bar, aeval_X, ← Elimination.uni_coeff (p := p) (Elimination.bot h0 l)]
  rfl

omit [DecidableEq ι] in
private theorem exists_bar_eq (h1 : ∀ l, dep l = 1) {Q : O K dep} {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ dEq p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ bar p dep K h = Q := by
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := Elimination.exists_preimage (bar_X (p := p) h0) (R := Q) fun b _ =>
    Elimination.exists_up (fun l l' hl => congrArg (fun w : Var dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have hne : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have hdeg : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← Elimination.deg_up_bot (p := p) h0]
    exact mem_dEq.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 hne
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, hne, fun b hb => ?_, hdeg a ha, hh⟩
  exact_mod_cast (hdeg b (mem_support_iff.2 hb)).trans (hdeg a ha).symm

private theorem elim_step [CharP K p] [Infinite K] {l : ι} (hl : 2 ≤ dep l) {Q : O K dep} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ dEq p dep K 1 γ) (hN : γ ≤ N₁) (hp : N₁ < p) :
    ∃ (Q' : O K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ dEq p _ K 1 γ' ∧
      γ' ≤ ((N₁ + 1) * N₁ : ℕ) ∧ frTo p dep _ K Q' ∈ DerivativeIdeal₂ p 2 Q := by
  let y : Var dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, hγ₁, hle₁, hD₁, hs₁⟩ := elim_alpha hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := elim_beta hy hy0 hQ₁ hγ₁ hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := Elimination.nonneg_of_dEq hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact DI_le_DI_add_of_mem hD₁ hD'

end copies

theorem elimOf : ElimOf := by
  unfold ElimOf
  intro S
  induction S with
  | zero =>
    intro N₁
    show ElimAt 0 N₁ N₁
    intro p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hδγ, rfl⟩ := exists_bar_eq h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (hδγ.trans_le hN), Elimination.self_mem (by positivity) _⟩
  | succ S ih =>
    intro N₁
    rw [iteratedEliminationBound_succ]
    have hκ := ih (gE N₁)
    intro p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hδγ, rfl⟩ := exists_bar_eq h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (hδγ.trans_le hN)), Elimination.self_mem (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hl2 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := elim_step hl2 hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h0', hS'⟩ := Elimination.update_pred h0 hl2 hS
    obtain ⟨h, δ, hh, hδ, hδκ, hb⟩ := hκ p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h0' hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right hδκ, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← frTo_bar hle h0' h, h2]
    exact DI_le_DI_add_of_mem hD (frTo_mem_derivativeIdeal hle hb)

theorem certOf : CertificateOfElimination₂ := by
  intro s m l κ hm hκ p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := exists_isobaric_mem_polynomialClass hP hP0
  have hγN : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_dLe.1 (polynomialClass_le_weightedDegreeLE h1) a ha
    rw [mem_dEq.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, hh0, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (constDepth 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ hγN
  refine ⟨h, δ, hh0, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (mem_span_cofactor_degree_le_of_mem_DI hγ (bar_mem_dEq (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := D_mem_polynomialClass_succ h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end AbcNumberFields.E.Cert.CertificateElimination
