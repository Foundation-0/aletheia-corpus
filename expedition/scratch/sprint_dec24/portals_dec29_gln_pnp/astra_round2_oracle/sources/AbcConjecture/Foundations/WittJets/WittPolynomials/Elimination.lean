module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.WronskianStep
import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination.FrobeniusSubrings
import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination.LastNonzeroPower

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep dep' : ι → ℕ} {K : Type} [Field K]

variable (p K dep dep') in
def frTo : O K dep' →ₐ[K] O K dep := ev K dep' (Pt.frob (fun l => dep l - dep' l) (uni p dep K))

variable (p K dep) in
def bar : MvPolynomial ι K →ₐ[K] O K dep := aeval fun l => (uni p dep K l).coeff 0 ^ p ^ (dep l - 1)

theorem D_mem_derivativeIdeal {c : ℝ} {Q R : O K dep} (h : R ∈ DerivativeIdeal₂ p c Q) (I : Mon dep) : D p K I R ∈ DerivativeIdeal₂ p (c + deg p 1 I) Q :=
  Elimination.D_mem_of_mem h I

theorem DI_le_DI_add_of_mem {c c' : ℝ} {Q R : O K dep} (h : R ∈ DerivativeIdeal₂ p c Q) : DerivativeIdeal₂ p c' R ≤ DerivativeIdeal₂ p (c + c') Q := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨I, hI, rfl⟩
  exact Elimination.DI_le_DI_of_le (by linarith) Q (D_mem_derivativeIdeal h I)

omit [Fintype ι] [DecidableEq ι] in
private theorem frTo_X [CharP K p] (h : ∀ l, dep' l ≤ dep l) (v : Var dep') :
    frTo p dep dep' K (X v) = X (Elimination.incl h v) ^ p ^ (dep v.1.1 - dep' v.1.1) := by
  rw [frTo, ev_X, Pt.frob, WittVector.iterate_frobenius_coeff, ← Elimination.uni_coeff (p := p) (Elimination.incl h v)]
  rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem bar_X (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    bar p dep K (X l) = X (Elimination.bot h0 l) ^ p ^ (dep l - 1) := by
  rw [bar, aeval_X, ← Elimination.uni_coeff (p := p) (Elimination.bot h0 l)]
  rfl

theorem frTo_mem_derivativeIdeal [CharP K p] (h : ∀ l, dep' l ≤ dep l) {c : ℝ} {Q R : O K dep'} (hR : R ∈ DerivativeIdeal₂ p c Q) :
    frTo p dep dep' K R ∈ DerivativeIdeal₂ p c (frTo p dep dep' K Q) :=
  Elimination.map_mem_derivativeIdeal (frTo_X h) hR

theorem frTo_bar [CharP K p] (h : ∀ l, dep' l ≤ dep l) (h0 : ∀ l, 1 ≤ dep' l) (f : MvPolynomial ι K) :
    frTo p dep dep' K (bar p dep' K f) = bar p dep K f := by
  have : (frTo p dep dep' K).comp (bar p dep' K) = bar p dep K := by
    refine algHom_ext fun l => ?_
    have he : dep l - dep' l + (dep' l - 1) = dep l - 1 := by
      have := h l
      have := h0 l
      omega
    rw [AlgHom.comp_apply, bar_X h0, map_pow, frTo_X h, bar_X fun l => (h0 l).trans (h l), ← pow_mul, ← pow_add]
    exact congrArg (fun k => X _ ^ p ^ k) he
  exact DFunLike.congr_fun this f

theorem bar_mem_dEq (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    bar p dep K f ∈ dEq p dep K 1 δ := by
  refine mem_dEq.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Elimination.exists_of_mem_support (bar_X h0) hb
  rw [Elimination.deg_up_bot h0]
  exact congrArg Nat.cast (hf (mem_support_iff.1 ha))

theorem elim_beta [CharP K p] [Infinite K] {y : Var dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : O K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ dEq p dep K 1 γ) (hs : Q ∈ supported K {u : Var dep | u ≠ y}) :
    ∃ (Q' : O K (Function.update dep y.1.1 y.1.2)) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ dEq p _ K 1 γ' ∧ γ' ≤ γ ∧
      frTo p dep _ K Q' ∈ DerivativeIdeal₂ p 1 Q := by
  obtain ⟨R, γ', hR, hRγ, hγ', hRQ, hRs, hR0⟩ := Elimination.exists_last_pow hy hQ hγ hs
  have hle : ∀ l, Function.update dep y.1.1 y.1.2 l ≤ dep l := fun l => by
    by_cases hl : l = y.1.1
    · rw [hl, Function.update_self]; omega
    · rw [Function.update_of_ne hl]
  obtain ⟨Q', hQ', hQR⟩ := Elimination.exists_map_eq (frTo_X hle) hRγ
    (fun b hb w hw => by
      have hw2 := w.2
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self] at hw
        rw [hl] at hw2
        obtain rfl : w = y := Subtype.ext (Prod.ext hl (by omega))
        exact Elimination.mem_supported_ne.1 hRs b hb
      · rw [Function.update_of_ne hl] at hw
        omega)
    (fun b hb w => by
      by_cases hl : w.1.1 = y.1.1
      · rw [hl, Function.update_self, ← hy, Nat.add_sub_cancel_left, pow_one]
        exact Elimination.dvd_of_pderiv_eq_zero (hR0 w hl) hb
      · rw [Function.update_of_ne hl, Nat.sub_self, pow_zero]
        exact one_dvd _)
  refine ⟨Q', γ', ?_, hQ', hγ', hQR ▸ hRQ⟩
  rintro rfl
  exact hR (by rw [← hQR, map_zero])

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

theorem exists_elim (S N₁ : ℕ) : ∃ κ : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : O K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ dEq p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ bar p dep K h ∈ DerivativeIdeal₂ p (2 * S) Q := by
  induction S generalizing N₁ with
  | zero =>
    refine ⟨N₁, fun p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hδγ, rfl⟩ := exists_bar_eq h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (hδγ.trans_le hN), Elimination.self_mem (by positivity) _⟩
  | succ S ih =>
    obtain ⟨κ, hκ⟩ := ih ((N₁ + 1) * N₁)
    refine ⟨max N₁ κ, fun p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN => ?_⟩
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

theorem mem_span_cofactor_degree_le_of_mem_DI {c γ δ : ℝ} {Q R : O K dep} (hQ : Q ∈ dEq p dep K 1 γ) (hR : R ∈ dEq p dep K 1 δ)
    (h : R ∈ DerivativeIdeal₂ p c Q) :
    R ∈ Submodule.span K {x | ∃ I : Mon dep, deg p 1 I ≤ c ∧ ∃ A ∈ weightedDegreeLE p dep K 1 δ, x = D p K I Q * A} := by
  have hc := Elimination.comp_mem_span (δ := δ) hQ h 1
  rwa [mul_one, Elimination.comp_self hR] at hc

end AbcFoundations.WittJets.WittPolynomials
