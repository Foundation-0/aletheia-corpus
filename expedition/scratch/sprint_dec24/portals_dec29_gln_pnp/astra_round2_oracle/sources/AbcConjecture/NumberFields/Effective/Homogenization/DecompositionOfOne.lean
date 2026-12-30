import AbcConjecture.NumberFields.Effective.Homogenization.StatementLaws

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

section generic
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

private theorem mem_dLe_of_le {Q : O K dep} {γ γ' : ℝ} (h : Q ∈ weightedDegreeLE p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ weightedDegreeLE p dep K 1 γ' :=
  mem_dLe.2 fun a ha => (mem_dLe.1 h a ha).trans hγ

private theorem one_mem_dLe_zero : (1 : O K dep) ∈ weightedDegreeLE p dep K 1 0 := by
  simpa using dLe_pow (p := p) (ω := 1) (γ := 0) (Q := (0 : O K dep)) (zero_mem _) 0

private theorem exists_add_pow_eq {S T C V : O K dep} (hS : S ∈ weightedDegreeLE p dep K 1 1) (hT : T ∈ weightedDegreeLE p dep K 1 1)
    (hC : C ∈ weightedDegreeLE p dep K 1 1) (hV : V ∈ weightedDegreeLE p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : O K dep, α ∈ weightedDegreeLE p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ weightedDegreeLE p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ weightedDegreeLE p dep K 1 2 := mem_dLe_of_le (dLe_mul hS hT) (by norm_num)
  have hCV : C * V ∈ weightedDegreeLE p dep K 1 2 := mem_dLe_of_le (dLe_mul hC hV) (by norm_num)
  have hx : S * T + C * V ∈ weightedDegreeLE p dep K 1 2 := Submodule.add_mem _ hST hCV
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, mem_dLe_of_le (dLe_pow hx G) (by push_cast; linarith), zero_mem _, by simp⟩
  | succ a iha =>
    intro G
    induction G with
    | zero =>
      refine ⟨0, (S * T + C * V) ^ (a + 1), zero_mem _,
        mem_dLe_of_le (dLe_pow hx (a + 1)) (by push_cast; linarith), by simp⟩
    | succ G ihg =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, hβ₂, e₂⟩ := ihg
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂, ?_, ?_, ?_⟩
      · refine Submodule.add_mem _ (mem_dLe_of_le (dLe_mul hS hα₁) ?_) (mem_dLe_of_le (dLe_mul hCV hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (mem_dLe_of_le (dLe_mul hST hβ₁) ?_) (mem_dLe_of_le (dLe_mul hC hβ₂) ?_) <;>
          push_cast <;> linarith
      · have h₁ : a + (G + 1) = a + G + 1 := by omega
        have h₂ : a + 1 + G = a + G + 1 := by omega
        have h₃ : a + 1 + (G + 1) = a + G + 1 + 1 := by omega
        rw [h₁] at e₁
        rw [h₂] at e₂
        rw [h₃]
        linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem exists_one_add_pow_eq {B : O K dep} (hB : B ∈ weightedDegreeLE p dep K 1 2) (N : ℕ) :
    ∃ γ : O K dep, γ ∈ weightedDegreeLE p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ weightedDegreeLE p dep K 1 2 :=
    Submodule.add_mem _ (mem_dLe_of_le one_mem_dLe_zero (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (mem_dLe_of_le hγ (by push_cast; linarith))
      (mem_dLe_of_le (dLe_pow h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem exists_one_eq {S T C V B : O K dep} (hS : S ∈ weightedDegreeLE p dep K 1 1) (hT : T ∈ weightedDegreeLE p dep K 1 1)
    (hC : C ∈ weightedDegreeLE p dep K 1 1) (hV : V ∈ weightedDegreeLE p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : O K dep, α ∈ weightedDegreeLE p dep K 1 (2 * ((a : ℝ) + G)) ∧ β ∈ weightedDegreeLE p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ weightedDegreeLE p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ weightedDegreeLE p dep K 1 2 :=
    Submodule.add_mem _ (mem_dLe_of_le (dLe_mul hS hT) (by norm_num)) (mem_dLe_of_le (dLe_mul hC hV) (by norm_num))
  have hB' : B ∈ weightedDegreeLE p dep K 1 2 := by
    rw [hB]
    exact Submodule.sub_mem _ hx (mem_dLe_of_le one_mem_dLe_zero (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := exists_add_pow_eq hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := exists_one_add_pow_eq hB' (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (mem_dLe_of_le hγ (by push_cast; linarith)), ?_⟩
  have e₃ : S * T + C * V = 1 + B := by rw [hB]; ring
  rw [e₃] at e₁
  linear_combination e₁ - e₂

private theorem X_pow_mem_dLe_one (v : Var dep) (k : ℕ) (hk : (k : ℝ) * dv p v ≤ 1) :
    (X v ^ k : O K dep) ∈ weightedDegreeLE p dep K 1 1 := by
  classical
  refine mem_dLe.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold deg
  rw [Finsupp.weight_single, nsmul_eq_mul]
  simpa using hk

end generic

section place
variable {ι φ : Type} {s n : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem uni_coeff_zero_eq (hn : 0 < n) (l : Tw' ι φ s) :
    (uni p (fun _ : Tw' ι φ s => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : Var fun _ : Tw' ι φ s => n) := by
  simp only [uni, WittVector.coeff_mk]
  exact dif_pos hn

private theorem X_zero_pow_mem_dLe (hn : 0 < n) (l : Tw' ι φ s) :
    (X (⟨(l, 0), hn⟩ : Var fun _ : Tw' ι φ s => n) ^ p ^ (n - 1) : O K fun _ : Tw' ι φ s => n) ∈
      weightedDegreeLE p (fun _ : Tw' ι φ s => n) K 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine X_pow_mem_dLe_one _ _ (le_of_eq ?_)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show ((p ^ (m + 1 - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = 1
  rw [Nat.add_sub_cancel, zero_add, pow_one, pow_succ]
  push_cast
  field_simp

end place

theorem oneDecomp : OneDecomp := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ j f a G
  haveI : CharP (JetTheory.Kb p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (JetTheory.Kb p)).injective p
  haveI : CharP (O (JetTheory.Kb p) fun _ : Tw' ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (JetTheory.Kb p)) p
  haveI : ExpChar (O (JetTheory.Kb p) fun _ : Tw' ι φ s => n) p := ExpChar.prime (Fact.out : p.Prime)
  let x : Tw' ι φ s → O (JetTheory.Kb p) fun _ : Tw' ι φ s => n :=
    fun l => X (⟨(l, 0), hn⟩ : Var fun _ : Tw' ι φ s => n)
  have hbar : bar p _ (JetTheory.Kb p) (X (qT j f 0)) = x (qT j f 0) ^ p ^ (n - 1) := by
    rw [bar, aeval_X, uni_coeff_zero_eq p (JetTheory.Kb p) hn]
    rfl
  have htbar : tFrobeniusPower p (JetTheory.Kb p) n hn = x tT ^ p ^ (n - 1) := rfl
  have hrho : rho' (s := s) n k τ ρ u (Sum.inr ((j, f), 1)) =
      X (qT j f 2) * X tT + X (qT j f 3) * X (qT j f 0) - 1 := rfl
  have hcoeff : (rNew (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
      x (qT j f 2) * x tT + x (qT j f 3) * x (qT j f 0) - 1 := by
    have e : (rNew (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
        WittVector.constantCoeff (aeval (uni p (fun _ : Tw' ι φ s => n) (JetTheory.Kb p))
          (X (qT j f 2) * X tT + X (qT j f 3) * X (qT j f 0) - 1 : MvPolynomial (Tw' ι φ s) ℤ)) := by
      rw [rNew, hrho]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff (uni p (fun _ : Tw' ι φ s => n) (JetTheory.Kb p) l) = x l :=
      fun l => uni_coeff_zero_eq p (JetTheory.Kb p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((rNew (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (qT j f 2) ^ p ^ (n - 1) * tFrobeniusPower p (JetTheory.Kb p) n hn +
        x (qT j f 3) ^ p ^ (n - 1) * bar p _ (JetTheory.Kb p) (X (qT j f 0)) - 1 := by
    rw [hcoeff, hbar, htbar, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ weightedDegreeLE p (fun _ : Tw' ι φ s => n) (JetTheory.Kb p) 1 1 :=
    fun l => X_zero_pow_mem_dLe p (JetTheory.Kb p) hn l
  have hT : tFrobeniusPower p (JetTheory.Kb p) n hn ∈ weightedDegreeLE p (fun _ : Tw' ι φ s => n) (JetTheory.Kb p) 1 1 := hx tT
  have hV : bar p _ (JetTheory.Kb p) (X (qT j f 0)) ∈ weightedDegreeLE p (fun _ : Tw' ι φ s => n) (JetTheory.Kb p) 1 1 := by
    rw [hbar]
    exact hx _
  exact exists_one_eq (hx _) hT (hx _) hV hB a G

end AbcNumberFields.E.Homog
