module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.ThickPairConditions
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.RadixSort
import AbcConjecture.Foundations.DiagonalArgument.Boxes.ThinConsistency.Recursion

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def Thin (e x C C' : ℕ) : Prop := ∀ (V : Val) (Fr : Frame) (T h i₀ i₁ v₀ K n : ℕ), BoxEnv V Fr x C T h i₀ i₁ v₀ K n →
  ∀ (i W k k₀ z lam v : ℕ), i₀ ≤ i → i + lam ≤ i₁ → k ≤ T → k ^ 2 ≤ z ^ e → C' ≤ z → (Nat.log 2 T + 2) ^ C' ≤ lam →
    C' * (n + (Nat.log 2 T + 2) ^ 2) ≤ k₀ → W * 2 ^ (2 * k) * (k + 1) ≤ v → 2 ^ (T / 2 + 2 * k + k₀) * T ^ C' ≤ v →
    C' * v₀ ≤ v → z ^ 2 * lam * v ≤ 2 ^ T →
    ConsistencyCheckBoxes Fr T h i ⟨lam, z ^ 2 * lam * K * v, z ^ 2 * lam * K * v * (k₀ + 1) ^ 2, 0, z ^ 2 * lam * v⟩ W (2 ^ (2 * k)) k

open ThinAux in
theorem thin {e x c c₂ C C' : ℕ} (h0 : 1 ≤ e) (h1 : 2 ≤ c) (h2 : c ^ e ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C)
    (h5 : 2 ≤ c₂) (H : BatchInductiveStep x c c₂ C) (H' : Thick x C C') : ∃ C'', Thin e x C C'' := by
  have cx : c ≤ x := (Nat.le_self_pow (by omega) c).trans h2
  have c60 : 60 ≤ c5 C := Nat.le_add_left _ _
  obtain ⟨r, μ, r0, μ2, hX, hA⟩ := exists_ratio (32 * (2 * c5 C + 1)) (4 * c5 C + 2) (by omega) (by omega)
    (h1.trans cx) h2
  obtain ⟨A, eA⟩ : ∃ A, A = 32 * (2 * c5 C + 1) * c ^ r := ⟨_, rfl⟩
  obtain ⟨gβ, eβ⟩ : ∃ g, g = 2 * x + (C' + 1) + 11 := ⟨_, rfl⟩
  obtain ⟨γ, eγ⟩ : ∃ γ, γ = r * C + 1 + (passes C μ * 4 * c₂ ^ r + gβ) := ⟨_, rfl⟩
  obtain ⟨D₁, eD₁⟩ : ∃ D₁, D₁ = 8 * passes C μ * x ^ r * c5 C := ⟨_, rfl⟩
  obtain ⟨δ, eδ⟩ : ∃ δ, δ = (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * (gβ + (x ^ r * c5 C + 1) + 1) ^ 3 * D₁ := ⟨_, rfl⟩
  obtain ⟨C'', q1, q2, q3, q4, q5, q6⟩ : ∃ C'', γ * μ ≤ C'' ∧ A ≤ C'' ∧ δ + 4 ≤ C'' ∧ 3 * r + 6 + 2 ≤ C'' ∧
      2 * (C' + 1) ≤ C'' ∧ C ≤ C'' := ⟨γ * μ + A + (δ + 4) + (3 * r + 8) + 2 * (C' + 1) + C, by omega⟩
  refine ⟨C'', fun V Fr T h i₀ i₁ v₀ K n E i W k k₀ z lam v hi hi' hk hz hCz hlam hk₀ hv1 hv2 hv3 hv4 => ?_⟩
  have T8 : 10 ^ 8 ≤ T := E.2.2.1
  have n0 : 0 < n := E.2.2.2.1
  have A2 : 2 ≤ A := eA ▸ le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨l, el⟩ : ∃ l, l = Nat.log 2 T + 2 := ⟨_, rfl⟩
  rw [← el] at hlam hk₀
  have l3 : 3 ≤ l := by have := Nat.log_pos one_lt_two (show 2 ≤ T by omega); omega
  have hT : T ≤ 2 ^ l := (Nat.lt_pow_succ_log_self one_lt_two T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have ll : ∀ a, a ≤ C'' → l ^ a ≤ lam := fun a ha => (Nat.pow_le_pow_right (by omega) ha).trans hlam
  have hβ := bundle_le (x := x) (a := C' + 1) l3 hT E.2.2.2.2.1
  rw [← eβ] at hβ
  have w1 : (C' + 1) * (7 * T) ^ 5 ≤ n * ((C' + 1) * (7 * T) ^ 5) := Nat.le_mul_of_pos_left _ n0
  have w2 : T ≤ (C' + 1) * (7 * T) ^ 5 :=
    (le_trans (by omega) (Nat.le_self_pow (by omega) (7 * T))).trans (Nat.le_mul_of_pos_left _ C'.succ_pos)
  have w3 : n ∣ n * ((C' + 1) * (7 * T) ^ 5) := dvd_mul_right _ _
  generalize n * ((C' + 1) * (7 * T) ^ 5) = w₀ at *
  have hΛ : lg (x ^ (l + 1) * w₀ * (x ^ r * (c5 C * T))) ≤ (gβ + (x ^ r * c5 C + 1) + 1) ^ 3 * l ^ 3 := by
    refine lg_le_of_le_two_pow (by omega) ?_
    rw [add_mul, add_one_mul, pow_add 2, pow_add 2, ← mul_assoc (x ^ r)]
    gcongr
    exact const_le_two (by omega) _
  have κ1 : n + l ^ 2 ≤ γ * (n + l ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
  have κ2 : γ * l ≤ γ * (n + l ^ 2) := Nat.mul_le_mul_left _ (le_add_left (Nat.le_self_pow two_ne_zero l))
  have κ3 : γ ≤ γ * l := Nat.le_mul_of_pos_right _ (by omega)
  have κ4 : passes C μ * (4 * (x ^ (l + 1) * w₀) * c₂ ^ r) ≤ 2 ^ (γ * (n + l ^ 2)) :=
    calc _ = passes C μ * 4 * c₂ ^ r * (x ^ (l + 1) * w₀) := by ring
      _ ≤ 2 ^ (passes C μ * 4 * c₂ ^ r * l) * 2 ^ (gβ * l) := Nat.mul_le_mul (const_le_two (by omega) _) hβ
      _ ≤ 2 ^ (γ * l) := by rw [← pow_add, ← add_mul]; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right two_pos κ2
  have k₀C : C'' ≤ k₀ := (Nat.le_mul_of_pos_right _ (by omega)).trans hk₀
  have Lv := level H H' E (by omega) cx h4 (by omega) (l := l + 1) (κ := γ * (n + l ^ 2)) (k₀ := k₀)
    (W₀ := 2 ^ (T / 2 + k₀)) r0 (by omega) hX (by omega) w3 (le_trans (by gcongr; omega) w1) (w2.trans w1) le_rfl
    (le_trans (by rw [mul_right_comm]; gcongr) hk₀) (by omega) (by omega) κ4
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← eA, ← eD₁] at Lv
  have Λ1 := one_le_logBound (x ^ (l + 1) * w₀ * (x ^ r * (c5 C * T)))
  generalize lg (x ^ (l + 1) * w₀ * (x ^ r * (c5 C * T))) = Λ at *
  obtain ⟨D, eD⟩ : ∃ D, D = (r * C + 2 + 2 * C' * (l + 1) + 3 * 10 ^ 8) * Λ * D₁ := ⟨_, rfl⟩
  rw [← eD] at Lv
  have D1 : 4000 * (c5 C + 1) ≤ D :=
    calc 4000 * (c5 C + 1) ≤ (0 + 3 * 10 ^ 8) * 1 * (8 * 1 * 1 * c5 C) := by omega
      _ ≤ D := by
          rw [eD, eD₁]
          gcongr
          exacts [Nat.zero_le _, Nat.succ_pos _, Nat.one_le_pow _ _ (by omega)]
  have D2 : D ≤ lam :=
    calc D ≤ (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * l * ((gβ + (x ^ r * c5 C + 1) + 1) ^ 3 * l ^ 3) * D₁ := by
          rw [eD]
          gcongr
          have a1 : r * C + 2 + 3 * 10 ^ 8 ≤ (r * C + 2 + 3 * 10 ^ 8) * l := Nat.le_mul_of_pos_right _ (by omega)
          have a2 : C' * (l + 1) ≤ C' * (2 * l) := Nat.mul_le_mul_left _ (by omega)
          linarith
      _ = δ * l ^ 4 := by rw [eδ]; ring
      _ ≤ l ^ δ * l ^ 4 := Nat.mul_le_mul_right _ (const_le (by omega) δ)
      _ ≤ lam := by rw [← pow_add]; exact ll _ q3
  have hj : (Nat.log μ k + 1) * (3 * r + 3 * (l + 1)) ≤ lam :=
    calc _ ≤ l * ((3 * r + 6) * l) := by
          have a1 := (Nat.log_anti_left (n := k) one_lt_two μ2).trans (Nat.log_mono_right hk)
          have a2 : r ≤ r * l := Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.mul_le_mul (by omega) (by linarith)
      _ = (3 * r + 6) * l ^ 2 := by ring
      _ ≤ l ^ (3 * r + 6) * l ^ 2 := Nat.mul_le_mul_right _ (const_le (by omega) _)
      _ ≤ lam := by rw [← pow_add]; exact ll _ q4
  have hg := growth_le (μ := μ) h0 (eA ▸ hA) hz (by omega) (q2.trans hCz)
  have P0 : 0 < 2 ^ (2 * k) * (k + 1) := by positivity
  have W1 : W ≤ v / (2 ^ (2 * k) * (k + 1)) := (Nat.le_div_iff_mul_le P0).2 (mul_assoc W _ _ ▸ hv1)
  have W2 : 2 ^ (T / 2 + k₀) ≤ v / (2 ^ (2 * k) * (k + 1)) := by
    refine (Nat.le_div_iff_mul_le P0).2 (le_trans ?_ hv2)
    rw [← mul_assoc, ← pow_add, add_right_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.pow_le_pow_right (by omega) (show 2 ≤ C'' by omega)))
    have := Nat.mul_le_mul_right T (show 2 ≤ T by omega)
    rw [sq]; omega
  have W3 := Nat.div_mul_le_self v (2 ^ (2 * k) * (k + 1))
  have W4 := Nat.lt_mul_div_succ v P0
  generalize v / (2 ^ (2 * k) * (k + 1)) = W' at *
  have W5 : 2 ^ (2 * k) * (k + 1) ≤ W' * (2 ^ (2 * k) * (k + 1)) :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by positivity) W2)
  rw [mul_add_one, mul_comm _ W'] at W4
  rw [← mul_assoc W'] at W3 W4 W5
  change vol W' k ≤ v at W3
  have W6 : v ≤ 2 * vol W' k := by rw [vol]; omega
  have y : A ^ (Nat.log μ k + 1) * D * vol W' k ≤ z ^ 2 * lam * v := by gcongr
  have yK : K * (A ^ (Nat.log μ k + 1) * D * vol W' k) ≤ z ^ 2 * lam * K * v :=
    (Nat.mul_le_mul_left K y).trans (le_of_eq (by ring))
  have B := levels Lv E.1 E.2.2.2.2.2.1 (by omega) (by omega) A2 D1 (Nat.log μ k + 1) i W' k hi (by omega)
    (Nat.lt_pow_succ_log_self μ2 k) hk W2 (by have := Nat.mul_le_mul_right v₀ q5; linarith) (y.trans hv4)
  exact ThinConsistencyBoxes.mono B ⟨hj, yK, Nat.mul_le_mul_right _ yK, le_rfl, y⟩ (flat_sub E.1 hi hi') W1 le_rfl
    (Nat.le_mul_of_pos_left _ (by omega))

end
end AbcFoundations.Diagonal
