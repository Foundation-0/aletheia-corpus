module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.ThinConsistency.Iteration

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ThinAux

variable {V : Val} {Fr : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

def vol (W k : ℕ) : ℕ := W * 2 ^ (2 * k) * (k + 1)

def Level (V : Val) (Fr : Frame) (T h i₀ i₁ K b μ e A E D k₀ W₀ v₁ : ℕ) : Prop :=
  ∀ i W k, i₀ ≤ i → k₀ < k → k ≤ T → W₀ ≤ W → v₁ ≤ vol W k → D * vol W k ≤ 2 ^ T →
    ∃ W', W ≤ W' ∧ vol W k ≤ vol W' (k / μ) ∧ 2 * vol W' (k / μ) ≤ A * vol W k ∧
      ∀ p : BoxParameters, i + (p.ep + E) ≤ i₁ → ConsistencyCheckBoxes Fr T h (i + e) p W' (2 ^ (2 * (k / μ))) (b * (k / μ)) →
        ConsistencyCheckBoxes Fr T h i (p + bk K E (D * vol W k)) W (2 ^ (2 * k)) (b * k)

lemma exists_groups {γ L k k' : ℕ} (γ0 : 0 < γ) (L0 : 0 < L) (h : L * γ ≤ 2 ^ k') (hk : k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧ G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧
      4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧ G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 8 = 2 ^ 3 from rfl, ← pow_add]; congr 1; omega
  have h1 : L * 2 ^ k' ≤ 2 ^ (2 * k') / γ := by
    rw [Nat.le_div_iff_mul_le γ0, two_mul, pow_add, mul_right_comm]; gcongr
  have h2 := Nat.mul_div_le (2 ^ (2 * k')) γ
  have h3 := Nat.lt_mul_div_succ (2 ^ (2 * k')) γ0
  have B0 : 0 < 2 ^ (2 * k') / γ := lt_of_lt_of_le (by positivity) h1
  generalize 2 ^ (2 * k') / γ = B at *
  have h4 : 2 ^ (2 * k') ≤ 2 * (γ * B) := by nlinarith
  refine ⟨B, _, B0, by positivity, h1, h2, e, ?_, e ▸ Nat.mul_le_mul_left _ h2⟩
  have := Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3)) h4
  rw [e, mul_left_comm] at this
  omega

def passes (C μ : ℕ) : ℕ := 2 * μ * c5 C + 1

lemma lengths {μ X k k' : ℕ} (μ0 : 0 < μ) (k0 : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * c5 C + 2) * μ ≤ X) : c5 C * k + 1 ≤ passes C μ * k' ∧ passes C μ * k' + c5 C * k + 1 ≤ X * k' ∧
      passes C μ * (k' + 1) ≤ 2 * (2 * c5 C + 1) * (k + 1) := by
  have a1 := Nat.mul_le_mul_left (c5 C) h2
  have a2 := Nat.mul_le_mul_left (c5 C) h1
  have a3 := Nat.mul_le_mul_right k' hX
  have a4 : k' ≤ μ * k' := Nat.le_mul_of_pos_left _ μ0
  have a5 : passes C μ * (k' + 1) ≤ passes C μ * (2 * k') := Nat.mul_le_mul_left _ (by omega)
  rw [passes] at *
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma level (H : BatchInductiveStep x c c₂ C) (H' : Thick x C C') (E : BoxEnv V Fr x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (cx : c ≤ x)
    (xC : x ≤ C) (c₂1 : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (r0 : 0 < r) (μ0 : 0 < μ)
    (hX : (4 * c5 C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀) (hw₀ : C' * (7 * T) ^ 5 ≤ w₀)
    (hT₀ : T ≤ w₀) (hΛ : lg (x ^ l * w₀ * (x ^ r * (c5 C * T))) ≤ Λ) (hκ : κ * μ ≤ k₀) (hκ1 : n ≤ κ)
    (hκ2 : r * C + 1 ≤ κ) (hκ3 : passes C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    Level V Fr T h i₀ i₁ K (c5 C) μ (3 * r) (32 * (2 * c5 C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * passes C μ * x ^ r * c5 C)) k₀ W₀ v₁ := by
  intro i W k hi hk hkT hW hv hD
  have T8 : 10 ^ 8 ≤ T := E.2.2.1
  have K1 : 1 ≤ K := E.2.2.2.2.2.1
  have x1 : 1 ≤ x := c1.trans cx
  have Λ1 : 1 ≤ Λ := (one_le_logBound _).trans hΛ
  have c60 : 60 ≤ c5 C := Nat.le_add_left _ _
  have κk : κ ≤ k / μ := (Nat.le_div_iff_mul_le μ0).2 (by omega)
  have k1 := Nat.mul_div_le k μ
  have k2' := Nat.lt_mul_div_succ k μ0
  generalize k / μ = k' at *
  have k0 : 0 < k' := by omega
  have k2 : k ≤ 2 * μ * k' := by linarith [Nat.mul_le_mul_left μ k0]
  have k3 : k' ≤ k := (Nat.le_mul_of_pos_left _ μ0).trans k1
  obtain ⟨l1, l2, l3⟩ := lengths μ0 k0 k1 k2 hX
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := exists_payload (C := C) (r := r) E.2.2.2.1 (hκ1.trans κk) (hκ2.trans κk)
  have L0 : 0 < passes C μ := Nat.succ_pos _
  generalize passes C μ = L at *
  have w₀0 : 0 < w₀ := by omega
  have Tβ : T ≤ x ^ l * w₀ := hT₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨β, hβ⟩ : ∃ β, β = x ^ l * w₀ := ⟨_, rfl⟩
  rw [← hβ] at hΛ hκ3 Tβ
  have β0 : 0 < β := by omega
  obtain ⟨B, G, B0, G0, g1, g2, g3, g4, g5⟩ := exists_groups (by positivity) L0
    (hκ3.trans (Nat.pow_le_pow_right two_pos κk)) k3
  obtain ⟨g, hg⟩ : ∃ g, g = c₂ ^ r * G * (2 * B) * β := ⟨_, rfl⟩
  rw [show G * (4 * β * c₂ ^ r * B) = 2 * g by rw [hg]; ring] at g4 g5
  obtain ⟨b, hb⟩ : ∃ b, b = x ^ r * w := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 8 * L * x ^ r * c5 C * vol W k := ⟨_, rfl⟩
  rw [mul_assoc (_ * Λ) _ (vol W k), ← hR] at hD ⊢
  have w6 : w ≤ c5 C * k := le_trans (by omega) (Nat.mul_le_mul_left _ k3)
  have b1 : L * k' + c5 C * k + 1 ≤ b := l2.trans (hb ▸ Nat.mul_le_mul_left _ w4)
  have b2 : w ≤ b := hb ▸ Nat.le_mul_of_pos_left _ (by positivity)
  have b3 : b ≤ x ^ r * (c5 C * T) := by rw [hb]; gcongr; exact w6.trans (by gcongr)
  have b4 : b + 4 * k' + (2 * k + 3) ≤ 2 * b := by have := Nat.mul_le_mul_right k c60; omega
  have l4 : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k c60; omega
  have R1 : W * L * (2 * g) * b ≤ R :=
    calc W * L * (2 * g) * b ≤ W * L * (8 * 2 ^ (2 * k)) * (x ^ r * (c5 C * (k + 1))) := by
          rw [hb]; gcongr; exact w6.trans (by gcongr; omega)
      _ = R := by rw [hR, vol]; ring
  have R2 : vol W k ≤ W * L * (2 * g) * w :=
    calc vol W k = W * 2 ^ (2 * k) * (k + 1) := rfl
      _ ≤ W * (2 * g) * (L * w) := by
          gcongr
          · omega
          · exact l4.trans (Nat.mul_le_mul_left _ w4)
      _ = _ := by ring
  have e0 : c ^ r * (W * L * G) * 2 ^ (2 * k') = c ^ r * (W * L) * (8 * 2 ^ (2 * k)) := by rw [← g3]; ring
  have R3 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (c5 C * k') ≤ R :=
    calc _ ≤ x ^ r * (W * L) * (8 * 2 ^ (2 * k)) * (c5 C * (k + 1)) := by rw [e0]; gcongr; omega
      _ = R := by rw [hR, vol]; ring
  have RΛ : R ≤ Λ * R := Nat.le_mul_of_pos_left _ Λ1
  have WL : W ≤ W * L := Nat.le_mul_of_pos_right _ L0
  have WU : W ≤ W * L * G := WL.trans (Nat.le_mul_of_pos_right _ G0)
  refine ⟨c ^ r * (W * L * G), WU.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_, ?_, fun p hp Bx => ?_⟩
  · calc vol W k = 1 * W * (1 * 2 ^ (2 * k)) * (k + 1) := by rw [vol]; ring
      _ ≤ c ^ r * W * (8 * 2 ^ (2 * k)) * (L * (k' + 1)) := by
          gcongr
          · exact Nat.one_le_pow _ _ c1
          · norm_num
          · exact l4.trans (Nat.mul_le_mul_left _ k'.le_succ)
      _ = _ := by rw [vol, e0]; ring
  · calc 2 * vol (c ^ r * (W * L * G)) k' = 16 * c ^ r * (W * 2 ^ (2 * k)) * (L * (k' + 1)) := by rw [vol, e0]; ring
      _ ≤ 16 * c ^ r * (W * 2 ^ (2 * k)) * (2 * (2 * c5 C + 1) * (k + 1)) := by gcongr
      _ = _ := by rw [vol]; ring
  have eD : (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * R =
      (r * C + 2) * Λ * R + 2 * C' * l * Λ * R + 3 * 10 ^ 8 * (Λ * R) := by ring
  have e1 : c₂ ^ r * (W * L * G) * (2 * (2 * B * β)) = W * L * (2 * g) := by rw [hg]; ring
  have e2 : W * L * (2 * (c₂ ^ r * G * (2 * B))) * (x ^ l * (w₀ * b)) = W * L * (2 * g) * b := by rw [hg, hβ]; ring
  have e3 : x ^ l * (w₀ * b) = β * b := by rw [hβ]; ring
  have e4 : c₂ ^ r * (2 * (2 * B * β)) = 4 * β * c₂ ^ r * B := by ring
  have g6 : c₂ ^ r * G * (2 * B) ≤ g := hg ▸ Nat.le_mul_of_pos_right _ β0
  have g7 : 2 * g ≤ 2 ^ (2 * k + 3) := by rw [pow_add]; omega
  have g8 : 2 * (2 * B * β) ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left _ (by positivity)).trans (e4 ▸ g2)
  have v1 : (C' + 1) * v₀ ≤ W * L * (2 * g) * w := hv₁.trans (hv.trans R2)
  have b0 : 0 < b := by omega
  have Λb : lg (β * b) ≤ Λ := (log_mono_radixBounds (Nat.mul_le_mul_left _ b3)).trans hΛ
  have v2 : v₀ ≤ (C' + 1) * v₀ := Nat.le_mul_of_pos_left _ C'.succ_pos
  have v3 : C' * v₀ ≤ (C' + 1) * v₀ := Nat.mul_le_mul_right _ C'.le_succ
  have T1 : C * R ≤ (r * C + 2) * Λ * R :=
    calc C * R = (1 * C + 0) * 1 * R := by ring
      _ ≤ _ := by gcongr <;> omega
  have T2 : C' * (2 * R) ≤ 2 * C' * l * Λ * R :=
    calc C' * (2 * R) = 2 * C' * 1 * 1 * R := by ring
      _ ≤ _ := by gcongr; omega
  have T3 : β ≤ 2 * B * β := Nat.le_mul_of_pos_left _ (by omega)
  have Bs := small_box H E c1 cx xC c₂1 (U := W * L * G) (N := 2 * (2 * B * β)) (R := R) (Λ := Λ) w1 w2 w3 w5 hi
    (by omega) (e4 ▸ g2) (hW₁.trans (hW.trans WU)) (by omega) (e1 ▸ v2.trans v1) (by rw [e1, ← hb]; exact R1)
    R3 (by omega)
    (hb ▸ (log_mono_radixBounds (Nat.le_mul_of_pos_left _ β0)).trans Λb) Bx
  have Bt := bundle_box H' E (i := i + (p.ep + 3 * r)) (W := W * L) (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * b) (R := R) (Λ := Λ) (by omega) (by omega) hl (by positivity)
    (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k + 3 ≤ 3 * T by omega))) (by omega) x1
    (hn.mul_right _) (hw₀.trans (Nat.le_mul_of_pos_right _ b0)) (hW₂.trans (hW.trans WL))
    (by rw [e2]; exact v3.trans (v1.trans (Nat.mul_le_mul_left _ b2))) (e2 ▸ R1) (by omega) (e3 ▸ Λb)
  rw [e3] at Bt
  rw [← hb, show c₂ ^ r * (W * L * G) = W * (L * (c₂ ^ r * G)) by ring] at Bs
  have Br := radix_box (N := 2 ^ (2 * k)) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (by positivity) β0 B0
    (by have : 2 * (c₂ ^ r * G * B * β) = g := by rw [hg]; ring
        omega) l1 b1 (by omega) (le_trans (by omega) (Nat.pow_le_pow_right two_pos (show 2 * k' ≤ 4 * k' by omega)))
    (by omega)
    (calc _ ≤ 10 ^ 8 * (2 * L) * W * g * (2 * b) := by rw [← hg]; gcongr; omega
      _ = 2 * 10 ^ 8 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr)
    (calc _ ≤ 10 * L * W * g * (2 * b) := by rw [← hg]; gcongr
      _ = 10 * (W * L * (2 * g) * b) := by ring
      _ ≤ _ := by gcongr) Bs Bt (flat_sub E.1 hi (by simp only [epochs_add, bk]; omega))
  refine ThinConsistencyBoxes.mono Br ?_ (flat_sub E.1 hi (by simp only [epochs_add, bk]; omega)) le_rfl le_rfl le_rfl
  have RK : Λ * R ≤ K * (Λ * R) := Nat.le_mul_of_pos_left _ K1
  simp only [BoxParameters.EntrywiseLe, epochs_add, add_cm, add_s, add_α, add_S, bk, eD, mul_add K, mul_left_comm K (3 * 10 ^ 8)]
  omega

end ThinAux
end
end AbcFoundations.Diagonal
