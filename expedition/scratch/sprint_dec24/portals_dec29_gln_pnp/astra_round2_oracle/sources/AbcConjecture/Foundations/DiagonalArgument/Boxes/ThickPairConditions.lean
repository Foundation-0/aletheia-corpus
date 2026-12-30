module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InductiveStep
public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.ClosStages
import AbcConjecture.Foundations.DiagonalArgument.Boxes.ThickPairConditions.Levels
import AbcConjecture.Foundations.DiagonalArgument.Boxes.ThickPairConditions.AcrossCopies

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

def thickCheckParams (C K L v u : ℕ) : BoxParameters :=
  ⟨3 * L, C * K * L * v * lg u, C * K * L * v * lg u, 0, C * L * v⟩

def Thick (x C C' : ℕ) : Prop := ∀ (V : Val) (Fr : Frame) (T h i₀ i₁ v₀ K n : ℕ), BoxEnv V Fr x C T h i₀ i₁ v₀ K n →
  ∀ (i W N k τ w L v : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 k + 1 → N ≤ 2 ^ k → C' * (τ + k + T) ^ 5 ≤ w →
    n ∣ w → W * 2 ^ k * (x ^ L * w) ≤ v → 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) ≤ v → C' * v₀ ≤ v →
    C' * v ≤ 2 ^ T → PairCheckBoxes Fr T h i (thickCheckParams C' K L v (x ^ L * w)) W N τ (x ^ L * w)

theorem thick {x c c₂ C : ℕ} (h1 : 2 ≤ c) (h2 : c ^ 8 ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C) (h5 : 2 ≤ c₂)
    (H : BatchInductiveStep x c c₂ C) :
    ∃ C', Thick x C C' := by
  obtain ⟨A, hA⟩ : ∃ A, A = C + 5 * 10 ^ 15 + 2004 * (2 * C + 7) ^ 2 := ⟨_, rfl⟩
  refine ⟨(8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48, ?_⟩
  generalize hC' : (8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48 = C'
  intro V Fr T h i₀ i₁ v₀ K n E i W N k τ w L v hi hi' hL hN hw hn hW hv hv₀ hT
  obtain ⟨hF, -, T0, -, -, K0, -⟩ := id E
  have hx : 64 * c ≤ x :=
    calc 64 * c ≤ c ^ 7 * c := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left h1 7))
      _ ≤ x := by rwa [← pow_succ]
  obtain ⟨S, hS⟩ : ∃ S, S = τ + k + T := ⟨_, rfl⟩
  rw [← hS] at hw
  have room : ∀ a ≤ C', a * S ≤ w := fun a ha => (Nat.mul_le_mul ha (Nat.le_self_pow (by norm_num) S)).trans hw
  have CS : C ≤ C * S := Nat.le_mul_of_pos_right _ (by omega)
  have tags : (τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4) ^ 5 ≤ w :=
    calc _ ≤ ((8 * C + 28) * S) ^ 5 := Nat.pow_le_pow_left (by rw [add_mul, mul_assoc]; omega) 5
      _ ≤ C' * S ^ 5 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := hw
  have addr : C * (k + 2 * C + 5 + 6) ≤ w :=
    calc _ ≤ C * ((2 * C + 12) * S) := Nat.mul_le_mul_left _ (by rw [add_mul, mul_assoc]; omega)
      _ ≤ w := by rw [← mul_assoc]; exact room _ (by omega)
  have many : 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) ≤ v := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) hv
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = K * v * lg (x ^ L * w) := ⟨_, rfl⟩
  have vy : v ≤ y := hy ▸ (Nat.le_mul_of_pos_left _ K0).trans (Nat.le_mul_of_pos_right _ (ThickCheck.log_pos_closStages _))
  have all := ThickCheck.levels (M := A * y) H E hx (by omega) (by omega) ((Nat.le_self_pow two_ne_zero c₂).trans h3)
    ((Nat.mul_le_mul_right _ (by omega)).trans hv₀) ((Nat.mul_le_mul_right _ (by omega)).trans hT)
    (B := k + 2 * C + 5) (by omega) (Nat.le_add_left _ τ) tags addr hn
    ((Nat.mul_le_mul_left _ (by omega)).trans (room 48 (by omega))) many
    (hy ▸ Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul (by omega) vy) L i W N k τ hi hi' hN
    (by have := Nat.lt_pow_succ_log_self one_lt_two k; rw [hL]; omega) (by omega) (by omega) le_rfl hW
  have cost : (L + 1) * (A * y) ≤ C' * K * L * v * lg (x ^ L * w) :=
    calc (L + 1) * (A * y) ≤ 2 * L * (A * y) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * A * (L * y) := by ring
      _ ≤ C' * (L * y) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [hy]; ring
  exact ThickCheck.pairCheckBoxes_mono all ⟨le_rfl, cost, cost, le_rfl, Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))⟩
    (hF.sub hi (by omega) hi')

def ThickAcrossCopies (x C C' : ℕ) : Prop := ∀ (V : Val) (Fr : Frame) (T h i₀ i₁ v₀ K n : ℕ), BoxEnv V Fr x C T h i₀ i₁ v₀ K n →
  ∀ (i N τ u v L : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 T + 1 → (τ + T) ^ C' ≤ u → N * u ≤ v →
    2 ^ (3 * T / 4 + C') * u ≤ v → C' * v₀ ≤ v → C' * v ≤ 2 ^ T →
    CrossCopyPairCheckBoxes Fr T h i (thickCheckParams C' K L v u + ⟨0, 0, 0, v / u * (τ + T) ^ 11, 0⟩) N τ u

theorem thick_across_copies {x C C' : ℕ} (h1 : 2 ≤ x) (H : Thick x C C') : ∃ C'', ThickAcrossCopies x C C'' := by
  refine ⟨10 ^ 6 * C' + 10 ^ 19 + 2 * x, ?_⟩
  generalize hC'' : 10 ^ 6 * C' + 10 ^ 19 + 2 * x = C''
  intro V Fr T h i₀ i₁ v₀ K n E i N τ u v L hi hi' hL hu hN hv hv₀ hT
  obtain ⟨hF, -, T0, n0, nT, K0, -⟩ := id E
  have pw : ∀ e ≤ C'', (τ + T) ^ e ≤ u := fun e he => (Nat.pow_le_pow_right (by omega) he).trans hu
  have u0 : 0 < u := pw 0 (by omega)
  have Nu : v / u * u ≤ v := Nat.div_mul_le_self v u
  have Nv : v / u ≤ v := Nat.div_le_self v u
  have small : ∀ a ≤ C'', a * v ≤ 2 ^ T := fun a ha => (Nat.mul_le_mul_right _ ha).trans hT
  have big : ∀ e ≤ 3 * T / 4 + C'', 2 ^ e * u ≤ v := fun e he =>
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos he)).trans hv
  obtain ⟨W, k, hk, hW, red⟩ := ThickCheck.across (V := V) (Fr := Fr) (h := h) (i := i) T0
    ((Nat.le_div_iff_mul_le u0).2 hN) ((Nat.le_div_iff_mul_le u0).2 (big _ (by omega)))
    (by have := small 16 (by omega); omega) (pw 12 (by omega)) Nu (by have := small 1 (by omega); omega)
  have hL' : Nat.log 2 k + 1 ≤ L := hL ▸ Nat.succ_le_succ (Nat.log_mono_right (by omega))
  obtain ⟨w, w1, w2, w3, w4⟩ := ThickCheck.payload_numbers (x := x) (C := C') (u := u) (by omega) (by omega) n0 nT (hL ▸ hL')
    ((Nat.pow_le_pow_left (Nat.le_add_left T τ) _).trans (pw _ (by omega)))
  generalize hl : Nat.log 2 k + 1 = l at hL' w2 w3
  have inner := H V Fr T h i₀ i₁ v₀ K n E i W (2 ^ k) k k w l (49152 * v) hi (by omega) hl.symm le_rfl
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)).trans w4) w1
    (calc W * 2 ^ k * (x ^ l * w) ≤ 24576 * (v / u) * (2 * u) := Nat.mul_le_mul hW w3
      _ = 49152 * (v / u * u) := by ring
      _ ≤ 49152 * v := by omega)
    (calc 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 2 ^ (T / 2 + C') * 2 ^ k * (2 * u) := Nat.mul_le_mul_left _ w3
      _ = 2 ^ (T / 2 + C' + k + 1) * u := by ring
      _ ≤ v := big _ (by omega)
      _ ≤ 49152 * v := by omega)
    (((Nat.mul_le_mul_right _ (by omega)).trans hv₀).trans (by omega))
    (by rw [← mul_assoc]; exact small _ (by omega))
  have out := red _ (hF.sub hi (by omega) (show i + 3 * l ≤ i₁ by omega)) (ThickCheck.pairCheckBoxes_of_le inner le_rfl le_rfl le_rfl w2)
  have vy : v ≤ K * L * v * lg u :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos K0 (by omega))).trans (Nat.le_mul_of_pos_right _ (ThickCheck.log_pos_closStages u))
  have cost : C' * K * l * (49152 * v) * lg (x ^ l * w) + 10 ^ 19 * v ≤ C'' * K * L * v * lg u + 0 :=
    calc C' * K * l * (49152 * v) * lg (x ^ l * w) + 10 ^ 19 * v
        ≤ C' * K * L * (49152 * v) * (8 * lg u) + 10 ^ 19 * (K * L * v * lg u) := by
          gcongr; exact (ThickCheck.log_mono_closStages w3).trans (ThickCheck.lg_two_mul_le u)
      _ = (393216 * C' + 10 ^ 19) * (K * L * v * lg u) := by ring
      _ ≤ C'' * (K * L * v * lg u) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  refine ThickCheck.crossCopyPairCheckBoxes_mono out ⟨?_, cost, cost, le_rfl, ?_⟩ (hF.sub hi (by omega) hi')
  · show 3 * l + 0 ≤ 3 * L + 0
    omega
  · calc C' * l * (49152 * v) + 0 = 49152 * C' * l * v := by ring
      _ ≤ C'' * L * v := by gcongr; omega

end
end AbcFoundations.Diagonal
