module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InstanceStep
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InductiveStep.AllInstances

@[expose] public section

namespace AbcFoundations.Diagonal.Step
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
noncomputable section

lemma le_two_mul_div {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2 * b * (a / b) := by
  have h1 := Nat.lt_mul_div_succ a hb
  have h2 := Nat.mul_le_mul_left b (Nat.div_pos h hb)
  rw [mul_assoc]; rw [mul_add] at h1; omega

lemma fourWordCrossingSizes_fits {K x C C₀ C₀' β w h Nt : ℕ} (hC : 8 * (x + 2) ≤ C) (hw : 1 ≤ w) (hN : C ≤ Nt)
    (h1 : 256 * C * h ≤ C₀ * (Nt * w)) (h2 : 512 * C ^ 2 ≤ C₀) (h3 : 256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀') :
    (fourWordCrossingSizes K (x + 1) C₀ C₀' β w).Fits h (C * Nt) (Nt / (8 * (x + 2))) := by
  have c1 : 1 ≤ C ^ 2 := Nat.one_le_pow _ _ (by omega)
  have c2 : 32 ≤ C₀' := le_trans (show C₀ ≥ 32 by omega) (((Nat.le_add_right _ β).trans
    (Nat.le_mul_of_pos_left _ (by positivity))).trans h3)
  have hσ := le_two_mul_div (by omega) (hC.trans hN)
  have he := le_two_mul_div (a := C₀ * w) (b := 32) (by omega) (by nlinarith)
  have hζ := le_two_mul_div (a := C₀' * w) (b := 32) (by omega) (by nlinarith)
  simp only [UseSizes.Fits, fourWordCrossingSizes]
  generalize Nt / (8 * (x + 2)) = σ, C₀ * w / 32 = e, C₀' * w / 32 = ζ at *
  constructor
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2048 * (x + 2) by omega)
    have a1 := Nat.mul_le_mul he hσ
    have a2 := Nat.mul_le_mul_right h hC
    have a3 := Nat.mul_le_mul_right (C * Nt) hC
    have a4 := Nat.mul_le_mul (Nat.mul_le_mul_right Nt h2) hw
    linarith
  · have a1 : C ^ 2 * ((C₀ + β) * (Nt * w)) ≤ 4 * (ζ * σ) := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 256 * (x + 2) by omega)
      have b1 := Nat.mul_le_mul hζ hσ
      have b2 := Nat.mul_le_mul_right (w * Nt) h3
      linarith
    have a2 : 4 * h ≤ (C₀ + β) * (Nt * w) :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) (h1.trans (Nat.mul_le_mul_right _ (by omega)))
    have a3 := Nat.mul_le_mul_right ((C₀ + β) * (Nt * w)) (show 1 + 4 * (x + 1) * C ≤ C ^ 2 by nlinarith)
    linarith

lemma remG_mono [Val] {D i x w s s' : ℕ} {p : UseSizes} (h : WireRemoval D i p x w s) (e : s ≤ s') : WireRemoval D i p x w s' :=
  let ⟨A, a, b, c⟩ := h
  ⟨A, fun t => isPlainNet_mono (a t) e,
    fun t y => ⟨(b t y).1, (b t y).2.trans (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ e))⟩, c⟩

lemma box_payload [Val] {T : ℕ} {Q J Kt Kv Kv' : Type} [Fintype Q] [Fintype J] [Fintype Kt] [Fintype Kv] [Fintype Kv']
    {Fr : Frame} {h i : ℕ} {p : BoxParameters} (hv : card Kv ≤ card Kv')
    (H : Box Fr h i p (PrT (T := T) (Q := Q) (J := J) (Kt := Kt) (Kv := Kv'))) :
    Box Fr h i p (PrT (T := T) (Q := Q) (J := J) (Kt := Kt) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hv
  refine (Box.use (CRed.comp (fun y r => r.2.2.elim (fun c => y (r.1, r.2.1, .inl c)) fun l =>
    (Function.partialInv e l).elim 0 fun k => y (r.1, r.2.1, .inr k)) ?_) H).congr fun y => ?_
  · rintro ⟨q, j, c | l⟩
    · exact .var _
    · simp only [Sum.elim_inr]
      cases Function.partialInv e l
      exacts [(Lit.var (q, j, .inl (.inl true))).map fun _ => 0, .var _]
  · refine prod_congr rfl fun g _ => prod_congr rfl fun q _ => ind_congr (and_congr_right' ?_)
    refine forall₃_congr fun a b _ => ⟨fun H l => ?_, fun H k => ?_⟩
    · simp only [Sum.elim_inr]
      cases Function.partialInv e l
      exacts [rfl, H _]
    · simpa only [Sum.elim_inr, Function.partialInv_left e.injective, Option.elim_some] using H (e k)

lemma exists_x (e l : ℕ) : ∃ x j : ℕ, 100 * (x + 2) ^ 2 ≤ 2 ^ j * 64 ∧ (64 * l ^ 2 * (j + 1) ^ 5) ^ e ≤ x := by
  obtain ⟨t₀, H⟩ := @eventually_linear_pow_le_two_pow Val.nil (8 * (64 * l ^ 2 + 1)) (5 * e)
  have h := H (t₀ + 1) (by omega)
  generalize ht : t₀ + 1 = t at h
  refine ⟨2 ^ t, 2 * t + 5, ?_, le_trans ?_ h⟩
  · have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    rw [pow_add, pow_mul']
    nlinarith
  · rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    generalize 64 * l ^ 2 = B
    calc B * (2 * t + 5 + 1) ^ 5 ≤ (B + 1) ^ 5 * (8 * t) ^ 5 :=
          Nat.mul_le_mul ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)) (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by linarith) _

lemma sq_le {T C W u : ℕ} (hC : 1 ≤ C) (hW : 2 ^ (T / 2 + C) ≤ W) (h0 : 1 ≤ T) (hT : T ≤ u) :
    (T + 1) ^ 2 ≤ 2 * (W * u) := by
  have h1 : T / 2 < 2 ^ (T / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (T / 2 + 1) ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  rw [pow_succ] at h2
  calc (T + 1) ^ 2 = (T + 1) * (T + 1) := sq _
    _ ≤ W * (2 * u) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

lemma books {E R B C W N w s t U : ℕ} (hC : 400000 * (E + 2) + E * (2 * R + 6) + 5 * B ≤ C) (hw : 1 ≤ w) (hs : w ≤ s)
    (ht : t ≤ 2 * (W * (N * w))) (hU : C * (W * N * s) = U) :
    W * (E * N * w + E * N * (R * (s + 1) + w) + E * N * (s + 2)) + W * (E * N * w) + B * (W * N) * (2 * w) ≤ U ∧
    4 * (10 ^ 5 * (W * (E * N) + t)) + W * (E * N * (R * (s + 1) + w)) + W * (E * N * w) +
      (B * (W * N) * (3 * w) + B * (W * N) * (2 * w)) ≤ U := by
  have u1 : W * N * w ≤ W * N * s := Nat.mul_le_mul_left _ hs
  have u2 : W * N ≤ W * N * s := Nat.le_mul_of_pos_right _ (by omega)
  have u3 := (Nat.mul_le_mul_right (W * N * s) hC).trans_eq hU
  have u4 := Nat.mul_le_mul_left E u1
  have u5 := Nat.mul_le_mul_left E u2
  have u6 := Nat.mul_le_mul_left B u1
  have u7 := Nat.mul_le_mul_left (E * R) u2
  constructor <;> linarith [(W * N * s).zero_le, (E * (W * N * s)).zero_le, (B * (W * N * s)).zero_le]

end
end AbcFoundations.Diagonal.Step
