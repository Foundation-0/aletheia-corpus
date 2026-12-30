module

public import AbcConjecture.Foundations.Heights.JetTiling.SinglePart

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.JetTiling
open HCone JetTheory Function

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : JetTheory.Jets W n η Λ)
  {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {E : σ → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω δ => E δ ω)
include hE

theorem inner_comb_superadditive {ι : Type} (S : Finset ι) (b : σ × Λ × Fin n → ℝ≥0) (P : ι → σ × Λ × Fin n → ℝ≥0) (h : W.M.F) :
    HCone.ip h (𝒥.comb E b) + ∑ x ∈ S, HCone.ip h (𝒥.comb E (P x)) ≤
      HCone.ip h (𝒥.comb E (b + ∑ x ∈ S, P x)) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons x S hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_left_comm b, 𝒥.comb_add E (P x) _ hE]
    linarith [coneInner_box_superadditive h (𝒥.comb E (P x)) (𝒥.comb E (b + ∑ x ∈ S, P x))]

theorem const_bound (hne : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, gap α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod p)) (s : ZMod p) :
    T.card * form η b w ≤ HCone.ip (cur T (fun v => 𝒥.comb (line E α γ v) w) s) (𝒥.comb (line E α γ s) b) := by
  have const : ∀ t, 𝒥.comb (line E α γ t) b = 𝒥.comb E b := fun t =>
    comb_line_const hE hne 𝒥 t fun l m => NNReal.coe_le_coe.1 (sub_nonpos.1 (hb l m).le)
  refine le_trans (le_of_eq ?_) (sum_inner_le_inner_curve T _ s _)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [const s, ← const v, inner_comb_eq_form 𝒥 (unif_line hE hne v), form_comm]

theorem sum_bound (hne : α ≠ γ) (hK : 𝒥.CurveNorms) (hη : 0 < η) (hη' : η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ hi η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, gap α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • phi α γ x.1 x.2)
    {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let h := cur T (fun v => 𝒥.comb (line E α γ v) w) s
    T.card * form η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * wd η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + HCone.nrm h * L) / p) ≤
      HCone.ip h (𝒥.comb (line E α γ s) w) := by
  intro h
  set P := fun x : Λ × Fin n => c x.2 • (lo η x.1).toNNReal • phi α γ x.1 x.2
  have parts : ∀ x, T.card * form η (P x) w - c x.2 * ((1 + η) * (lo η x.1 ^ 2 * wd η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + HCone.nrm h * L) / p ≤ HCone.ip h (𝒥.comb (line E α γ s) (P x)) := by
    intro x
    have split : P x + (b + ∑ y ∈ Finset.univ.erase x, P y) = w := by
      rw [hw, add_left_comm, Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have rest : ∀ l m, gap α γ (b + ∑ y ∈ Finset.univ.erase x, P y) l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((lo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [gap_add, hb, gap_sum, P, gap_smul, gap_phi hne, zero_add]
    have := part_bound 𝒥 hE hne hK hη hη' x.1 x.2 (hl _ x.1.2) (hc x.2) (fun l m => by rw [rest]; positivity)
      (by
        rw [rest]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [ite_eq_right fun e => Finset.ne_of_mem_erase hy (Prod.ext e.1.symm (Fin.ext e.2.symm))]
        simp) hT s
    dsimp only at this
    rwa [split] at this
  have total := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => parts x
  have norm : form η w w = form η b w + ∑ x, form η (P x) w := by
    nth_rw 1 [hw]
    rw [form_add_left, form_sum_left]
  have deg : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (lo η x.1 ^ 2 * wd η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * wd η) := by
    rw [Fintype.sum_prod_type_right, Finset.sum_mul, ← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, deg, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at total
  have F1 := inner_comb_superadditive 𝒥 (unif_line hE hne s) Finset.univ b P h
  rw [← hw] at F1
  have := const_bound 𝒥 hE hne hb w T s
  rw [norm, mul_add]
  linarith

theorem nrm_spread_le (hη : 0 < η) (hη' : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ hi η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : HCone.nrm (𝒥.comb E (spread η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (nrm_comb_le 𝒥 hE (wd_nonneg hη hη') (wd_le_one hη hη') _).trans ?_
  gcongr
  have windows : ∑ l : Λ, lo η l ≤ Λ.card * L := by
    rw [Finset.sum_coe_sort Λ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (lo_le_hi hη (hl x hx).1).trans (hl x hx).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left windows (by positivity))
  simp only [Fintype.sum_prod_type, spread, NNReal.coe_mul, coe_lo hη' fun x hx => (hl x hx).1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

omit hE

theorem card_mul_nonneg (hη : 0 < η) (hη' : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ hi η x ≤ L) :
    0 ≤ Λ.card * L := by
  rw [← nsmul_eq_mul]
  refine (Finset.sum_nonneg fun x hx => (lo_pos hη' (hl x hx).1).le).trans ?_
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (lo_le_hi hη (hl x hx).1).trans (hl x hx).2

theorem error_le {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (hmL : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ p.cast_nonneg
  calc _ = 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + H * (m * L)) := by ring
    _ ≤ 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + k * (n * (S * (m * L))) * (m * L)) := by gcongr
    _ = 2 * n * k * ((2 + 2 * n) * m + n * S * m ^ 2) * L ^ 2 := by ring
    _ ≤ 2 * n * k * ((2 + 2 * n) * (m + 1) ^ 2 + n * S * (m + 1) ^ 2) * L ^ 2 := by
      gcongr <;> nlinarith
    _ = _ := by ring

end AbcFoundations.Heights.JetTiling
