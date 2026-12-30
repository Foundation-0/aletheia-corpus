module

public import AbcConjecture.Foundations.Tiling.FormalSums.Swap
public import AbcConjecture.Foundations.Tiling.FormalSums.Values

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.FormalSums.Sm
variable {H : Hid} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

omit [Fintype K] in
theorem res_left_comm (A B C : Sm H K) : (A ⊞ B ⊞ C).Res (B ⊞ A ⊞ C) :=
  .of_maps (Sum.elim (.inr ∘ .inl) (Sum.map id .inr)) (Sum.elim (.inr ∘ .inl) (Sum.map id .inr))
    (by rintro (_ | _ | _) (_ | _ | _) <;> rfl) (by rintro (_ | _ | _) <;> exact le_rfl)

theorem SummandLe.iterate {A B C : Sm H K} (h₁ : SummandLe F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c) (hG : 0 < G) (n : ℕ) :
    SummandLe F h s G (c ^ n) (copies (Fin n) A ⊞ C) (copies (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (Res.add_right (A := copies (Fin 0) A) (B := copies (Fin 0) B) (.of_maps (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0)
      fun a => a.1.elim0) C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hn' := mul_nonneg hn hc
    have step : SummandLe F h s G (c ^ n * c) (A ⊞ copies (Fin n) A ⊞ C) (B ⊞ copies (Fin n) B ⊞ C) :=
      (((ih.add_left A hn hG).trans_res (res_left_comm _ _ _) hn hG).trans (h₁.add_left _ hc hG) hn).trans_res
        (res_left_comm _ _ _) hn' hG
    rw [pow_succ]
    refine ((copies_res A _ (finSuccEquiv n).injective).add_right C).trans_le ?_ hG
    refine ((copies_option_res A).add_right C).trans_le ((res_assoc _ _ _).trans_le ?_ hG) hG
    refine SummandLe.trans_res ?_ ((copies_res B _ (finSuccEquiv n).symm.injective).add_right C) hn' hG
    exact (step.trans_res (res_assoc' _ _ _) hn' hG).trans_res ((res_copies_option B).add_right C) hn' hG

variable [Nonempty K] {Y : Sm H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem le_step (k₀ : K) (hY : (full H K).Res Y) (hg : Y.ex F h h h ≤ (Y.sub J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    SummandLe F h s G (price R G ^ 2) (full H K ⊞ (Y.sub J).dbl K) ((Y.sub J ⊞ (pt H k₀ g).dbl K) ⊞ (Y.sub J).dbl K) := by
  have hc : 0 ≤ price R G ^ 2 := sq_nonneg _
  have h0 : (Y.toWeightedTensor h h).T ≠ 0 := fun e =>
    (Real.exp_pos _).not_ge (((le_ex_full F hh hh.le).trans (hY.ex_le F hh)).trans_eq (ite_eq_left e))
  have hv : Y.ex F h h h ≤ (Y.sub J ⊞ pt H k₀ g).ex F h h h :=
    hg.trans (ex_pt F k₀ g hh ▸ le_ex_add F (Y.sub J) (pt H k₀ g) hh le_rfl)
  have h1 : SummandLe F h s G (price R G ^ 2) (Y.dbl K) ((pt H k₀ g).dbl K ⊞ (Y.sub J).dbl K) :=
    ((le_dbl F h0 hv hG hh hR hd).trans_res (dbl_add_res _ _) hc hG).trans_res (res_comm _ _) hc hG
  have h2 := (frob Y J hG).trans (h1.add_right (Y.sub J) hc hG) zero_le_one
  rw [one_mul] at h2
  exact (hY.add_right _).trans_le ((h2.trans_res (res_comm _ _) hc hG).trans_res (res_assoc' _ _ _) hc hG) hG

theorem stage (hY : (full H K).Res Y) (hg : Y.ex F h h h ≤ (Y.sub J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G) (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤ (price R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.sub J).ex F h s G + Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.sub J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hG0 : 0 < G := by nlinarith [Real.pi_pos]
  have hV := (H.V1_place_le hh.le hs hR hd).trans hG
  have key := (le_step (s := s) k₀ hY hg hG0 hh hR hd).iterate (sq_nonneg _) hG0 (n + 1) ((Y.sub J).dbl K)
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
  have low : Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (copies (Fin (n + 1)) (full H K)).ex F h s G := by
    rw [ex_copies F _ hG0 hh.le, hcard]
    exact mul_le_mul_of_nonneg_left (le_ex_full F hG0 (hh.le.trans hs)) (Real.exp_pos _).le
  have hD := ex_dbl_le_mul (K := K) F (Y.sub J) hG0 hs
  have hp := ex_dbl_le_mul (K := K) F (pt H k₀ g) hG0 hs
  rw [ex_pt F k₀ g hG0] at hp
  have hX := (ex_add_le F (Y.sub J) ((pt H k₀ g).dbl K) hG0 hV).trans (add_le_add le_rfl hp)
  have hC := mul_le_mul_of_nonneg_left hX (Real.exp_pos (h * Real.log (n + 1) / G)).le
  rw [← hcard, ← ex_copies F _ hG0 hh.le, hcard] at hC
  refine low.trans ((((res_left _ _).ex_le F hG0).trans ((res_left _ _).ex_le F hG0)).trans (key.trans ?_))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  refine (ex_add_le F _ _ hG0 hV).trans ((add_le_add (ex_add_le F _ _ hG0 hV) le_rfl).trans ?_)
  linarith

end AbcFoundations.Tiling.FormalSums.Sm
