module

public import AbcConjecture.Foundations.Tiling.FormalSums.Attachment

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.FormalSums.Sm
open Flat (V1)
variable {H : Hid} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat) {h s G R : ℝ}

def price (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem price_bitTransferBound_pos (R G : ℝ) : 0 < price R G := Real.exp_pos _

theorem price_exp_V1_sub_mul_log_div_le {Q : Type} [Fintype Q] (q : Q → E2) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((V1 (Sum.elim (fun v : oz H.L => H.place h s v) q) - V1 fun v : oz H.L => H.place h s v) *
      Real.log (Fintype.card Bool) / G) ≤ price R G := by
  have h1 : V1 (Sum.elim (fun v : oz H.L => H.place h s v) q) ≤ h + Real.pi * R := by
    refine V1_le_near _ hh hR ?_
    rintro (⟨v, hv⟩ | p)
    · simp only [oz, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩]
    · exact (hq p).imp_right fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩
  have h2 := H.le_intrinsicVolume_endLegs hh s
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [price, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def weightedDirectSum (P : Sm H K') (Z : Sm H K) (h s : ℝ) : WeightedPlacedTensor :=
  ((plainWireSummand H K ⊞ Z).toWeightedTensor h s).addWt .o fun x => (fac P h (lab (plainWireSummand H K) Z h s .o x)).rv F

theorem fac_ne_zero {P : Sm H K'} (hP : (P.toWeightedTensor h h).T ≠ 0) : ∀ m, (fac P h m).T ≠ 0 := by
  rintro (_ | _)
  exacts [triv_ne_zero, hP]

theorem ex_dbl_le {P : Sm H K'} (hP : (P.toWeightedTensor h h).T ≠ 0) (Z : Sm H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (P.dbl K ⊞ Z).ex F h s G ≤ (weightedDirectSum F P Z h s).ex F G * price R G := by
  have h1 := ((WeightedPlacedTensor.img_labelTransfer ((P.dbl K ⊞ Z).toWeightedTensor h s) .o (lab (P.dbl K) Z h s .o) H.d).trans
    (markedAttachment_img_attachment P Z h s).1).ex_le F hG
  have h2 := WeightedPlacedTensor.ex_attach_le F ((plainWireSummand H K ⊞ Z).toWeightedTensor h s) (oz H.L) (lab (plainWireSummand H K) Z h s) (knows _ _ h s) origin_mem_endLegs
    (fac P h) (fac_ne_zero hP) hG
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left (price_exp_V1_sub_mul_log_div_le _ hG hh hR ?_) (WeightedPlacedTensor.ex_nonneg F _ _)))
  rintro ⟨_ | _, v⟩
  · exact v.elim
  · rcases v with _ | _ | _ | l
    exacts [.inl (norm_zero.trans_le hR), .inr rfl, .inr rfl, .inl (hd l)]

theorem le_ex_dbl {P : Sm H K'} (hP : (P.toWeightedTensor h h).T ≠ 0) (Z : Sm H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (weightedDirectSum F P Z h s).ex F G ≤ (P.dbl K ⊞ Z).ex F h s G * price R G := by
  have h1 := WeightedPlacedTensor.le_ex_attach F ((plainWireSummand H K ⊞ Z).toWeightedTensor h s) .o (lab (plainWireSummand H K) Z h s .o) (fac P h) (fac_ne_zero hP) hG
  have h2 := WeightedPlacedTensor.ex_labelTransfer_le F ((P.dbl K ⊞ Z).toWeightedTensor h s) (oz H.L) (lab (P.dbl K) Z h s) (knows _ _ h s) origin_mem_endLegs H.d hG
  exact h1.trans (((markedAttachment_img_attachment P Z h s).2.ex_le F hG).trans (h2.trans
    (mul_le_mul_of_nonneg_left (price_exp_V1_sub_mul_log_div_le _ hG hh hR fun l => .inl (hd l)) (WeightedPlacedTensor.ex_nonneg F _ _))))

theorem wtd_img_of_rv_le {P : Sm H K'} {P' : Sm H K''} (hv : (P.toWeightedTensor h h).rv F ≤ (P'.toWeightedTensor h h).rv F) (Z : Sm H K) :
    (weightedDirectSum F P Z h s).Img (weightedDirectSum F P' Z h s) := by
  refine img_of_pull id (fun v _ _ e => e v rfl) (fun _ => rfl) fun x _ => ?_
  have e := fun g => tot_addWt ((plainWireSummand H K ⊞ Z).toWeightedTensor h s) .o g x
  refine (e _).trans_le (le_of_le_of_eq (add_le_add le_rfl ?_) (e _).symm)
  obtain ⟨a, b, k, x, rfl⟩ := Leg.exists_tuple x
  rcases a with a | a
  exacts [hv, le_rfl]

theorem le_dbl {P : Sm H K'} {P' : Sm H K''} (hP : (P.toWeightedTensor h h).T ≠ 0) (hv : P.ex F h h h ≤ P'.ex F h h h)
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    SummandLe F h s G (price R G ^ 2) (P.dbl K) (P'.dbl K) := by
  intro Z
  have hP' : (P'.toWeightedTensor h h).T ≠ 0 := fun h0 => (WeightedPlacedTensor.ex_pos F h hP).not_ge (hv.trans_eq (ite_eq_left h0))
  have hv' : (P.toWeightedTensor h h).rv F ≤ (P'.toWeightedTensor h h).rv F := by
    rwa [ex, ex, WeightedPlacedTensor.ex, WeightedPlacedTensor.ex, ite_eq_right hP, ite_eq_right hP', Real.exp_le_exp,
      div_le_div_iff_of_pos_right hh] at hv
  have h1 := ex_dbl_le F (s := s) hP Z hG hh.le hR hd
  have h2 := ((wtd_img_of_rv_le F (s := s) hv' Z).ex_le F hG).trans (le_ex_dbl F hP' Z hG hh.le hR hd)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (price_bitTransferBound_pos R G).le).trans_eq ?_)
  ring

end AbcFoundations.Tiling.FormalSums.Sm
