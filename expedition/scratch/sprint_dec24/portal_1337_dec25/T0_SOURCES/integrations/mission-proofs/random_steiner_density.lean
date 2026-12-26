-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeMulticolorSteinerSails.Proof_random_steiner_density.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeMulticolorSteinerSails

open Prove2MeMulticolorSteinerSails

open scoped BigOperators

namespace Prove2MeMulticolorSteinerSails.Proof_random_steiner_density

open Finset renaming univ → zA,mem_filter → zC,mem_univ → zF,sum_le_sum → zG,range → zI,sum_congr → zJ,mem_insert → zK,mem_singleton → zL,card_le_card → zM,sum_const → zN,mul_sum → zQ,card_univ → zR,card_union_le → zS,mem_union_left → zU,mem_biUnion → zV,sum_add_distrib → zW,card_filter → zZ,mem_inter → qA,mem_erase → qB,coe_filter → qC,sum_comm → qD,mem_sdiff → qE,mem_union_right → qF,mem_image → qG,disjoint_left → qH,mem_map → qI,mem_union → qJ,card_le_card_of_injOn → qK,card_map → qM,mem_powersetCard → qN,sum_filter → qO,mem_sigma → qP,card_pair → qS,card_biUnion_le_card_mul → qT,sum_sub_distrib → qU,card_pos → qX,card_erase_of_mem → qY,card_le_two → wA,one_lt_card → wB,sum_nonneg → wC,mem_range → wG,mem_coe → wJ,card_insert_of_notMem → wK,card_powersetCard → wM,card_eq_three → wN,card_image_le → wR,card_biUnion → wU,insert_subset → wV,sum_sigma' → wW,insert_erase → wX,mem_offDiag → wY,mem_of_mem_erase → vF,card_sdiff_add_card_eq_card → vG,card_bij → vH,filter_subset → vI,erase_insert → vK,offDiag_card → vL,eq_of_subset_of_card_le → vM,card_range → vN,card_filter_add_card_filter_not → vO,card_image_of_injective → vS,card_le_univ → vV,inter_self → vW,sum_pos → vX,sum_div → vY,card_sdiff_of_subset → vZ,sum_range_succ → kA,sum_mul → kC,prod_pos → kD,union_empty → kE,card_image_of_injOn → kJ,card_le_one → kK,pair_comm → kN,insert_comm → kO,card_product → kS,mem_compl → kU,subset_univ → kV,sdiff_insert → kW,sum_bij' → kX,mem_insert_self → kY,erase_subset → kZ,empty_subset → jA,prod_nonneg → jB,disjoint_right → jC,card_singleton → jE,filter_filter → jG,sum_le_sum_of_subset_of_nonneg → jI,prod_congr → jN,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow → jO,bipartiteAbove → jP,bipartiteBelow → jQ,all_card_le_biUnion_card_iff_exists_injective → jR,sum_mul_sum → jT,exists_subset_card_eq → jV,card_union_of_disjoint → jX,not_disjoint_iff → jY
open Real renaming log → zB,exp → zE,log_mul → qQ,exp_le_exp → qR,exp_pos → qV,exp_add → qZ,log_pow → wE,exp_log → wF,log_div → wL,exp_neg → wO,rpow_one → wP,log_le_log → vA,log_nonneg → vC,exp_nat_mul → vD,rpow_natCast → vE,log_le_sub_one_of_pos → vJ,rpow_add → vQ,rpow_pos_of_pos → vR,add_one_le_exp → kB,rpow_mul → kF,one_le_rpow → kG,rpow_add_one → kH,abs_exp_sub_one_sub_id_le → jH,norm_of_nonneg → jJ,rpow_le_one_of_one_le_of_nonpos → jL
open Nat renaming card → zD,card_eq_fintype_card → zO,mul_le_mul_right → zT,card_congr → zY,cast_nonneg → qL,mul_le_mul_left → wD,add_le_add → wQ,zero_le → wZ,add_le_add_left → vB,cast_le → vP,floor_le → kI,mul_add → kM,card_le_card_of_injective → kR,le_of_mul_le_mul_right → jD,add_one_mul_choose_eq → jF,add_sub_cancel' → jK,lt_floor_add_one → jM,add_le_add_right → jU,div_le_div_right → jZ
open Fintype renaming card → zH,card_subtype → zP,card_fin → zX,card_sum → kP,card_prod → kQ,card_coe → jW
open Equiv renaming apply_symm_apply → qW,ofBijective → wH,symm_apply_apply → wI,subtypeEquiv → wS,addLeft → wT,subtypeEquivRight → vT,addRight → vU,prodComm → kL,coe_addLeft → kT,eq_symm_apply → jS
def Dens {n : ℕ} (F : System n) (u a : ℝ) : Prop :=
  ∀ U : Finset (Fin n),u * n ≤ (U.card : ℝ) →
    a * (n : ℝ)^2 ≤ ((F.filter (fun B => B ⊆ U)).card : ℝ)
def bl {n t : ℕ} {F : System n} (color : Block F → Fin t) (U : Finset (Fin n)) (c : Fin t) :
    Finset (Block F) :=
  zA.filter (fun B => B.val ⊆ U ∧ color B = c)
def dg {n t : ℕ} {F : System n} (color : Block F → Fin t) (U : Finset (Fin n)) (c : Fin t)
    (p : Fin n) : Finset (Block F) :=
  (bl color U c).filter (fun B => p ∈ B.val)
def nbr {n t : ℕ} {F : System n} (color : Block F → Fin t) (U : Finset (Fin n)) (c : Fin t)
    (p : Fin n) : Finset (Fin n) :=
  zA.filter (fun x => x ≠ p ∧ ∃ B ∈ bl color U c,p ∈ B.val ∧ x ∈ B.val)
lemma exists_other {n : ℕ} {F : System n} (hF : Linear F) (B : Block F) (p : Fin n) :
    ∃ x ∈ B.val,x ≠ p:=by
  have h : 1 < B.val.card:=by rw [hF.1 B.val B.2]; norm_num
  exact Finset.exists_mem_ne h p
lemma block_eq {n : ℕ} {F : System n} (hF : Linear F) (B D : Block F) {p x : Fin n}
    (hx : x ≠ p) (h1 : p ∈ B.val) (h2 : x ∈ B.val) (h3 : p ∈ D.val) (h4 : x ∈ D.val) : B = D:=by
  by_contra hne
  have h:=hF.2 B.val B.2 D.val D.2 (fun h => hne (Subtype.ext h))
  have : 1 < (B.val ∩ D.val).card :=
    wB.2 ⟨x,by simp [h2,h4],p,by simp [h1,h3],hx⟩
  omega
lemma dg_le_nbr {n t : ℕ} {F : System n} (hF : Linear F) (color : Block F → Fin t)
    (U : Finset (Fin n)) (c : Fin t) (p : Fin n) :
    (dg color U c p).card ≤ (nbr color U c p).card:=by
  choose f hf1 hf2 using fun B : Block F => exists_other hF B p
  apply qK f
  · intro B hB
    simp only [dg,qC,Set.mem_setOf_eq] at hB
    simp only [nbr,qC,Set.mem_setOf_eq,zF,true_and]
    exact ⟨hf2 B,B,hB.1,hB.2,hf1 B⟩
  · intro B hB D hD h
    simp only [dg,qC,Set.mem_setOf_eq] at hB hD
    exact block_eq hF B D (hf2 B) hB.2 (hf1 B) hD.2 (h ▸ hf1 D)
lemma sum_dg_le {n t : ℕ} {F : System n} (hF : Linear F) (color : Block F → Fin t)
    (U : Finset (Fin n)) (S : Finset (Fin t)) (p : Fin n) :
    ∑ c ∈ S,(dg color U c p).card ≤ n:=by
  rw [← wU]
  · choose f hf1 hf2 using fun B : Block F => exists_other hF B p
    have : (S.biUnion fun c => dg color U c p).card ≤ (zA : Finset (Fin n)).card:=by
      apply qK f
      · intro B hB; simp
      · intro B hB D hD h
        simp only [dg,Finset.coe_biUnion,Set.mem_iUnion,qC,
          Set.mem_setOf_eq] at hB hD
        obtain ⟨_,_,_,hB⟩:=hB
        obtain ⟨_,_,_,hD⟩:=hD
        exact block_eq hF B D (hf2 B) hB (hf1 B) hD (h ▸ hf1 D)
    simpa using this
  · intro c _ c' _ hne
    rw [Function.onFun,qH]
    intro B h1 h2
    simp only [dg,bl,zC] at h1 h2
    exact hne (h1.1.2.2.symm.trans h2.1.2.2)
lemma sum_bl {n t : ℕ} {F : System n} (color : Block F → Fin t) (U : Finset (Fin n)) :
    ∑ c,(bl color U c).card = (F.filter (fun B => B ⊆ U)).card:=by
  rw [← wU]
  · apply vH (fun B _ => B.val)
    · intro B hB
      simp only [bl,zV,zC] at hB
      obtain ⟨_,_,_,h,_⟩:=hB
      exact zC.2 ⟨B.2,h⟩
    · intro B _ D _ h; exact Subtype.ext h
    · intro B hB
      rw [zC] at hB
      exact ⟨⟨B,hB.1⟩,by simp [bl,hB.2],rfl⟩
  · intro c _ c' _ hne
    rw [Function.onFun,qH]
    intro B h1 h2
    simp only [bl,zC] at h1 h2
    exact hne (h1.2.2.symm.trans h2.2.2)
lemma bl_le_sum_dg {n t : ℕ} {F : System n} (hF : Linear F) (color : Block F → Fin t)
    (U : Finset (Fin n)) (c : Fin t) :
    (bl color U c).card ≤ ∑ p,(dg color U c p).card:=by
  have h : ∑ p,(dg color U c p).card = ∑ B ∈ bl color U c,B.val.card:=by
    simp only [dg,zZ]
    rw [qD]
    apply zJ rfl
    intro B _
    simp
  rw [h,Finset.card_eq_sum_ones]
  apply zG
  intro B _
  rw [hF.1 B.val B.2]; norm_num
lemma sail_of_nbr {n t : ℕ} {F : System n} (color : Block F → Fin t)
    (U : Finset (Fin n)) (c : Fin t) (p : Fin n) (hp : (nbr color U c p).Nonempty)
    (D : Block F) (hD : D ∈ bl color (nbr color U c p) c) : Sail color U p D:=by
  simp only [bl,zC,zF,true_and] at hD
  have key : ∀ x ∈ nbr color U c p,x ≠ p ∧ ∃ B : Block F,(B.val ⊆ U ∧ color B = c) ∧
      p ∈ B.val ∧ x ∈ B.val:=by
    intro x hx
    simpa [nbr,bl] using hx
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨x,hx⟩:=hp
    obtain ⟨_,B,h1,h2,h3⟩:=key x hx
    exact h1.1 h2
  · intro h; exact (key p (hD.1 h)).1 rfl
  · intro x hx
    obtain ⟨_,B,h1,h2,h3⟩:=key x (hD.1 hx)
    exact h1.1 h3
  · intro x hx
    obtain ⟨_,B,h1,h2,h3⟩:=key x (hD.1 hx)
    exact ⟨B,h2,h3,h1.1,h1.2.trans hD.2.symm⟩
lemma sail_mono {n t : ℕ} {F : System n} (color : Block F → Fin t)
    {U V : Finset (Fin n)} (h : U ⊆ V) : sailCount color U ≤ sailCount color V:=by
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro ⟨p,D⟩ ⟨h1,h2,h3,h4⟩
  refine ⟨h h1,h2,h3.trans h,fun x hx => ?_⟩
  obtain ⟨B,a,b,c,d⟩:=h4 x hx
  exact ⟨B,a,b,c.trans h,d⟩
lemma sail_count_ge {n t : ℕ} {F : System n} (color : Block F → Fin t)
    (U : Finset (Fin n)) (R : Finset (Fin n)) (e : ℝ)
    (h : ∀ p ∈ R,∃ S : Finset (Block F),e ≤ (S.card : ℝ) ∧ ∀ D ∈ S,Sail color U p D) :
    (R.card : ℝ) * e ≤ (sailCount color U : ℝ):=by
  classical
  choose! S h1 h2 using h
  have h3 : (R.sigma S).card ≤ sailCount color U:=by
    unfold sailCount
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun z => (z.1,z.2)) _ _ (Set.toFinite _)
    · rintro ⟨p,D⟩ hz
      simp only [Finset.coe_sigma,Set.mem_sigma_iff,wJ] at hz
      exact h2 p hz.1 D hz.2
    · rintro ⟨p,D⟩ _ ⟨q,E⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩:=h
      rfl
  rw [Finset.card_sigma] at h3
  calc (R.card : ℝ) * e = ∑ p ∈ R,e:=by simp
    _ ≤ ∑ p ∈ R,((S p).card : ℝ):=zG h1
    _ ≤ _:=by exact_mod_cast h3
lemma det_step (t : ℕ) (ht : 1 ≤ t) (a : ℝ → ℝ) (ha : ∀ u,0 < u → 0 < a u) (k : ℕ) :
    ∀ d : ℝ,0 < d → ∃ η : ℝ,0 < η ∧ ∃ S : Finset ℝ,(∀ u ∈ S,0 < u) ∧
      ∀ n : ℕ,1 ≤ n → ∀ F : System n,Linear F → (∀ u ∈ S,Dens F u (a u)) →
      ∀ color : Block F → Fin t,∀ T : Finset (Fin t),T.card + k = t →
      ∀ U : Finset (Fin n),d * n ≤ (U.card : ℝ) →
      (∀ c ∈ T,((bl color U c).card : ℝ) ≤ η * (n : ℝ)^2) →
      η * (n : ℝ)^3 ≤ (sailCount color U : ℝ):=by
  have ht' : (0 : ℝ) < t:=by exact_mod_cast ht
  induction k with
  | zero =>
    intro d hd
    refine ⟨a d / (2 * t),div_pos (ha d hd) (by positivity),{d},by simpa using hd,?_⟩
    intro n hn F hF hS color T hT U hU hb
    exfalso
    have hn' : (0 : ℝ) < n:=by exact_mod_cast hn
    have h1:=hS d (by simp) U hU
    have hTu : T = zA:=by
      rw [← Finset.card_eq_iff_eq_univ]; simpa using hT
    subst hTu
    rw [← sum_bl color U] at h1
    push_cast at h1
    have h2 : ∑ c,((bl color U c).card : ℝ) ≤ ∑ c : Fin t,a d / (2 * t) * (n : ℝ)^2 :=
      zG hb
    rw [zN,zR,zX,nsmul_eq_mul] at h2
    have h3 : (t : ℝ) * (a d / (2 * t) * (n : ℝ)^2) = a d * n^2 / 2:=by field_simp
    have h4 : 0 < a d * (n : ℝ)^2:=mul_pos (ha d hd) (by positivity)
    linarith
  | succ k ih =>
    intro d hd
    have had:=ha d hd
    obtain ⟨η',hη',S,hS0,hS⟩:=ih (a d / (4 * t)) (by positivity)
    refine ⟨min (min η' (a d / 2 * η')) (a d / (4 * t)),by positivity,insert d S,?_,?_⟩
    · intro u hu
      rcases zK.1 hu with rfl | hu
      · exact hd
      · exact hS0 u hu
    intro n hn F hF hD color T hT U hU hb
    have hn' : (0 : ℝ) < n:=by exact_mod_cast hn
    set η:=min (min η' (a d / 2 * η')) (a d / (4 * t)) with hη
    have e1 : η ≤ η':=(min_le_left _ _).trans (min_le_left _ _)
    have e2 : η ≤ a d / 2 * η':=(min_le_left _ _).trans (min_le_right _ _)
    have e3 : η ≤ a d / (4 * t):=min_le_right _ _
    by_cases hdone : η' * (n : ℝ)^3 ≤ (sailCount color U : ℝ)
    · exact le_trans (by gcongr) hdone
    have h1:=hD d (by simp) U hU
    rw [← sum_bl color U,← Finset.sum_add_sum_compl T] at h1
    push_cast at h1
    have h2 : ∑ c ∈ T,((bl color U c).card : ℝ) ≤ a d * n^2 / 4:=by
      calc ∑ c ∈ T,((bl color U c).card : ℝ) ≤ ∑ c ∈ T,a d / (4 * t) * (n : ℝ)^2 :=
            zG fun c hc => (hb c hc).trans (by gcongr)
        _ = T.card * (a d / (4 * t) * (n : ℝ)^2):=by simp
        _ ≤ t * (a d / (4 * t) * (n : ℝ)^2):=by
            gcongr
            have : T.card ≤ t:=by omega
            exact_mod_cast this
        _ = _:=by field_simp
    have h3 : ∑ c ∈ Tᶜ,((bl color U c).card : ℝ) ≤
        ∑ p : Fin n,∑ c ∈ Tᶜ,((dg color U c p).card : ℝ):=by
      rw [qD]
      apply zG
      intro c _
      exact_mod_cast bl_le_sum_dg hF color U c
    classical
    let R : Finset (Fin n):=zA.filter
      (fun p => ∃ c ∈ Tᶜ,a d / (4 * t) * n ≤ ((dg color U c p).card : ℝ))
    have h4 : ∑ p : Fin n,∑ c ∈ Tᶜ,((dg color U c p).card : ℝ) ≤
        ∑ p : Fin n,((if p ∈ R then (n : ℝ) else 0) + a d * n / 4):=by
      apply zG
      intro p _
      by_cases hp : p ∈ R
      · rw [if_pos hp]
        have : ∑ c ∈ Tᶜ,((dg color U c p).card : ℝ) ≤ n:=by
          exact_mod_cast sum_dg_le hF color U Tᶜ p
        have : 0 < a d * n / 4:=by positivity
        linarith
      · rw [if_neg hp,zero_add]
        have hp' : ∀ c ∈ Tᶜ,((dg color U c p).card : ℝ) ≤ a d / (4 * t) * n:=by
          intro c hc
          by_contra hcon
          exact hp (zC.2 ⟨zF _,c,hc,(not_le.1 hcon).le⟩)
        calc ∑ c ∈ Tᶜ,((dg color U c p).card : ℝ) ≤ ∑ c ∈ Tᶜ,a d / (4 * t) * (n : ℝ) :=
              zG hp'
          _ = (Tᶜ).card * (a d / (4 * t) * (n : ℝ)):=by simp
          _ ≤ t * (a d / (4 * t) * (n : ℝ)):=by
              gcongr
              have : (Tᶜ).card ≤ t:=by
                simpa using vV (Tᶜ)
              exact_mod_cast this
          _ = _:=by field_simp
    have h5 : ∑ p : Fin n,((if p ∈ R then (n : ℝ) else 0) + a d * n / 4) =
        R.card * n + n * (a d * n / 4):=by
      rw [zW]
      simp
    have h6 : a d / 2 * n ≤ R.card:=by
      have : a d / 2 * n * n ≤ R.card * n:=by nlinarith
      exact le_of_mul_le_mul_right this hn'
    have h7:=sail_count_ge color U R (η' * (n : ℝ)^2) (by
      intro p hp
      obtain ⟨_,c,hc,hcp⟩:=zC.1 hp
      have hN : a d / (4 * t) * n ≤ ((nbr color U c p).card : ℝ) :=
        hcp.trans (by exact_mod_cast dg_le_nbr hF color U c p)
      have hNe : (nbr color U c p).Nonempty:=by
        rw [← qX]
        have : (0 : ℝ) < (nbr color U c p).card:=lt_of_lt_of_le (by positivity) hN
        exact_mod_cast this
      have hNU : nbr color U c p ⊆ U:=by
        intro x hx
        simp only [nbr,bl,zC,zF,true_and] at hx
        obtain ⟨_,B,h1,h2,h3⟩:=hx
        exact h1.1 h3
      refine ⟨bl color (nbr color U c p) c,?_,fun D hD => sail_of_nbr color U c p hNe D hD⟩
      by_contra hcon
      apply hdone
      have := hS n hn F hF (fun u hu => hD u (Finset.mem_insert_of_mem hu)) color (insert c T)
        (by rw [wK (kU.1 hc)]; omega)
        (nbr color U c p) hN (by
          intro c' hc'
          rcases zK.1 hc' with rfl | hc'
          · exact (not_le.1 hcon).le
          · refine le_trans ?_ ((hb c' hc').trans (by gcongr))
            have : (bl color (nbr color U c p) c').card ≤ (bl color U c').card:=by
              apply zM
              intro B hB
              simp only [bl,zC,zF,true_and] at hB ⊢
              exact ⟨hB.1.trans hNU,hB.2⟩
            exact_mod_cast this)
      exact this.trans (by exact_mod_cast sail_mono color hNU))
    calc η * (n : ℝ)^3 ≤ a d / 2 * η' * (n : ℝ)^3:=by gcongr
      _ = (a d / 2 * n) * (η' * (n : ℝ)^2):=by ring
      _ ≤ R.card * (η' * (n : ℝ)^2):=by gcongr
      _ ≤ _:=h7
lemma det (t : ℕ) (ht : 1 ≤ t) (a : ℝ → ℝ) (ha : ∀ u,0 < u → 0 < a u) (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ,0 < c ∧ ∃ S : Finset ℝ,(∀ u ∈ S,0 < u) ∧
      ∀ n : ℕ,1 ≤ n → ∀ F : System n,Linear F → (∀ u ∈ S,Dens F u (a u)) →
        HasDensity (t:=t) F δ c:=by
  obtain ⟨η,h0,S,h1,h2⟩:=det_step t ht a ha t δ hδ
  refine ⟨η,h0,S,h1,fun n hn F hF hS color W hW => ?_⟩
  exact h2 n hn F hF hS color ∅ (by simp) W hW (by simp)
def avail {n : ℕ} (A : System n) : Finset (Finset (Fin n)) :=
  ((zA : Finset (Fin n)).powersetCard 3).filter (fun T => ∀ B ∈ A,(T ∩ B).card ≤ 1)
noncomputable def ZZ {n : ℕ} (w : Finset (Fin n) → ℝ) (A : System n) : ℝ:=∑ T ∈ avail A,w T
noncomputable def Phi {n : ℕ} (w : Finset (Fin n) → ℝ) (F : System n) : ℕ → System n → ℝ
  | 0,_ => 1
  | m+1,A => ∑ T ∈ F \ A,(ZZ w A)⁻¹ * Phi w F m (insert T A)
lemma sdiff_eq_avail {n : ℕ} {F A : System n} (hF : Linear F) (hA : A ⊆ F) :
    F \ A = (avail A).filter (fun T => T ∈ F):=by
  ext T
  simp only [avail,qE,zC,qN,
    kV,true_and]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨⟨hF.1 T h1,fun B hB => hF.2 T h1 B (hA hB) (fun h => h2 (h ▸ hB))⟩,h1⟩
  · rintro ⟨⟨h1,h2⟩,h3⟩
    refine ⟨h3,fun h => ?_⟩
    have:=h2 T h
    rw [vW] at this
    omega
lemma sdiff_insert_card {n : ℕ} {F A : System n} {m : ℕ} (h : (F \ A).card = m + 1)
    {T : Finset (Fin n)} (hT : T ∈ F \ A) : (F \ insert T A).card = m:=by
  rw [kW,qY hT,h]; rfl
lemma phi_upper {n : ℕ} (w : Finset (Fin n) → ℝ) (hw : ∀ T,0 ≤ w T) (m : ℕ) :
    ∀ (A : System n) (𝓑 : Finset (System n)),
      (∀ F ∈ 𝓑,A ⊆ F ∧ Linear F ∧ (F \ A).card = m) →
      ∑ F ∈ 𝓑,(∏ T ∈ F \ A,w T) * Phi w F m A ≤ 1:=by
  induction m with
  | zero =>
    intro A 𝓑 h
    have h1 : ∀ F ∈ 𝓑,F = A:=by
      intro F hF
      obtain ⟨h1,_,h2⟩:=h F hF
      rw [Finset.card_eq_zero,Finset.sdiff_eq_empty_iff_subset] at h2
      exact Finset.Subset.antisymm h2 h1
    have h2 : 𝓑 ⊆ {A}:=fun F hF => by simp [h1 F hF]
    calc ∑ F ∈ 𝓑,(∏ T ∈ F \ A,w T) * Phi w F 0 A = ∑ F ∈ 𝓑,(1 : ℝ):=by
          apply zJ rfl
          intro F hF
          rw [h1 F hF]; simp [Phi]
      _ = (𝓑.card : ℝ):=by simp
      _ ≤ 1:=by exact_mod_cast (zM h2)
  | succ m ih =>
    intro A 𝓑 h
    have h1 : ∀ F ∈ 𝓑,(∏ T ∈ F \ A,w T) * Phi w F (m+1) A =
        ∑ T ∈ avail A,if T ∈ F then
          (ZZ w A)⁻¹ * w T * ((∏ T' ∈ F \ insert T A,w T') * Phi w F m (insert T A)) else 0:=by
      intro F hF
      obtain ⟨hAF,hlin,hc⟩:=h F hF
      rw [← qO,← sdiff_eq_avail hlin hAF,Phi,zQ]
      apply zJ rfl
      intro T hT
      rw [kW,← Finset.mul_prod_erase _ _ hT]
      ring
    rw [zJ rfl h1,qD]
    have h2 : ∀ T ∈ avail A,(∑ F ∈ 𝓑,if T ∈ F then
          (ZZ w A)⁻¹ * w T * ((∏ T' ∈ F \ insert T A,w T') * Phi w F m (insert T A)) else 0)
          ≤ (ZZ w A)⁻¹ * w T:=by
      intro T hT
      rw [← qO,← zQ]
      have hZ : 0 ≤ ZZ w A:=wC fun T _ => hw T
      have:=ih (insert T A) (𝓑.filter (fun F => T ∈ F)) (by
        intro F hF
        rw [zC] at hF
        obtain ⟨hAF,hlin,hc⟩:=h F hF.1
        refine ⟨wV hF.2 hAF,hlin,sdiff_insert_card hc ?_⟩
        rw [sdiff_eq_avail hlin hAF,zC]
        exact ⟨hT,hF.2⟩)
      calc _ ≤ (ZZ w A)⁻¹ * w T * 1:=by
            apply mul_le_mul_of_nonneg_left this
            exact mul_nonneg (inv_nonneg.2 hZ) (hw T)
        _ = _:=mul_one _
    refine (zG h2).trans ?_
    rw [← zQ]
    exact inv_mul_le_one
lemma ZZ_pos {n : ℕ} {F A : System n} (w : Finset (Fin n) → ℝ) (hw : ∀ T,0 < w T)
    (hF : Linear F) (hA : A ⊆ F) (h : (F \ A).Nonempty) : 0 < ZZ w A:=by
  apply vX (fun T _ => hw T)
  rw [sdiff_eq_avail hF hA] at h
  exact h.mono (vI _ _)
lemma phi_pos {n : ℕ} {F : System n} (w : Finset (Fin n) → ℝ) (hw : ∀ T,0 < w T)
    (hF : Linear F) (m : ℕ) : ∀ A,A ⊆ F → (F \ A).card = m → 0 < Phi w F m A:=by
  induction m with
  | zero => intro A _ _; simp [Phi]
  | succ m ih =>
    intro A hA hc
    have hne : (F \ A).Nonempty:=by rw [← qX]; omega
    rw [Phi]
    apply vX _ hne
    intro T hT
    exact mul_pos (inv_pos.2 (ZZ_pos w hw hF hA hne))
      (ih _ (wV (qE.1 hT).1 hA) (sdiff_insert_card hc hT))
lemma sum_log_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (z : ℝ) (hz : 0 < z)
    (hx : ∀ i ∈ s,0 < x i) (h : ∑ i ∈ s,x i ≤ s.card * z) :
    ∑ i ∈ s,zB (x i) ≤ s.card * zB z:=by
  have h1 : ∀ i ∈ s,zB (x i) ≤ zB z + (x i / z - 1):=by
    intro i hi
    have:=vJ (div_pos (hx i hi) hz)
    rw [wL (hx i hi).ne' hz.ne'] at this
    linarith
  refine (zG h1).trans ?_
  rw [zW,qU,← vY]
  have : (∑ i ∈ s,x i) / z ≤ s.card:=by rw [div_le_iff₀ hz]; exact h
  simp only [zN,nsmul_eq_mul,mul_one]
  linarith
lemma double_count {α : Type*} [DecidableEq α] (F : Finset α) (i : ℕ) (g : Finset α → ℝ) :
    ∑ A ∈ F.powersetCard i,∑ T ∈ F \ A,g (insert T A) =
      (i + 1) * ∑ A ∈ F.powersetCard (i+1),g A:=by
  have h : ((i : ℝ) + 1) * ∑ A ∈ F.powersetCard (i+1),g A =
      ∑ A ∈ F.powersetCard (i+1),∑ T ∈ A,g A:=by
    rw [zQ]
    apply zJ rfl
    intro A hA
    rw [zN,(qN.1 hA).2,nsmul_eq_mul]
    push_cast; rfl
  rw [h,wW,wW]
  refine kX (fun x _ => ⟨insert x.2 x.1,x.2⟩) (fun x _ => ⟨x.1.erase x.2,x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,T⟩ h
    simp only [qP,qN,qE] at h ⊢
    exact ⟨⟨wV h.2.1 h.1.1,by
      rw [wK h.2.2,h.1.2]⟩,kY _ _⟩
  · rintro ⟨A,T⟩ h
    simp only [qP,qN,qE] at h ⊢
    exact ⟨⟨(kZ _ _).trans h.1.1,by
      rw [qY h.2,h.1.2]; rfl⟩,h.1.1 h.2,Finset.notMem_erase _ _⟩
  · rintro ⟨A,T⟩ h
    simp only [qP,qE] at h
    simp [vK h.2.2]
  · rintro ⟨A,T⟩ h
    simp only [qP] at h
    simp [wX h.2]
  · rintro ⟨A,T⟩ h
    rfl
lemma phi_lower {n : ℕ} {F : System n} (w : Finset (Fin n) → ℝ) (hw : ∀ T,0 < w T)
    (hF : Linear F) (y : ℕ → ℝ) (hy : ∀ m,1 ≤ m → 0 < y m)
    (hZ : ∀ m,1 ≤ m → m ≤ F.card → ∑ A ∈ F.powersetCard (F.card - m),ZZ w A ≤
      (F.card.choose (F.card - m) : ℝ) * y m) (m : ℕ) : m ≤ F.card →
    (F.card.choose (F.card - m) : ℝ) *
      ∑ k ∈ zI m,(zB ((k : ℝ) + 1) - zB (y (k+1))) ≤
      ∑ A ∈ F.powersetCard (F.card - m),zB (Phi w F m A):=by
  induction m with
  | zero => intro _; simp [Phi]
  | succ m ih =>
    intro hm
    have ih':=ih (by omega)
    obtain ⟨i,hi⟩ : ∃ i,F.card = i + (m + 1):=⟨F.card - (m+1),by omega⟩
    have e1 : F.card - (m+1) = i:=by omega
    have e2 : F.card - m = i + 1:=by omega
    have hZ':=hZ (m+1) (by omega) hm
    rw [e1] at hZ' ⊢
    rw [e2] at ih'
    have hm0 : (0 : ℝ) < (m : ℝ) + 1:=by positivity
    have hpt : ∀ A ∈ F.powersetCard i,
        (m + 1 : ℝ) * zB ((m : ℝ) + 1) - (m + 1) * zB (ZZ w A) +
          ∑ T ∈ F \ A,zB (Phi w F m (insert T A)) ≤
        (m + 1) * zB (Phi w F (m+1) A):=by
      intro A hA
      obtain ⟨hAF,hAc⟩:=qN.1 hA
      have hc : (F \ A).card = m + 1:=by
        rw [vZ hAF]; omega
      have hne : (F \ A).Nonempty:=by rw [← qX]; omega
      have hZp:=ZZ_pos w hw hF hAF hne
      have hx : ∀ T ∈ F \ A,0 < Phi w F m (insert T A):=fun T hT =>
        phi_pos w hw hF m _ (wV (qE.1 hT).1 hAF)
          (sdiff_insert_card hc hT)
      have hS:=vX hx hne
      have:=sum_log_le (F \ A) (fun T => Phi w F m (insert T A))
        ((∑ T ∈ F \ A,Phi w F m (insert T A)) / (m+1)) (div_pos hS hm0) hx (by
          rw [hc]; push_cast
          rw [mul_div_cancel₀ _ hm0.ne'])
      rw [hc,wL hS.ne' hm0.ne'] at this
      push_cast at this
      rw [Phi,← zQ,qQ (inv_pos.2 hZp).ne' hS.ne',Real.log_inv]
      linarith
    have hsum:=zG hpt
    rw [zW,qU,
      double_count F i (fun A => zB (Phi w F m A)),← zQ,
      ← zQ] at hsum
    have hlogZ:=sum_log_le (F.powersetCard i) (ZZ w) (y (m+1)) (hy _ (by omega)) (by
        intro A hA
        obtain ⟨hAF,hAc⟩:=qN.1 hA
        apply ZZ_pos w hw hF hAF
        rw [← qX,vZ hAF]; omega) (by
        rw [wM]; exact hZ')
    rw [wM] at hlogZ
    simp only [zN,wM,nsmul_eq_mul] at hsum
    have hch : (F.card.choose (i+1) : ℝ) * (i + 1) = F.card.choose i * (m + 1):=by
      have:=Nat.choose_succ_right_eq F.card i
      rw [show F.card - i = m + 1 by omega] at this
      exact_mod_cast this
    rw [kA]
    set X:=∑ k ∈ zI m,(zB ((k : ℝ) + 1) - zB (y (k+1)))
    have h8 : (F.card.choose i : ℝ) * (m + 1) * X ≤
        (i + 1) * ∑ A ∈ F.powersetCard (i+1),zB (Phi w F m A):=by
      calc (F.card.choose i : ℝ) * (m + 1) * X = (i + 1) * ((F.card.choose (i+1) : ℝ) * X):=by
            rw [← hch]; ring
        _ ≤ _:=by gcongr
    have h9:=mul_le_mul_of_nonneg_left hlogZ hm0.le
    rw [← zQ] at hsum
    apply le_of_mul_le_mul_left _ hm0
    linarith
lemma count_family {n M : ℕ} (w : Finset (Fin n) → ℝ) (hw : ∀ T,0 < w T)
    (y : ℕ → ℝ) (hy : ∀ m,1 ≤ m → 0 < y m) (𝓑 : Finset (System n)) (ω : ℝ)
    (h : ∀ F ∈ 𝓑,Linear F ∧ F.card = M ∧ ω ≤ ∏ T ∈ F,w T ∧
      ∀ m,1 ≤ m → m ≤ M → ∑ A ∈ F.powersetCard (M - m),ZZ w A ≤
        (M.choose (M - m) : ℝ) * y m) :
    (𝓑.card : ℝ) * (ω * zE
      (∑ k ∈ zI M,(zB ((k : ℝ) + 1) - zB (y (k+1))))) ≤ 1:=by
  have h0:=phi_upper w (fun T => (hw T).le) M ∅ 𝓑 (fun F hF => by
    obtain ⟨h1,h2,_⟩:=h F hF
    exact ⟨jA _,h1,by simpa using h2⟩)
  refine le_trans ?_ h0
  rw [← nsmul_eq_mul,← zN]
  apply zG
  intro F hF
  obtain ⟨h1,rfl,h3,h4⟩:=h F hF
  have h5:=phi_lower w hw h1 y hy h4 F.card le_rfl
  simp only [Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,one_mul,
    Finset.powersetCard_zero,Finset.sum_singleton] at h5
  have hp:=phi_pos w hw h1 F.card ∅ (jA _) (by simp)
  rw [Real.le_log_iff_exp_le hp] at h5
  rw [Finset.sdiff_empty]
  apply mul_le_mul h3 h5 (qV _).le
  exact jB fun T _ => (hw T).le
lemma steiner_card {n : ℕ} {F : System n} (hF : Steiner F) : F.card * 6 = n * (n - 1):=by
  have h1 : F.biUnion (fun B => B.offDiag) = (zA : Finset (Fin n)).offDiag:=by
    ext ⟨x,y⟩
    simp only [zV,wY,zF,true_and]
    constructor
    · rintro ⟨B,_,_,_,h⟩; exact h
    · intro h
      obtain ⟨B,hB,hx,hy⟩:=hF.2 x y h
      exact ⟨B,hB,hx,hy,h⟩
  have h2:=congrArg Finset.card h1
  rw [wU,vL] at h2
  · rw [zJ rfl (fun B hB => by rw [vL,hF.1.1 B hB])] at h2
    simp only [zN,smul_eq_mul,zR,zX] at h2
    rw [Nat.mul_sub_one]
    exact h2
  · intro B hB D hD hne
    rw [Function.onFun,qH]
    rintro ⟨x,y⟩ h1 h2
    rw [wY] at h1 h2
    have:=hF.1.2 B hB D hD hne
    have h3 : 1 < (B ∩ D).card:=wB.2
      ⟨x,qA.2 ⟨h1.1,h2.1⟩,y,qA.2 ⟨h1.2.1,h2.2.1⟩,h1.2.2⟩
    omega
lemma exists_blockers {n : ℕ} {F : System n} (hF : Steiner F) (T : Finset (Fin n))
    (hT : T.card = 3) (hTF : T ∉ F) :
    ∃ S ⊆ F,S.card = 3 ∧ ∀ A : System n,T ∈ avail A → Disjoint A S:=by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩:=wN.1 hT
  obtain ⟨B1,h1,h1x,h1y⟩:=hF.2 x y hxy
  obtain ⟨B2,h2,h2x,h2z⟩:=hF.2 x z hxz
  obtain ⟨B3,h3,h3y,h3z⟩:=hF.2 y z hyz
  have key : ∀ B ∈ F,x ∈ B → y ∈ B → z ∈ B → False:=by
    intro B hB hx hy hz
    apply hTF
    have : ({x,y,z} : Finset (Fin n)) = B:=by
      apply vM
      · intro a ha
        simp only [zK,zL] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
      · rw [hT,hF.1.1 B hB]
    rw [this]; exact hB
  have n12 : B1 ≠ B2:=fun h => key B1 h1 h1x h1y (h ▸ h2z)
  have n13 : B1 ≠ B3:=fun h => key B1 h1 h1x h1y (h ▸ h3z)
  have n23 : B2 ≠ B3:=fun h => key B2 h2 h2x (h ▸ h3y) h2z
  refine ⟨{B1,B2,B3},?_,wN.2 ⟨B1,B2,B3,n12,n13,n23,rfl⟩,?_⟩
  · intro B hB
    simp only [zK,zL] at hB
    rcases hB with rfl | rfl | rfl <;> assumption
  · intro A hA
    have hA':=(zC.1 hA).2
    rw [jC]
    intro B hB hBA
    have h4:=hA' B hBA
    have h5 : ∀ a b,a ≠ b → a ∈ ({x,y,z} : Finset (Fin n)) → b ∈ ({x,y,z} : Finset (Fin n)) →
        a ∈ B → b ∈ B → False:=by
      intro a b hab ha hb ha' hb'
      have : 1 < (({x,y,z} : Finset (Fin n)) ∩ B).card:=wB.2
        ⟨a,qA.2 ⟨ha,ha'⟩,b,qA.2 ⟨hb,hb'⟩,hab⟩
      omega
    simp only [zK,zL] at hB
    rcases hB with rfl | rfl | rfl
    · exact h5 x y hxy (by simp) (by simp) h1x h1y
    · exact h5 x z hxz (by simp) (by simp) h2x h2z
    · exact h5 y z hyz (by simp) (by simp) h3y h3z
lemma choose_st (M r m j : ℕ) (h : r + m = M) (hj : j + 1 ≤ M) :
    (M - (j+1)).choose r * M ≤ (M - j).choose r * m:=by
  obtain ⟨N,hN⟩ : ∃ N,M - j = N + 1:=⟨M - j - 1,by omega⟩
  have hN' : M - (j+1) = N:=by omega
  rw [hN,hN']
  have h1:=Nat.choose_mul_succ_eq N r
  have h2 : (N + 1 - r) * M ≤ m * (N + 1):=by
    by_cases hmj : m ≤ j
    · have : N + 1 - r = 0:=by omega
      rw [this]; simp
    · obtain ⟨q,rfl⟩ : ∃ q,m = j + q:=⟨m - j,by omega⟩
      have e1 : N + 1 - r = q:=by omega
      have e2 : N + 1 = r + q:=by omega
      rw [e1,e2,← h]
      nlinarith [wZ (j * r)]
  apply jD _ (Nat.succ_pos N)
  calc N.choose r * M * (N + 1) = N.choose r * (N + 1) * M:=by ring
    _ = (N+1).choose r * ((N + 1 - r) * M):=by rw [h1]; ring
    _ ≤ (N+1).choose r * (m * (N + 1)):=wD _ h2
    _ = (N+1).choose r * m * (N + 1):=by ring
lemma count_disj {α : Type*} [DecidableEq α] (F S : Finset α) (hS : S ⊆ F) (r : ℕ)
    (P : Finset α → Prop) [DecidablePred P] (hP : ∀ A,P A → Disjoint A S) :
    ((F.powersetCard r).filter P).card ≤ (F.card - S.card).choose r:=by
  rw [← vZ hS,← wM]
  apply zM
  intro A hA
  obtain ⟨h1,h2⟩:=zC.1 hA
  rw [qN] at h1 ⊢
  refine ⟨fun a ha => qE.2 ⟨h1.1 ha,fun h => ?_⟩,h1.2⟩
  exact qH.1 (hP A h2) ha h
lemma avg_Z {n : ℕ} {F : System n} (hF : Steiner F) (w : Finset (Fin n) → ℝ)
    (hw0 : ∀ T,0 ≤ w T) (hw1 : ∀ T,w T ≤ 1) (W : ℝ)
    (hW : ∑ T ∈ (zA : Finset (Fin n)).powersetCard 3,w T ≤ W) (m : ℕ) (hm : 1 ≤ m)
    (hmM : m ≤ F.card) :
    ∑ A ∈ F.powersetCard (F.card - m),ZZ w A ≤
      (F.card.choose (F.card - m) : ℝ) * (m + W * ((m : ℝ) / F.card)^3):=by
  have hM : (0 : ℝ) < F.card:=by exact_mod_cast (by omega : 0 < F.card)
  obtain ⟨C,hC⟩ : ∃ C : ℝ,C = (F.card.choose (F.card - m) : ℝ):=⟨_,rfl⟩
  rw [← hC]
  have hC0 : 0 ≤ C:=by rw [hC]; positivity
  have h1 : ∑ A ∈ F.powersetCard (F.card - m),ZZ w A =
      ∑ T ∈ (zA : Finset (Fin n)).powersetCard 3,
        (((F.powersetCard (F.card - m)).filter (fun A => T ∈ avail A)).card : ℝ) * w T:=by
    have : ∀ A : System n,ZZ w A = ∑ T ∈ (zA : Finset (Fin n)).powersetCard 3,
        if T ∈ avail A then w T else 0:=by
      intro A
      rw [ZZ,← qO]
      apply zJ _ (fun _ _ => rfl)
      ext T; simp [avail]
    simp only [this]
    rw [qD]
    apply zJ rfl
    intro T _
    rw [← qO,zN,nsmul_eq_mul]
  have s0:=choose_st F.card (F.card - m) m 0 (by omega) (by omega)
  have s0' : ((F.card - 1).choose (F.card - m) : ℝ) ≤ C * (m / F.card):=by
    rw [mul_div_assoc',le_div_iff₀ hM,hC]
    exact_mod_cast s0
  have h2 : ∀ T ∈ (zA : Finset (Fin n)).powersetCard 3,
      (((F.powersetCard (F.card - m)).filter (fun A => T ∈ avail A)).card : ℝ) * w T ≤
      (if T ∈ F then C * (m / F.card) else 0) + C * ((m : ℝ) / F.card)^3 * w T:=by
    intro T hT
    have hT3:=(qN.1 hT).2
    have hq : 0 ≤ C * ((m : ℝ) / F.card)^3:=by positivity
    by_cases hTF : T ∈ F
    · rw [if_pos hTF]
      have h3:=count_disj F {T} (by simpa using hTF) (F.card - m) (fun A => T ∈ avail A) (by
        intro A hA
        rw [Finset.disjoint_singleton_right]
        intro h
        have:=(zC.1 hA).2 T h
        rw [vW] at this; omega)
      rw [jE] at h3
      have h4 : (((F.powersetCard (F.card - m)).filter (fun A => T ∈ avail A)).card : ℝ) ≤
        C * (m / F.card):=le_trans (by exact_mod_cast h3) s0'
      have h5 : (((F.powersetCard (F.card - m)).filter (fun A => T ∈ avail A)).card : ℝ) * w T ≤
          (((F.powersetCard (F.card - m)).filter (fun A => T ∈ avail A)).card : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (hw1 T) (by positivity)
      have:=mul_nonneg hq (hw0 T)
      linarith
    · rw [if_neg hTF,zero_add]
      apply mul_le_mul_of_nonneg_right _ (hw0 T)
      obtain ⟨S,hS,hS3,hS'⟩:=exists_blockers hF T hT3 hTF
      have h3:=count_disj F S hS (F.card - m) (fun A => T ∈ avail A) hS'
      have hM3 : 3 ≤ F.card:=hS3 ▸ zM hS
      have s1:=choose_st F.card (F.card - m) m 1 (by omega) (by omega)
      have s2:=choose_st F.card (F.card - m) m 2 (by omega) (by omega)
      rw [hS3] at h3
      simp only [Nat.sub_zero,zero_add,Nat.reduceAdd] at s0 s1 s2
      rw [div_pow,mul_div_assoc',le_div_iff₀ (by positivity)]
      have : ((F.powersetCard (F.card - m)).filter (fun A => T ∈ avail A)).card * F.card^3 ≤
          F.card.choose (F.card - m) * m^3:=by
        calc _ ≤ (F.card - 3).choose (F.card - m) * F.card^3:=zT _ h3
          _ = (F.card - 3).choose (F.card - m) * F.card * F.card^2:=by ring
          _ ≤ (F.card - 2).choose (F.card - m) * m * F.card^2:=zT _ s2
          _ = (F.card - 2).choose (F.card - m) * F.card * (m * F.card):=by ring
          _ ≤ (F.card - 1).choose (F.card - m) * m * (m * F.card):=zT _ s1
          _ = (F.card - 1).choose (F.card - m) * F.card * m^2:=by ring
          _ ≤ F.card.choose (F.card - m) * m * m^2:=zT _ s0
          _ = _:=by ring
      rw [hC]
      exact_mod_cast this
  rw [h1]
  refine (zG h2).trans ?_
  rw [zW,← zQ,← qO,zN,
    nsmul_eq_mul]
  have h6 : (((zA : Finset (Fin n)).powersetCard 3).filter (fun T => T ∈ F)).card ≤
      F.card:=zM (fun T hT => (zC.1 hT).2)
  have h6' : ((((zA : Finset (Fin n)).powersetCard 3).filter (fun T => T ∈ F)).card : ℝ) ≤
      F.card:=by exact_mod_cast h6
  have h7 : ((((zA : Finset (Fin n)).powersetCard 3).filter (fun T => T ∈ F)).card : ℝ) *
      (C * (m / F.card)) ≤ F.card * (C * (m / F.card)):=by gcongr
  have h8 : (F.card : ℝ) * (C * (m / F.card)) = C * m:=by field_simp
  have h9 : C * ((m : ℝ) / F.card)^3 * ∑ T ∈ (zA : Finset (Fin n)).powersetCard 3,w T ≤
      C * ((m : ℝ) / F.card)^3 * W:=by gcongr
  linarith
noncomputable def wt {n : ℕ} (U : Finset (Fin n)) (T : Finset (Fin n)) : ℝ :=
  if T ⊆ U then 1/2 else 1
lemma wt_sum {n : ℕ} (U : Finset (Fin n)) :
    ∑ T ∈ (zA : Finset (Fin n)).powersetCard 3,wt U T =
      (n.choose 3 : ℝ) - (U.card.choose 3 : ℝ) / 2:=by
  have h1 : ∀ T : Finset (Fin n),wt U T = 1 - (if T ⊆ U then (1/2 : ℝ) else 0):=by
    intro T; unfold wt; split_ifs <;> norm_num
  have h2 : ((zA : Finset (Fin n)).powersetCard 3).filter (fun T => T ⊆ U) =
      U.powersetCard 3:=by
    ext T; simp [qN,and_comm]
  simp only [h1]
  rw [qU,← qO,h2]
  simp [wM]
  ring
lemma wt_prod {n : ℕ} (U : Finset (Fin n)) (F : System n) :
    ∏ T ∈ F,wt U T = (1/2 : ℝ)^((F.filter (fun B => B ⊆ U)).card):=by
  unfold wt
  rw [← Finset.prod_filter,Finset.prod_const]
lemma sum_log_shift (x : ℝ) (hx : 0 < x) (M : ℕ) :
    ∑ k ∈ zI M,zB ((k : ℝ) + x) ≤
      ((M + x) * zB (M + x) - (M + x)) - (x * zB x - x):=by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [kA]
    have hz : (0 : ℝ) < M + x:=by positivity
    have hz1 : (0 : ℝ) < M + x + 1:=by positivity
    have h1:=Real.one_sub_inv_le_log_of_pos (div_pos hz1 hz)
    rw [wL hz1.ne' hz.ne',inv_div] at h1
    have h2 : (1 : ℝ) - (M + x) / (M + x + 1) = 1 / (M + x + 1):=by field_simp; ring
    rw [h2,div_le_iff₀ hz1] at h1
    push_cast
    rw [show (M : ℝ) + 1 + x = M + x + 1 by ring]
    nlinarith
noncomputable def EE (θ : ℝ) : ℝ:=(1 + θ) * zB (1 + θ) - θ * zB θ
lemma log_sum (C : ℝ) (hC : 0 < C) (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ zI M,zB (1 + C * (((k : ℝ) + 1) / M)^2) ≤
      M * (zB C - 2 + 2 * EE (1 / √C + 1 / M)):=by
  have hM' : (0 : ℝ) < M:=by exact_mod_cast hM
  have hs : 0 < √C:=Real.sqrt_pos.2 hC
  have hs2 : √C ^ 2 = C:=Real.sq_sqrt hC.le
  set θ : ℝ:=1 / √C + 1 / M with hθ
  have hθ0 : 0 < θ:=by positivity
  have h1 : ∀ k ∈ zI M,zB (1 + C * (((k : ℝ) + 1) / M)^2) ≤
      (zB C - 2 * zB M) + 2 * zB (k + M * θ):=by
    intro k _
    have e : (k : ℝ) + M * θ = M * (((k : ℝ) + 1) / M + 1 / √C):=by
      rw [hθ]; field_simp; ring
    have hp : 0 < ((k : ℝ) + 1) / M + 1 / √C:=by positivity
    rw [e,qQ hM'.ne' hp.ne']
    have h2 : 1 + C * (((k : ℝ) + 1) / M)^2 ≤ C * (((k : ℝ) + 1) / M + 1 / √C)^2:=by
      have e2 : C * (1 / √C)^2 = 1:=by
        rw [div_pow,hs2]; field_simp
      have : 0 ≤ C * (2 * (((k : ℝ) + 1) / M) * (1 / √C)):=by positivity
      nlinarith
    have h3:=vA (by positivity) h2
    rw [qQ hC.ne' (by positivity),wE] at h3
    push_cast at h3
    linarith
  refine (zG h1).trans ?_
  rw [zW,← zQ]
  have h4:=sum_log_shift (M * θ) (by positivity) M
  rw [show (M : ℝ) + M * θ = M * (1 + θ) by ring,
    qQ hM'.ne' (by positivity : (1 + θ) ≠ 0),qQ hM'.ne' hθ0.ne'] at h4
  simp only [zN,vN,nsmul_eq_mul]
  unfold EE
  nlinarith
lemma choose3 (x : ℕ) : (x.choose 3 : ℝ) = (x : ℝ) * (x - 1) * (x - 2) / 6:=by
  rcases x with _ | _ | x
  · simp
  · simp [Nat.choose]
  · have h:=jF (x+1) 2
    have h2:=jF x 1
    rw [Nat.choose_one_right] at h2
    have h' : ((x : ℝ) + 1 + 1) * ((x+1).choose 2 : ℝ) = ((x+1+1).choose 3 : ℝ) * 3:=by
      exact_mod_cast h
    have h2' : ((x : ℝ) + 1) * x = ((x+1).choose 2 : ℝ) * 2:=by exact_mod_cast h2
    push_cast
    nlinarith
lemma bad_bound (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (a : ℝ) (n : ℕ)
    (hn : 6 ≤ u * n) (U : Finset (Fin n)) (hU : u * n ≤ (U.card : ℝ)) (𝓑 : Finset (System n))
    (h𝓑 : ∀ F ∈ 𝓑,Steiner F ∧ ((F.filter (fun B => B ⊆ U)).card : ℝ) < a * (n : ℝ)^2) :
    (𝓑.card : ℝ) ≤ zE (a * (n : ℝ)^2 * zB 2 +
      ((n : ℝ) * (n - 1) / 6) * (zB ((1 - u^3/4) * n) - 2 +
        2 * EE (1 / √((1 - u^3/4) * n) + 1 / ((n : ℝ) * (n - 1) / 6)))):=by
  rcases 𝓑.eq_empty_or_nonempty with rfl | ⟨F0,hF0⟩
  · simp; positivity
  have hn6 : (6 : ℝ) ≤ n:=by
    have : (0 : ℝ) ≤ n:=by positivity
    nlinarith
  have hn6' : 6 ≤ n:=by exact_mod_cast hn6
  have hu3 : u^3 ≤ 1:=pow_le_one₀ hu.le hu1
  have hρ : 0 < 1 - u^3/4:=by linarith
  have hcard : ∀ F ∈ 𝓑,F.card = F0.card:=by
    intro F hF
    have h1:=steiner_card (h𝓑 F hF).1
    have h2:=steiner_card (h𝓑 F0 hF0).1
    omega
  obtain ⟨M,hM⟩ : ∃ M,M = F0.card:=⟨_,rfl⟩
  have hM6 : (M : ℝ) = (n : ℝ) * (n - 1) / 6:=by
    have h2:=steiner_card (h𝓑 F0 hF0).1
    rw [← hM] at h2
    have h3 : ((M * 6 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ):=by rw [h2]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h3
    linarith
  have hM0 : (0 : ℝ) < M:=by rw [hM6]; apply div_pos (mul_pos _ _) <;> linarith
  have hM1 : 1 ≤ M:=by exact_mod_cast hM0
  rw [← hM6]
  set C : ℝ:=(1 - u^3/4) * n with hC
  have hC0 : 0 < C:=by positivity
  have hW : ∑ T ∈ (zA : Finset (Fin n)).powersetCard 3,wt U T ≤ C * M:=by
    rw [wt_sum,choose3,choose3,hM6,hC]
    set x : ℝ:=(U.card : ℝ)
    have hx6 : 6 ≤ x:=hn.trans hU
    have h1 : x^3 / 2 ≤ x * (x - 1) * (x - 2):=by nlinarith [mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ x - 6),mul_nonneg (mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ x)) (by linarith : 0 ≤ x - 6)]
    have h2 : (u * n)^3 ≤ x^3:=by gcongr
    have h3 : (n : ℝ) * (n - 1) * (n - 2) ≤ n^2 * (n - 1):=by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ n) (by linarith : (0:ℝ) ≤ n - 1)]
    have h4 : u^3 * (n : ℝ)^2 * (n - 1) ≤ u^3 * n^3:=by
      have : 0 ≤ u^3 * (n : ℝ)^2:=by positivity
      nlinarith
    nlinarith
  have hcf:=count_family (M:=M) (wt U) (fun T => by unfold wt; split_ifs <;> norm_num)
    (fun m => (m : ℝ) + C * M * ((m : ℝ) / M)^3) (fun m hm => by
      have : (0 : ℝ) < m:=by exact_mod_cast hm
      positivity) 𝓑 (zE (-(a * (n : ℝ)^2 * zB 2))) (by
    intro F hF
    obtain ⟨hS,hb⟩:=h𝓑 F hF
    have hc : F.card = M:=(hcard F hF).trans hM.symm
    refine ⟨hS.1,hc,?_,?_⟩
    · rw [wt_prod,one_div,inv_pow,wO]
      apply inv_anti₀ (by positivity)
      rw [← wF (show (0 : ℝ) < 2^((F.filter (fun B => B ⊆ U)).card) by positivity),
        wE]
      apply qR.2
      have:=Real.log_pos (by norm_num : (1 : ℝ) < 2)
      gcongr
    · intro m hm hmM
      have:=avg_Z hS (wt U) (fun T => by unfold wt; split_ifs <;> norm_num)
        (fun T => by unfold wt; split_ifs <;> norm_num) (C * M) hW m hm (by omega)
      rw [hc] at this
      exact this)
  have hsum : ∑ k ∈ zI M,(zB ((k : ℝ) + 1) -
      zB (((k + 1 : ℕ) : ℝ) + C * M * (((k + 1 : ℕ) : ℝ) / M)^3)) =
      -∑ k ∈ zI M,zB (1 + C * (((k : ℝ) + 1) / M)^2):=by
    rw [← Finset.sum_neg_distrib]
    apply zJ rfl
    intro k _
    have e : ((k + 1 : ℕ) : ℝ) + C * M * (((k + 1 : ℕ) : ℝ) / M)^3 =
        ((k : ℝ) + 1) * (1 + C * (((k : ℝ) + 1) / M)^2):=by
      push_cast; field_simp
    rw [e,qQ (by positivity) (by positivity)]
    ring
  rw [hsum,← qZ] at hcf
  have hls:=log_sum C hC0 M hM1
  have h5 : (𝓑.card : ℝ) ≤ zE (-(-(a * (n : ℝ)^2 * zB 2) +
      -∑ k ∈ zI M,zB (1 + C * (((k : ℝ) + 1) / M)^2))):=by
    rw [wO,← one_div,le_div_iff₀ (qV _)]
    exact hcf
  refine h5.trans (qR.2 ?_)
  linarith
def cn {n : ℕ} (A : System n) (S : Finset (Fin n)) : Finset (Fin n) :=
  zA.filter (fun v => ∀ s ∈ S,v ≠ s ∧ ∀ B ∈ A,¬ (s ∈ B ∧ v ∈ B))
lemma mem_avail {n : ℕ} {A : System n} {T : Finset (Fin n)} :
    T ∈ avail A ↔ T.card = 3 ∧ ∀ B ∈ A,(T ∩ B).card ≤ 1:=by
  simp [avail,qN]
lemma avail_not_mem {n : ℕ} {A : System n} {T : Finset (Fin n)} (h : T ∈ avail A) : T ∉ A:=by
  intro hT
  have h1:=mem_avail.1 h
  have:=h1.2 T hT
  rw [vW] at this
  omega
lemma avail_linear {n : ℕ} {A : System n} {T : Finset (Fin n)} (hA : Linear A)
    (h : T ∈ avail A) : Linear (insert T A):=by
  have h1:=mem_avail.1 h
  refine ⟨?_,?_⟩
  · intro B hB
    rcases zK.1 hB with rfl | hB
    · exact h1.1
    · exact hA.1 B hB
  · intro B hB D hD hne
    rcases zK.1 hB with hB1 | hB1 <;> rcases zK.1 hD with hD1 | hD1
    · exact absurd (hB1.trans hD1.symm) hne
    · rw [hB1]; exact h1.2 D hD1
    · rw [hD1,Finset.inter_comm]; exact h1.2 B hB1
    · exact hA.2 B hB1 D hD1 hne
lemma tri_codeg {n : ℕ} (A : System n) (v s : Fin n) (hvs : v ≠ s)
    (hu : ∀ B ∈ A,¬ (v ∈ B ∧ s ∈ B)) :
    ((avail A).filter (fun T => v ∈ T ∧ s ∈ T)).card = (cn A {v,s}).card:=by
  symm
  apply vH (fun w _ => ({v,s,w} : Finset (Fin n)))
  · intro w hw
    simp only [cn,zC,zF,true_and,zK,
      zL,forall_eq_or_imp,forall_eq] at hw
    obtain ⟨⟨h1,h2⟩,h3,h4⟩:=hw
    rw [zC,mem_avail]
    refine ⟨⟨wN.2 ⟨v,s,w,hvs,h1.symm,h3.symm,rfl⟩,?_⟩,by simp,by simp⟩
    intro B hB
    by_contra hc
    obtain ⟨a,ha,b,hb,hab⟩:=wB.1 (not_le.1 hc)
    simp only [qA,zK,zL] at ha hb
    have k1:=hu B hB
    have k2:=h2 B hB
    have k3:=h4 B hB
    rcases ha with ⟨rfl | rfl | rfl,ha⟩ <;> rcases hb with ⟨rfl | rfl | rfl,hb⟩ <;> tauto
  · intro w hw w' hw' he
    simp only [cn,zC,zF,true_and,zK,
      zL,forall_eq_or_imp,forall_eq] at hw hw'
    have : w ∈ ({v,s,w'} : Finset (Fin n)):=by rw [← he]; simp
    simp only [zK,zL] at this
    rcases this with h | h | h
    · exact absurd h hw.1.1
    · exact absurd h hw.2.1
    · exact h
  · intro T hT
    rw [zC,mem_avail] at hT
    obtain ⟨⟨h3,h4⟩,hv,hs⟩:=hT
    have hc : ((T.erase v).erase s).card = 1:=by
      rw [qY (qB.2 ⟨hvs.symm,hs⟩),
        qY hv,h3]
    obtain ⟨w,hw⟩:=Finset.card_eq_one.1 hc
    have hw' : w ∈ (T.erase v).erase s:=by rw [hw]; simp
    simp only [qB] at hw'
    obtain ⟨w1,w2,w3⟩:=hw'
    have two : ∀ B ∈ A,∀ a b,a ≠ b → a ∈ T → b ∈ T → ¬ (a ∈ B ∧ b ∈ B):=by
      rintro B hB a b hab ha hb ⟨ha',hb'⟩
      have : 1 < (T ∩ B).card:=wB.2
        ⟨a,qA.2 ⟨ha,ha'⟩,b,qA.2 ⟨hb,hb'⟩,hab⟩
      have:=h4 B hB
      omega
    refine ⟨w,?_,?_⟩
    · simp only [cn,zC,zF,true_and,zK,
        zL,forall_eq_or_imp,forall_eq]
      exact ⟨⟨w2,fun B hB => two B hB v w w2.symm hv w3⟩,
        w1,fun B hB => two B hB s w w1.symm hs w3⟩
    · rw [← hw,wX (qB.2 ⟨hvs.symm,hs⟩),wX hv]
def DD {n : ℕ} (A : System n) (S T : Finset (Fin n)) : ℕ :=
  ((cn A S).filter (fun v => v ∈ T ∧ ∃ s ∈ S,s ∈ T)).card
lemma cn_insert {n : ℕ} (A : System n) (S T : Finset (Fin n)) :
    (cn (insert T A) S).card + DD A S T = (cn A S).card:=by
  have : cn (insert T A) S = (cn A S).filter (fun v => ¬ (v ∈ T ∧ ∃ s ∈ S,s ∈ T)):=by
    ext v
    simp only [cn,zC,zF,true_and,zK,
      forall_eq_or_imp]
    constructor
    · intro h
      refine ⟨fun s hs => ⟨(h s hs).1,(h s hs).2.2⟩,?_⟩
      rintro ⟨h1,s,hs,h2⟩
      exact (h s hs).2.1 ⟨h2,h1⟩
    · rintro ⟨h1,h2⟩ s hs
      exact ⟨(h1 s hs).1,fun h => h2 ⟨h.2,s,hs,h.1⟩,(h1 s hs).2⟩
  rw [this,DD,add_comm]
  exact vO _
lemma DD_le {n : ℕ} (A : System n) (S T : Finset (Fin n)) (hT : T ∈ avail A) : DD A S T ≤ 3:=by
  rw [← (mem_avail.1 hT).1]
  apply zM
  intro v hv
  exact (zC.1 hv).2.1
lemma six_Z {n : ℕ} (A : System n) :
    6 * (avail A).card = ∑ v : Fin n,∑ w ∈ cn A {v},(cn A {v,w}).card:=by
  have h1 : ∀ v : Fin n,∀ w ∈ cn A {v},(cn A {v,w}).card =
      ∑ T ∈ avail A,if v ∈ T ∧ w ∈ T then 1 else 0:=by
    intro v w hw
    simp only [cn,zC,zF,true_and,zL,
      forall_eq] at hw
    rw [← zZ,tri_codeg A v w hw.1.symm hw.2]
  have h2 : ∀ T ∈ avail A,∑ v : Fin n,∑ w ∈ cn A {v},(if v ∈ T ∧ w ∈ T then 1 else 0) = 6:=by
    intro T hT
    have h3:=mem_avail.1 hT
    have h4 : T.offDiag.card = 6:=by rw [vL,h3.1]
    rw [wW,← zZ,← h4]
    apply vH (fun x _ => (x.1,x.2))
    · rintro ⟨v,w⟩ h
      simp only [cn,zC,qP,zF,true_and,
        zL,forall_eq] at h
      exact wY.2 ⟨h.2.1,h.2.2,h.1.1.symm⟩
    · rintro ⟨v,w⟩ _ ⟨v',w'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩:=h; rfl
    · rintro ⟨v,w⟩ h
      obtain ⟨a,b,c⟩:=wY.1 h
      refine ⟨⟨v,w⟩,?_,rfl⟩
      simp only [cn,zC,qP,zF,true_and,
        zL,forall_eq]
      refine ⟨⟨Ne.symm c,?_⟩,a,b⟩
      rintro B hB ⟨d,e⟩
      have : 1 < (T ∩ B).card:=wB.2
        ⟨v,qA.2 ⟨a,d⟩,w,qA.2 ⟨b,e⟩,c⟩
      have:=h3.2 B hB
      omega
  rw [zJ rfl fun v _ => zJ rfl (h1 v)]
  have h5 : ∑ v : Fin n,∑ w ∈ cn A {v},∑ T ∈ avail A,(if v ∈ T ∧ w ∈ T then 1 else 0) =
      ∑ T ∈ avail A,∑ v : Fin n,∑ w ∈ cn A {v},(if v ∈ T ∧ w ∈ T then 1 else 0):=by
    rw [qD]
    apply zJ rfl
    intro v _
    rw [qD]
  rw [h5,zJ rfl h2,zN,smul_eq_mul,mul_comm]
lemma sum_DD {n : ℕ} (A : System n) (S : Finset (Fin n)) :
    ∑ T ∈ avail A,DD A S T ≤ ∑ v ∈ cn A S,∑ s ∈ S,(cn A {v,s}).card ∧
    ∑ v ∈ cn A S,∑ s ∈ S,(cn A {v,s}).card ≤
      ∑ T ∈ avail A,DD A S T + (cn A S).card * S.card^2:=by
  have h1 : ∑ T ∈ avail A,DD A S T =
      ∑ v ∈ cn A S,((avail A).filter (fun T => v ∈ T ∧ ∃ s ∈ S,s ∈ T)).card:=by
    simp only [DD,zZ]
    rw [qD]
  have h2 : ∀ v ∈ cn A S,∀ s ∈ S,(cn A {v,s}).card =
      ((avail A).filter (fun T => v ∈ T ∧ s ∈ T)).card:=by
    intro v hv s hs
    have:=(zC.1 hv).2 s hs
    exact (tri_codeg A v s this.1 (fun B hB h => this.2 B hB h.symm)).symm
  have h3 : ∀ v ∈ cn A S,∑ s ∈ S,(cn A {v,s}).card =
      ∑ T ∈ (avail A).filter (fun T => v ∈ T),(S ∩ T).card:=by
    intro v hv
    rw [zJ rfl (h2 v hv)]
    simp only [zZ]
    rw [qD,qO]
    apply zJ rfl
    intro T _
    by_cases hvT : v ∈ T
    · simp only [hvT,true_and,if_true]
      rw [← zZ,Finset.filter_mem_eq_inter]
    · simp [hvT]
  have h4 : ∀ v,((avail A).filter (fun T => v ∈ T ∧ ∃ s ∈ S,s ∈ T)).card =
      ∑ T ∈ (avail A).filter (fun T => v ∈ T),if (S ∩ T).Nonempty then 1 else 0:=by
    intro v
    rw [← zZ,jG]
    congr 1
    apply Finset.filter_congr
    intro T _
    simp [Finset.Nonempty,qA]
  rw [h1]
  refine ⟨zG ?_,?_⟩
  · intro v hv
    rw [h3 v hv,h4 v]
    apply zG
    intro T _
    split_ifs with h
    · exact qX.2 h
    · exact wZ _
  · rw [← smul_eq_mul,← zN,← zW]
    apply zG
    intro v hv
    have hvS : v ∉ S:=fun h => ((zC.1 hv).2 v h).1 rfl
    rw [h3 v hv,h4 v]
    have h5 : ∀ T ∈ (avail A).filter (fun T => v ∈ T),(S ∩ T).card ≤
        (if (S ∩ T).Nonempty then 1 else 0) + (if (S ∩ T).card = 2 then 1 else 0):=by
      intro T hT
      rw [zC,mem_avail] at hT
      have h6 : (S ∩ T).card ≤ 2:=by
        have : S ∩ T ⊆ T.erase v:=by
          intro x hx
          rw [qA] at hx
          exact qB.2 ⟨fun h => hvS (h ▸ hx.1),hx.2⟩
        have:=zM this
        rw [qY hT.2,hT.1.1] at this
        exact this
      by_cases hne : (S ∩ T).Nonempty
      · rw [if_pos hne]; split_ifs <;> omega
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
    refine (zG h5).trans ?_
    rw [zW,← zZ (fun T => (S ∩ T).card = 2)]
    apply vB
    have h7 : (((avail A).filter (fun T => v ∈ T)).filter (fun T => (S ∩ T).card = 2)).card ≤
        (S.powersetCard 2).card:=by
      have hins : ∀ T : Finset (Fin n),T.card = 3 → v ∈ T → (S ∩ T).card = 2 →
          insert v (S ∩ T) = T:=by
        intro T hT hv' hc
        apply vM
        · exact wV hv' Finset.inter_subset_right
        · rw [wK (fun h => hvS (qA.1 h).1),hc,hT]
      apply qK (fun T => S ∩ T)
      · intro T hT
        have:=(zC.1 (wJ.1 hT)).2
        exact wJ.2 (qN.2 ⟨Finset.inter_subset_left,this⟩)
      · intro T hT T' hT' he
        have a:=zC.1 (wJ.1 hT)
        have a':=zC.1 (wJ.1 hT')
        have b:=zC.1 a.1
        have b':=zC.1 a'.1
        have he' : S ∩ T = S ∩ T':=he
        rw [← hins T (mem_avail.1 b.1).1 b.2 a.2,he',hins T' (mem_avail.1 b'.1).1 b'.2 a'.2]
    rw [wM] at h7
    exact h7.trans (Nat.choose_le_pow _ _)
set_option maxHeartbeats 1600000 in
lemma one_term {ι : Type*} (s : Finset ι) (D : ι → ℝ) (hD0 : ∀ T ∈ s,0 ≤ D T)
    (hD3 : ∀ T ∈ s,D T ≤ 3) (X G b ρ e δ l σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hG : 0 < G)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 11/10 * G) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1/20) (he0 : 0 ≤ e)
    (he1 : e ≤ 1/10) (hb0 : 19/20 ≤ b) (hb1 : 1 - b ≤ ρ) (hb2 : ρ - ρ^2 ≤ 1 - b)
    (hl : 0 ≤ l) (hδ : 0 ≤ δ)
    (hup : ∑ T ∈ s,D T ≤ s.card * (ρ * X * (1 + 4 * e)))
    (hlo : s.card * (ρ * X * (1 - 4 * e)) ≤ ∑ T ∈ s,D T)
    (c1 : 5 * e * ρ + 2 * ρ^2 + 2 * l * (3 * ρ^2 + 12 * ρ / G + δ^2) ≤ δ)
    (c2 : l * (13/10 * ρ + 4 / G + δ) ≤ 1) :
    ∑ T ∈ s,zE (l * (σ * ((X - D T) / (G * b) - 1) - (e + δ))) ≤
      s.card * zE (l * (σ * (X / G - 1) - e)):=by
  obtain ⟨N,hNe⟩ : ∃ N : ℝ,N = (s.card : ℝ):=⟨_,rfl⟩
  have hN : (0 : ℝ) ≤ N:=by rw [hNe]; exact qL _
  rw [← hNe] at hup hlo ⊢
  have hb : 0 < b:=by linarith
  have h9 : 9/10 ≤ b^2:=by
    have:=mul_le_mul hb0 hb0 (by norm_num) hb.le
    rw [pow_two]; linarith
  have hσ2 : σ^2 = 1:=by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨u,hu⟩ : ∃ u,u = X / G:=⟨_,rfl⟩
  have hu0 : 0 ≤ u:=by rw [hu]; positivity
  have hu1 : u ≤ 11/10:=by rw [hu,div_le_iff₀ hG]; exact hX1
  have hXu : X = u * G:=by rw [hu]; field_simp
  obtain ⟨η,hη⟩ : ∃ η : ι → ℝ,η = fun T => (u * (1 - b) - D T / G) / b:=⟨_,rfl⟩
  have hηe : ∀ T,(X - D T) / (G * b) - 1 = (X / G - 1) + η T:=by
    intro T; rw [hη,← hu,hXu]; field_simp; ring
  obtain ⟨x,hx⟩ : ∃ x : ι → ℝ,x = fun T => l * (σ * η T - δ):=⟨_,rfl⟩
  have hb1' : 0 ≤ 1 - b:=by nlinarith
  have hbinv : 1 / b ≤ 20/19:=by rw [div_le_iff₀ hb]; linarith
  have habs : ∀ T ∈ s,|η T| ≤ 13/10 * ρ + 4 / G:=by
    intro T hT
    have h1 : 0 ≤ D T / G:=div_nonneg (hD0 T hT) hG.le
    have h2 : D T / G ≤ 3 / G:=by gcongr; exact hD3 T hT
    have h3 : 0 ≤ u * (1 - b):=mul_nonneg hu0 hb1'
    have h4 : u * (1 - b) ≤ 11/10 * ρ:=by gcongr
    have h5 : |u * (1 - b) - D T / G| ≤ 11/10 * ρ + 3 / G:=by
      rw [abs_le]; constructor <;> linarith
    have h6 : 0 ≤ 1 / G:=by positivity
    rw [hη]; dsimp only
    rw [abs_div,abs_of_pos hb,div_le_iff₀ hb]
    have h7 : 3 / G = 3 * (1 / G):=by ring
    have h8 : 4 / G = 4 * (1 / G):=by ring
    rw [h7] at h5; rw [h8]
    have : (13/10 * ρ + 4 * (1/G)) * (19/20) ≤ (13/10 * ρ + 4 * (1 / G)) * b:=by gcongr
    linarith
  have hx1 : ∀ T ∈ s,|x T| ≤ 1:=by
    intro T hT
    have h1 : |σ * η T - δ| ≤ |η T| + δ:=by
      have : |σ| = 1:=by rcases hσ with rfl | rfl <;> norm_num
      calc |σ * η T - δ| ≤ |σ * η T| + |δ|:=abs_sub _ _
        _ = _:=by rw [abs_mul,this,one_mul,abs_of_nonneg hδ]
    rw [hx]; dsimp only
    rw [abs_mul,abs_of_nonneg hl]
    refine le_trans ?_ c2
    apply mul_le_mul_of_nonneg_left _ hl
    linarith [habs T hT]
  have hexp : ∀ T ∈ s,zE (x T) ≤ 1 + x T + (x T)^2:=by
    intro T hT
    have:=jH (hx1 T hT)
    have:=(abs_le.1 this).2
    linarith
  have hsη : ∑ T ∈ s,η T = (N * (u * (1 - b)) - (∑ T ∈ s,D T) / G) / b:=by
    rw [hη]; dsimp only
    rw [← vY,qU,← vY,zN,
      nsmul_eq_mul,← hNe]
  have hupG : (∑ T ∈ s,D T) / G ≤ N * (ρ * u * (1 + 4 * e)):=by
    rw [div_le_iff₀ hG]; rw [hXu] at hup; linarith
  have hloG : N * (ρ * u * (1 - 4 * e)) ≤ (∑ T ∈ s,D T) / G:=by
    rw [le_div_iff₀ hG]; rw [hXu] at hlo; linarith
  have hsηabs : σ * ∑ T ∈ s,η T ≤ N * (5 * e * ρ + 2 * ρ^2):=by
    have k1 : |N * (u * (1 - b)) - (∑ T ∈ s,D T) / G| ≤ N * (u * (4 * e * ρ + ρ^2)):=by
      have a1 : N * (u * (1 - b)) ≤ N * (u * ρ):=by gcongr
      have a2 : N * (u * (ρ - ρ^2)) ≤ N * (u * (1 - b)):=by gcongr
      have a3 : 0 ≤ (N : ℝ) * (u * ρ^2):=by positivity
      rw [abs_le]; constructor <;> linarith
    have k2 : N * (u * (4 * e * ρ + ρ^2)) ≤ N * (11/10 * (4 * e * ρ + ρ^2)):=by gcongr
    have k3 : σ * ∑ T ∈ s,η T ≤ |∑ T ∈ s,η T|:=by
      rcases hσ with rfl | rfl
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _
    refine k3.trans ?_
    rw [hsη,abs_div,abs_of_pos hb,div_le_iff₀ hb]
    have k4 : N * (5 * e * ρ + 2 * ρ^2) * (19/20) ≤ N * (5 * e * ρ + 2 * ρ^2) * b:=by
      gcongr
    have k5 : 0 ≤ N * (e * ρ):=by positivity
    have k6 : 0 ≤ N * (ρ^2):=by positivity
    linarith
  have hsη2 : ∑ T ∈ s,(η T)^2 ≤ N * (3 * ρ^2 + 12 * ρ / G):=by
    have k1 : ∀ T ∈ s,(η T)^2 ≤ 10/9 * (2 * (11/10 * ρ)^2 + 6 / G^2 * D T):=by
      intro T hT
      have h0 : (η T)^2 = (u * (1 - b) - D T / G)^2 / b^2:=by rw [hη]; dsimp only; rw [div_pow]
      rw [h0,div_le_iff₀ (by positivity)]
      have h3 : 0 ≤ u * (1 - b):=mul_nonneg hu0 hb1'
      have h4 : u * (1 - b) ≤ 11/10 * ρ:=by gcongr
      have h5 : (u * (1 - b))^2 ≤ (11/10 * ρ)^2:=by gcongr
      have h6 : (D T / G)^2 ≤ 3 / G^2 * D T:=by
        rw [div_pow,div_mul_eq_mul_div]
        gcongr
        nlinarith [hD0 T hT,hD3 T hT]
      have h7 : (u * (1 - b) - D T / G)^2 ≤ 2 * (11/10 * ρ)^2 + 6 / G^2 * D T:=by
        have : 6 / G^2 * D T = 2 * (3 / G^2 * D T):=by ring
        rw [this]
        have id : (u * (1 - b) - D T / G)^2 = 2 * (u * (1 - b))^2 + 2 * (D T / G)^2 -
          (u * (1 - b) + D T / G)^2:=by ring
        linarith [sq_nonneg (u * (1 - b) + D T / G)]
      have h8 : 0 ≤ 2 * (11/10 * ρ)^2 + 6 / G^2 * D T:=by
        have:=hD0 T hT; positivity
      have:=mul_le_mul_of_nonneg_left h9 h8
      linarith
    refine (zG k1).trans ?_
    rw [← zQ,zW,zN,nsmul_eq_mul,← hNe,
      ← zQ]
    have k2 : 6 / G^2 * ∑ T ∈ s,D T = 6 / G * ((∑ T ∈ s,D T) / G):=by field_simp
    have k3 : 6 / G * ((∑ T ∈ s,D T) / G) ≤ 6 / G * (N * (ρ * (11/10) * (1 + 4 * (1/10)))):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine hupG.trans ?_
      gcongr
    have k4 : 6 / G * (N * (ρ * (11/10) * (1 + 4 * (1/10)))) = 924/100 * (N * (ρ / G)):=by
      ring
    have k5 : N * (3 * ρ^2 + 12 * ρ / G) = 3 * (N * ρ^2) + 12 * (N * (ρ / G)):=by ring
    have k6 : 0 ≤ N * (ρ / G):=by positivity
    have k7 : 0 ≤ N * (ρ^2):=by positivity
    rw [k2,k5]
    linarith
  have hsum : ∑ T ∈ s,zE (x T) ≤ N:=by
    refine (zG hexp).trans ?_
    have k1 : ∀ T ∈ s,1 + x T + (x T)^2 ≤
        1 + l * (σ * η T - δ) + (2 * l^2 * (η T)^2 + 2 * l^2 * δ^2):=by
      intro T _
      have h1 : (x T)^2 = l^2 * (σ * η T - δ)^2:=by rw [hx]; dsimp only; ring
      have h2 : (σ * η T - δ)^2 ≤ 2 * (η T)^2 + 2 * δ^2:=by
        have : (σ * η T)^2 = (η T)^2:=by rw [mul_pow,hσ2,one_mul]
        have id : (σ * η T - δ)^2 = 2 * (σ * η T)^2 + 2 * δ^2 - (σ * η T + δ)^2:=by ring
        linarith [sq_nonneg (σ * η T + δ)]
      have h3:=mul_le_mul_of_nonneg_left h2 (sq_nonneg l)
      have h4 : x T = l * (σ * η T - δ):=by rw [hx]
      rw [h1,h4]; linarith
    refine (zG k1).trans ?_
    simp only [zW,← zQ,qU,zN,
      nsmul_eq_mul,mul_one,← hNe]
    have k2:=mul_le_mul_of_nonneg_left hsηabs hl
    have k3:=mul_le_mul_of_nonneg_left hsη2 (by positivity : 0 ≤ 2 * l^2)
    have k4:=mul_le_mul_of_nonneg_left c1 (mul_nonneg hl hN)
    linarith
  have hfac : ∀ T ∈ s,zE (l * (σ * ((X - D T) / (G * b) - 1) - (e + δ))) =
      zE (l * (σ * (X / G - 1) - e)) * zE (x T):=by
    intro T _
    rw [← qZ,hηe,hx]; congr 1; ring
  rw [zJ rfl hfac,← zQ,mul_comm]
  exact mul_le_mul_of_nonneg_right hsum (qV _).le
def Good {n : ℕ} (H : ℕ) (p e : ℝ) (A : System n) : Prop :=
  ∀ S : Finset (Fin n),S.card ≤ H → |((cn A S).card : ℝ) - p^S.card * n| ≤ e * (p^S.card * n)
lemma pow_bounds (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    1 - k * r ≤ (1 - r)^k ∧ (1 - r)^k * (1 + k * r) ≤ 1:=by
  constructor
  · have:=one_add_mul_le_pow (show (-2 : ℝ) ≤ -r by linarith) k
    rw [← sub_eq_add_neg] at this
    linarith
  · have h1:=one_add_mul_le_pow (show (-2 : ℝ) ≤ r by linarith) k
    have h2 : (0 : ℝ) ≤ (1 - r)^k:=pow_nonneg (by linarith) k
    calc (1 - r)^k * (1 + k * r) ≤ (1 - r)^k * (1 + r)^k:=mul_le_mul_of_nonneg_left h1 h2
      _ = (1 - r^2)^k:=by rw [← mul_pow]; ring
      _ ≤ 1:=pow_le_one₀ (by nlinarith) (by nlinarith)
lemma few_subsets {β : Type*} [DecidableEq β] (s : Finset β) (hs : 1 ≤ s.card) (R : ℝ) :
    (((s.powerset.filter (fun T => (T.card : ℝ) ≤ R)).card : ℕ) : ℝ) ≤
      zE (1 + R * zB s.card):=by
  have hM : (1 : ℝ) ≤ s.card:=by exact_mod_cast hs
  have hM0 : (0 : ℝ) < s.card:=by linarith
  have hlog:=vC hM
  have h1:=Finset.sum_pow_mul_eq_add_pow (1 / (s.card : ℝ)) 1 s
  have h2 : (1 / (s.card : ℝ) + 1)^s.card ≤ zE 1:=by
    calc (1 / (s.card : ℝ) + 1)^s.card ≤ (zE (1 / (s.card : ℝ)))^s.card:=by
          gcongr; exact kB _
      _ = zE 1:=by
          rw [← vD]; congr 1; field_simp
  have h3 : ((s.powerset.filter (fun T => (T.card : ℝ) ≤ R)).card : ℝ) *
      zE (-(R * zB s.card)) ≤ zE 1:=by
    refine le_trans ?_ (h1.le.trans h2)
    rw [← nsmul_eq_mul,← zN]
    refine le_trans (zG ?_)
      (jI (vI _ _) ?_)
    · intro T hT
      have hTR:=(zC.1 hT).2
      rw [one_pow,mul_one,one_div,inv_pow,← wF (show (0:ℝ) < (s.card : ℝ)^T.card by positivity),
        ← wO,wE]
      apply qR.2
      have:=mul_le_mul_of_nonneg_right hTR hlog
      linarith
    · intro T _ _; positivity
  rw [wO,← div_eq_mul_inv,div_le_iff₀ (qV _),← qZ] at h3
  exact h3
lemma sum_log_down (Mr : ℝ) (m : ℕ) (h : (m : ℝ) < Mr) :
    (Mr * zB Mr - Mr) - ((Mr - m) * zB (Mr - m) - (Mr - m)) ≤
      ∑ i ∈ zI m,zB (Mr - i):=by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast at h ⊢
    have ih':=ih (by linarith)
    rw [kA]
    obtain ⟨w,hw⟩ : ∃ w : ℝ,w = Mr - (m + 1):=⟨_,rfl⟩
    have hw0 : 0 < w:=by rw [hw]; linarith
    have e1 : Mr - m = w + 1:=by rw [hw]; ring
    rw [e1] at ih' ⊢
    rw [← hw]
    have h1:=vJ (div_pos (by linarith : 0 < w + 1) hw0)
    rw [wL (by linarith) hw0.ne'] at h1
    have h2 : w * (zB (w + 1) - zB w) ≤ 1:=by
      calc w * (zB (w + 1) - zB w) ≤ w * ((w + 1) / w - 1):=by gcongr
        _ = 1:=by field_simp; ring
    linarith
lemma prod_lower (n m : ℕ) (κ Mr : ℝ) (hn : 1 ≤ n) (hM : Mr = (n : ℝ)^2 / 6)
    (hm : (m : ℝ) + 1 ≤ Mr) :
    -(m * κ) + Mr * (zB n - 2) - (Mr - m) * zB n - zB Mr ≤
      ∑ i ∈ zI m,zB (zE (-κ) * ((1 - i / Mr)^3 * (n : ℝ)^3 / 6)) -
        zB (m.factorial : ℝ):=by
  have hn0 : (0 : ℝ) < n:=by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ m:=qL _
  have hM0 : 0 < Mr:=by linarith
  have h1 : ∀ i ∈ zI m,zB (zE (-κ) * ((1 - i / Mr)^3 * (n : ℝ)^3 / 6)) =
      (-κ + zB n - 2 * zB Mr) + 3 * zB (Mr - i):=by
    intro i hi
    have hi' : (i : ℝ) < m:=by exact_mod_cast wG.1 hi
    have hp : 0 < Mr - i:=by linarith
    have e : (1 - i / Mr)^3 * (n : ℝ)^3 / 6 = (Mr - i)^3 / Mr^3 * (n * Mr):=by
      have : 1 - i / Mr = (Mr - i) / Mr:=by field_simp
      rw [this,div_pow]
      have : (n : ℝ)^3 / 6 = n * Mr:=by rw [hM]; ring
      rw [mul_div_assoc,this]
    rw [e,qQ (qV _).ne' (by positivity),Real.log_exp,
      qQ (by positivity) (by positivity),wL (by positivity) (by positivity),
      qQ hn0.ne' hM0.ne',wE,wE]
    push_cast; ring
  rw [zJ rfl h1,zW,← zQ,zN,
    vN,nsmul_eq_mul]
  have h2:=sum_log_down Mr m (by linarith)
  have h3 : zB (m.factorial : ℝ) ≤ (m + 1) * zB (m + 1) - m:=by
    have:=sum_log_shift 1 one_pos m
    have e : zB (m.factorial : ℝ) = ∑ k ∈ zI m,zB ((k : ℝ) + 1):=by
      rw [← Finset.prod_range_add_one_eq_factorial]
      push_cast
      rw [Real.log_prod]
      intro i _; positivity
    rw [e]
    refine this.trans ?_
    rw [Real.log_one]; linarith
  have h4 : (m + 1) * zB (m + 1) ≤ (m + 1) * zB Mr:=by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact vA (by linarith) hm
  have h5 : (Mr - m) * zB (Mr - m) ≤ (Mr - m) * zB Mr:=by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact vA (by linarith) (by linarith)
  nlinarith
lemma ev_small (s c : ℝ) (hs : 0 < s) (hc : 0 < c) : ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ)^(-s) ≤ c:=by
  have h:=(tendsto_rpow_neg_atTop hs).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact h.eventually (ge_mem_nhds hc)
lemma ev_log (s c : ℝ) (hs : 0 < s) (hc : 0 < c) : ∀ᶠ n : ℕ in Filter.atTop,
    zB n ≤ c * (n : ℝ)^s:=by
  have h:=(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop hs).bound hc)
  filter_upwards [h,Filter.eventually_ge_atTop 1] with n h1 h2
  rwa [jJ (vC (by exact_mod_cast h2)),
    jJ (by positivity)] at h1
lemma process' {n : ℕ} (av : System n → Finset (Finset (Fin n))) (Lin : System n → Prop)
    (Lin0 : Lin ∅) (hav1 : ∀ A,av A ⊆ avail A) (hav2 : ∀ A T,Lin A → T ∈ av A → Lin (insert T A)) (Good : ℕ → System n → Prop) (Ψ : ℕ → System n → ℝ) (z : ℕ → ℝ) (m : ℕ)
    (hz : ∀ i < m,0 < z i) (hΨnn : ∀ A,0 ≤ Ψ m A) (h0 : Good 0 ∅) (hΨ0 : Ψ 0 ∅ ≤ 1/2)
    (hbad : ∀ i ≤ m,∀ A : System n,¬ Good i A → 1 ≤ Ψ i A)
    (hZ : ∀ i < m,∀ A : System n,Lin A → Good i A → z i ≤ ((av A).card : ℝ))
    (hstep : ∀ i < m,∀ A : System n,Lin A → Good i A →
      ∑ T ∈ av A,Ψ (i+1) (insert T A) ≤ ((av A).card : ℝ) * Ψ i A) :
    (1/2 : ℝ) * ∏ i ∈ zI m,z i ≤
      (m.factorial : ℝ) * (Set.ncard {A : System n | Lin A ∧ Good m A} : ℝ):=by
  classical
  have main : ∀ i ≤ m,∃ μ : System n → ℝ,(∀ A,0 ≤ μ A) ∧
      (∀ A,μ A ≠ 0 → Lin A ∧ A.card = i ∧ Good i A) ∧
      (∀ A,μ A * ∏ j ∈ zI i,z j ≤ (i.factorial : ℝ)) ∧
      1/2 ≤ ∑ A,μ A * (1 - Ψ i A):=by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨fun A => if A = ∅ then 1 else 0,?_,?_,?_,?_⟩
      · intro A; dsimp only; split_ifs <;> norm_num
      · intro A hA
        have : A = ∅:=by by_contra h; simp [h] at hA
        subst this
        exact ⟨Lin0,by simp,h0⟩
      · intro A; dsimp only; split_ifs <;> simp
      · simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',zF,if_true]
        linarith
    | succ i ih =>
      intro him
      obtain ⟨μ,m1,m2,m3,m4⟩:=ih (by omega)
      have hzi:=hz i (by omega)
      let g : System n → ℝ:=fun A => μ A / ((av A).card : ℝ)
      have hg0 : ∀ A,0 ≤ g A:=fun A => div_nonneg (m1 A) (qL _)
      let ν : System n → ℝ:=fun A' => ∑ T ∈ A',if T ∈ av (A'.erase T) then g (A'.erase T) else 0
      have hν0 : ∀ A,0 ≤ ν A:=fun A => wC fun T _ => by
        split_ifs
        · exact hg0 _
        · exact le_rfl
      have hνs : ∀ A',ν A' ≠ 0 → Lin A' ∧ A'.card = i + 1:=by
        intro A' h
        obtain ⟨T,hT,hne⟩:=Finset.exists_ne_zero_of_sum_ne_zero h
        have hav : T ∈ av (A'.erase T):=by by_contra hc; simp [hc] at hne
        rw [if_pos hav] at hne
        have hμ : μ (A'.erase T) ≠ 0:=by
          intro hc; apply hne; simp [g,hc]
        obtain ⟨l1,l2,_⟩:=m2 _ hμ
        have l3:=hav2 _ _ l1 hav
        rw [wX hT] at l3
        refine ⟨l3,?_⟩
        rw [← Finset.card_erase_add_one hT,l2]
      have hsum : ∑ A,∑ T ∈ av A,g A * (1 - Ψ (i+1) (insert T A)) =
          ∑ A',ν A' * (1 - Ψ (i+1) A'):=by
        have : ∀ A',ν A' * (1 - Ψ (i+1) A') =
            ∑ T ∈ A'.filter (fun T => T ∈ av (A'.erase T)),
              g (A'.erase T) * (1 - Ψ (i+1) A'):=by
          intro A'
          rw [qO,kC]
          apply zJ rfl
          intro T _
          split_ifs <;> simp
        simp only [this]
        rw [wW,wW]
        refine kX (fun x _ => ⟨insert x.2 x.1,x.2⟩)
          (fun x _ => ⟨x.1.erase x.2,x.2⟩) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨A,T⟩ h
          simp only [qP,zF,true_and,zC] at h ⊢
          rw [vK (avail_not_mem (hav1 _ h))]
          exact ⟨kY _ _,h⟩
        · rintro ⟨A,T⟩ h
          simp only [qP,zF,true_and,zC] at h ⊢
          exact h.2
        · rintro ⟨A,T⟩ h
          simp only [qP,zF,true_and] at h
          simp [vK (avail_not_mem (hav1 _ h))]
        · rintro ⟨A,T⟩ h
          simp only [qP,zF,true_and,zC] at h
          simp [wX h.1]
        · rintro ⟨A,T⟩ h
          simp only [qP,zF,true_and] at h
          simp [vK (avail_not_mem (hav1 _ h))]
      refine ⟨fun A' => if Good (i+1) A' then ν A' else 0,?_,?_,?_,?_⟩
      · intro A; dsimp only; split_ifs
        · exact hν0 A
        · exact le_rfl
      · intro A' h
        dsimp only at h
        by_cases hG : Good (i+1) A'
        · rw [if_pos hG] at h
          exact ⟨(hνs A' h).1,(hνs A' h).2,hG⟩
        · rw [if_neg hG] at h; exact absurd rfl h
      · intro A'
        dsimp only
        by_cases hG : Good (i+1) A'
        swap
        · rw [if_neg hG,zero_mul]; positivity
        rw [if_pos hG]
        by_cases hν : ν A' = 0
        · rw [hν,zero_mul]; positivity
        have hPz : 0 < ∏ j ∈ zI i,z j :=
          kD fun j hj => hz j (by have:=wG.1 hj; omega)
        rw [Finset.prod_range_succ,kC]
        have hb : ∀ T ∈ A',(if T ∈ av (A'.erase T) then g (A'.erase T) else 0) *
            ((∏ j ∈ zI i,z j) * z i) ≤ (i.factorial : ℝ):=by
          intro T _
          split_ifs with hav
          swap
          · rw [zero_mul]; positivity
          by_cases hμ : μ (A'.erase T) = 0
          · simp only [g,hμ,zero_div,zero_mul]; positivity
          obtain ⟨l1,l2,l3⟩:=m2 _ hμ
          have hzz:=hZ i (by omega) _ l1 l3
          have hZp : (0 : ℝ) < ((av (A'.erase T)).card : ℝ):=hzi.trans_le hzz
          have hm3:=m3 (A'.erase T)
          have hnn : 0 ≤ μ (A'.erase T) * ∏ j ∈ zI i,z j:=mul_nonneg (m1 _) hPz.le
          calc g (A'.erase T) * ((∏ j ∈ zI i,z j) * z i)
              = (μ (A'.erase T) * ∏ j ∈ zI i,z j) *
                (z i / ((av (A'.erase T)).card : ℝ)):=by simp only [g]; ring
            _ ≤ (μ (A'.erase T) * ∏ j ∈ zI i,z j) * 1:=by
                apply mul_le_mul_of_nonneg_left _ hnn
                rw [div_le_one hZp]; exact hzz
            _ ≤ _:=by rw [mul_one]; exact hm3
        refine (zG hb).trans ?_
        rw [zN,(hνs A' hν).2,nsmul_eq_mul,Nat.factorial_succ]
        push_cast; exact le_rfl
      · refine m4.trans ?_
        have s1 : ∑ A,μ A * (1 - Ψ i A) ≤
            ∑ A,∑ T ∈ av A,g A * (1 - Ψ (i+1) (insert T A)):=by
          apply zG
          intro A _
          by_cases hμ : μ A = 0
          · simp [g,hμ]
          obtain ⟨l1,l2,l3⟩:=m2 _ hμ
          have hzz:=hZ i (by omega) _ l1 l3
          have hZp : (0 : ℝ) < ((av A).card : ℝ):=hzi.trans_le hzz
          have hs:=hstep i (by omega) A l1 l3
          rw [← zQ,qU,zN,nsmul_eq_mul,mul_one]
          have : μ A * (1 - Ψ i A) = g A * ((av A).card - (av A).card * Ψ i A):=by
            simp only [g]; field_simp
          rw [this]
          apply mul_le_mul_of_nonneg_left _ (hg0 A)
          linarith
        rw [hsum] at s1
        refine s1.trans (zG ?_)
        intro A' _
        dsimp only
        split_ifs with hG
        · exact le_rfl
        · rw [zero_mul]
          have:=hbad (i+1) him A' hG
          exact mul_nonpos_of_nonneg_of_nonpos (hν0 A') (by linarith)
  obtain ⟨μ,m1,m2,m3,m4⟩:=main m le_rfl
  let 𝒢 : Finset (System n):=zA.filter (fun A => Lin A ∧ Good m A)
  have c1 : Set.ncard {A : System n | Lin A ∧ Good m A} = 𝒢.card:=by
    rw [← Set.ncard_coe_finset]; congr 1; ext A; simp [𝒢]
  rw [c1]
  have hP : 0 < ∏ j ∈ zI m,z j :=
    kD fun j hj => hz j (wG.1 hj)
  calc (1/2 : ℝ) * ∏ i ∈ zI m,z i
      ≤ (∑ A,μ A * (1 - Ψ m A)) * ∏ i ∈ zI m,z i:=by gcongr
    _ = ∑ A,μ A * (1 - Ψ m A) * ∏ i ∈ zI m,z i:=kC _ _ _
    _ ≤ ∑ A,if A ∈ 𝒢 then (m.factorial : ℝ) else 0:=by
        apply zG
        intro A _
        by_cases hμ : μ A = 0
        · rw [hμ,zero_mul,zero_mul]; split_ifs <;> positivity
        obtain ⟨l1,l2,l3⟩:=m2 _ hμ
        rw [if_pos (zC.2 ⟨zF _,l1,l3⟩)]
        refine le_trans ?_ (m3 A)
        have:=mul_nonneg (mul_nonneg (m1 A) (hΨnn A)) hP.le
        nlinarith
    _ = _:=by
        rw [Finset.sum_ite_mem,Finset.univ_inter,zN,nsmul_eq_mul,mul_comm]
def GoodS {n : ℕ} (𝒮 : Finset (Finset (Fin n))) (p e : ℝ) (A : System n) : Prop :=
  ∀ S ∈ 𝒮,|((cn A S).card : ℝ) - p^S.card * n| ≤ e * (p^S.card * n)
lemma good_Z' {n : ℕ} {H : ℕ} (hH : 2 ≤ H) {𝒮 : Finset (Finset (Fin n))} (h𝒮 : ∀ S ∈ 𝒮,S.card ≤ H) (h𝒮1 : ∀ v,{v} ∈ 𝒮) {p e : ℝ} (hp : 0 < p) (he0 : 0 ≤ e) (he1 : e ≤ 1/10)
    {A : System n} (h𝒮2 : ∀ v w,v ≠ w → (∀ B ∈ A,¬ (v ∈ B ∧ w ∈ B)) → {v,w} ∈ 𝒮) (hG : GoodS 𝒮 p e A) :
    (1 - e)^2 * (p^3 * (n : ℝ)^3) ≤ 6 * ((avail A).card : ℝ) ∧
    6 * ((avail A).card : ℝ) ≤ (1 + e)^2 * (p^3 * (n : ℝ)^3):=by
  have h6 : 6 * ((avail A).card : ℝ) =
      ∑ v : Fin n,∑ w ∈ cn A {v},((cn A {v,w}).card : ℝ):=by exact_mod_cast six_Z A
  have h1 : ∀ v,|((cn A {v}).card : ℝ) - p * n| ≤ e * (p * n):=by
    intro v
    have:=hG {v} (h𝒮1 v)
    simpa using this
  have h2 : ∀ v,∀ w ∈ cn A {v},|((cn A {v,w}).card : ℝ) - p^2 * n| ≤ e * (p^2 * n):=by
    intro v w hw
    simp only [cn,zC,zF,true_and,zL,
        forall_eq] at hw
    have hne : v ≠ w:=hw.1.symm
    have:=hG {v,w} (h𝒮2 v w hne hw.2)
    rw [qS hne] at this
    exact this
  have hn : (0 : ℝ) ≤ n:=qL _
  have he2 : 0 ≤ 1 - e:=by linarith
  rw [h6]
  constructor
  · calc (1 - e)^2 * (p^3 * (n : ℝ)^3) = ∑ v : Fin n,((1 - e) * (p * n)) * ((1 - e) * (p^2 * n)):=by
          simp only [zN,zR,zX,nsmul_eq_mul]; ring
      _ ≤ _:=by
          apply zG
          intro v _
          calc ((1 - e) * (p * n)) * ((1 - e) * (p^2 * n)) ≤
              ((cn A {v}).card : ℝ) * ((1 - e) * (p^2 * n)):=by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                linarith [(abs_le.1 (h1 v)).1]
            _ = ∑ w ∈ cn A {v},(1 - e) * (p^2 * n):=by simp
            _ ≤ _:=zG fun w hw => by linarith [(abs_le.1 (h2 v w hw)).1]
  · calc _ ≤ ∑ v : Fin n,((1 + e) * (p * n)) * ((1 + e) * (p^2 * n)):=by
          apply zG
          intro v _
          calc _ ≤ ∑ w ∈ cn A {v},(1 + e) * (p^2 * n) :=
                zG fun w hw => by linarith [(abs_le.1 (h2 v w hw)).2]
            _ = ((cn A {v}).card : ℝ) * ((1 + e) * (p^2 * n)):=by simp
            _ ≤ _:=by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                linarith [(abs_le.1 (h1 v)).2]
      _ = _:=by
          simp only [zN,zR,zX,nsmul_eq_mul]; ring
lemma good_D' {n : ℕ} {H : ℕ} (hH : 2 ≤ H) {𝒮 : Finset (Finset (Fin n))} (h𝒮 : ∀ S ∈ 𝒮,S.card ≤ H) (h𝒮1 : ∀ v,{v} ∈ 𝒮) (hn : 1 ≤ n) {p e r : ℝ} (hp : 0 < p) (he0 : 0 ≤ e)
    (he1 : e ≤ 1/10) (hr : r * (p * (n : ℝ)^2) = 6) (hHe : (H : ℝ) ≤ e * (p^2 * n))
    {A : System n} (h𝒮2 : ∀ v w,v ≠ w → (∀ B ∈ A,¬ (v ∈ B ∧ w ∈ B)) → {v,w} ∈ 𝒮) (hG : GoodS 𝒮 p e A) (S : Finset (Fin n)) (hS : S.card ≤ H) :
    ∑ T ∈ avail A,(DD A S T : ℝ) ≤
      (avail A).card * (S.card * r * (cn A S).card * (1 + 4 * e)) ∧
    (avail A).card * (S.card * r * (cn A S).card * (1 - 4 * e)) ≤ ∑ T ∈ avail A,(DD A S T : ℝ):=by
  obtain ⟨z1,z2⟩:=good_Z' hH h𝒮 h𝒮1 hp he0 he1 h𝒮2 hG
  obtain ⟨d1,d2⟩:=sum_DD A S
  have d1' : ∑ T ∈ avail A,(DD A S T : ℝ) ≤ ∑ v ∈ cn A S,∑ s ∈ S,((cn A {v,s}).card : ℝ):=by
    exact_mod_cast d1
  have d2' : ∑ v ∈ cn A S,∑ s ∈ S,((cn A {v,s}).card : ℝ) ≤
      ∑ T ∈ avail A,(DD A S T : ℝ) + (cn A S).card * (S.card : ℝ)^2:=by exact_mod_cast d2
  have hn0 : (0 : ℝ) < n:=by exact_mod_cast hn
  have hpn : 0 < p * (n : ℝ)^2:=by positivity
  have hrp : 0 < r:=by by_contra hc; nlinarith
  have h2 : ∀ v ∈ cn A S,∀ s ∈ S,|((cn A {v,s}).card : ℝ) - p^2 * n| ≤ e * (p^2 * n):=by
    intro v hv s hs
    have hne : v ≠ s:=((zC.1 hv).2 s hs).1
    have:=hG {v,s} (h𝒮2 v s hne (fun B hB h => ((zC.1 hv).2 s hs).2 B hB h.symm))
    rw [qS hne] at this
    exact this
  have hSH : (S.card : ℝ) ≤ H:=by exact_mod_cast hS
  obtain ⟨X,hX⟩ : ∃ X : ℝ,X = (cn A S).card:=⟨_,rfl⟩
  obtain ⟨N,hN⟩ : ∃ N : ℝ,N = (avail A).card:=⟨_,rfl⟩
  obtain ⟨k,hk⟩ : ∃ k : ℝ,k = S.card:=⟨_,rfl⟩
  have hX0 : 0 ≤ X:=by rw [hX]; positivity
  have hk0 : 0 ≤ k:=by rw [hk]; positivity
  have u1 : ∑ v ∈ cn A S,∑ s ∈ S,((cn A {v,s}).card : ℝ) ≤ X * (k * ((1 + e) * (p^2 * n))):=by
    calc _ ≤ ∑ v ∈ cn A S,∑ s ∈ S,(1 + e) * (p^2 * n) :=
          zG fun v hv => zG fun s hs => by
            linarith [(abs_le.1 (h2 v hv s hs)).2]
      _ = _:=by simp [hX,hk]
  have u2 : X * (k * ((1 - e) * (p^2 * n))) ≤ ∑ v ∈ cn A S,∑ s ∈ S,((cn A {v,s}).card : ℝ):=by
    calc _ = ∑ v ∈ cn A S,∑ s ∈ S,(1 - e) * (p^2 * n):=by simp [hX,hk]
      _ ≤ _:=zG fun v hv => zG fun s hs => by
            linarith [(abs_le.1 (h2 v hv s hs)).1]
  rw [← hX,← hk] at d2' ⊢
  rw [← hN] at z1 z2 ⊢
  have e3 : r * (p^3 * (n : ℝ)^3) = 6 * (p^2 * n):=by
    calc r * (p^3 * (n : ℝ)^3) = (r * (p * (n : ℝ)^2)) * (p^2 * n):=by ring
      _ = _:=by rw [hr]
  have n1 : (1 - e)^2 * (p^2 * n) ≤ N * r:=by
    have:=mul_le_mul_of_nonneg_left z1 hrp.le
    nlinarith
  have n2 : N * r ≤ (1 + e)^2 * (p^2 * n):=by
    have:=mul_le_mul_of_nonneg_left z2 hrp.le
    nlinarith
  have hq : 0 < p^2 * (n : ℝ):=by positivity
  have hXk : 0 ≤ X * k:=mul_nonneg hX0 hk0
  constructor
  · refine d1'.trans (u1.trans ?_)
    have g1 : (1 + e) * (p^2 * n) ≤ N * r * (1 + 4 * e):=by
      have a1 : (1 - e)^2 * (p^2 * n) * (1 + 4 * e) ≤ N * r * (1 + 4 * e):=by gcongr
      have a2 : (1 + e) ≤ (1 - e)^2 * (1 + 4 * e):=by nlinarith [mul_nonneg he0 (by linarith : 0 ≤ 1/10 - e),pow_nonneg he0 3]
      have a3:=mul_le_mul_of_nonneg_right a2 hq.le
      linarith
    have:=mul_le_mul_of_nonneg_left g1 hXk
    linarith
  · have g1 : N * r * (1 - 4 * e) ≤ (1 - 2 * e) * (p^2 * n):=by
      have a1 : N * r * (1 - 4 * e) ≤ (1 + e)^2 * (p^2 * n) * (1 - 4 * e) :=
        mul_le_mul_of_nonneg_right n2 (by linarith)
      have a2 : (1 + e)^2 * (1 - 4 * e) ≤ 1 - 2 * e:=by nlinarith [pow_nonneg he0 3,pow_nonneg he0 2]
      have a3:=mul_le_mul_of_nonneg_right a2 hq.le
      linarith
    have g2:=mul_le_mul_of_nonneg_left g1 hXk
    have g3 : X * k^2 ≤ X * k * (e * (p^2 * n)):=by
      have : X * k^2 = X * k * k:=by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ hXk
      rw [hk]; linarith
    linarith
noncomputable def PotS {n : ℕ} (𝒮 : Finset (Finset (Fin n))) (p e l : ℝ) (A : System n) : ℝ :=
  ∑ S ∈ 𝒮,
    (zE (l * (1 * (((cn A S).card : ℝ) / (p^S.card * n) - 1) - e)) +
     zE (l * (-1 * (((cn A S).card : ℝ) / (p^S.card * n) - 1) - e)))
lemma pot_nonneg' {n : ℕ} (𝒮 : Finset (Finset (Fin n))) (p e l : ℝ) (A : System n) : 0 ≤ PotS 𝒮 p e l A :=
  wC fun _ _ => by positivity
lemma pot_bad' {n : ℕ} (hn : 1 ≤ n) (𝒮 : Finset (Finset (Fin n))) (p e l : ℝ) (hp : 0 < p) (hl : 0 < l) (A : System n)
    (h : ¬ GoodS 𝒮 p e A) : 1 ≤ PotS 𝒮 p e l A:=by
  unfold GoodS at h
  push Not at h
  obtain ⟨S,hS,hlt⟩:=h
  have hn0 : (0 : ℝ) < n:=by exact_mod_cast hn
  have hG : 0 < p^S.card * (n : ℝ):=by positivity
  refine le_trans ?_ (Finset.single_le_sum (f:=fun S : Finset (Fin n) =>
    (zE (l * (1 * (((cn A S).card : ℝ) / (p^S.card * n) - 1) - e)) +
     zE (l * (-1 * (((cn A S).card : ℝ) / (p^S.card * n) - 1) - e))))
    (fun _ _ => by positivity) hS)
  rcases lt_abs.1 hlt with h1 | h1
  · have : e < ((cn A S).card : ℝ) / (p^S.card * n) - 1:=by
      rw [lt_sub_iff_add_lt,lt_div_iff₀ hG]; linarith
    have h2 : 1 ≤ zE (l * (1 * (((cn A S).card : ℝ) / (p^S.card * n) - 1) - e)) :=
      Real.one_le_exp (mul_nonneg hl.le (by linarith))
    linarith [qV (l * (-1 * (((cn A S).card : ℝ) / (p^S.card * n) - 1) - e))]
  · have : ((cn A S).card : ℝ) / (p^S.card * n) < 1 - e:=by
      rw [div_lt_iff₀ hG]; linarith
    have h2 : 1 ≤ zE (l * (-1 * (((cn A S).card : ℝ) / (p^S.card * n) - 1) - e)) :=
      Real.one_le_exp (mul_nonneg hl.le (by linarith))
    linarith [qV (l * (1 * (((cn A S).card : ℝ) / (p^S.card * n) - 1) - e))]
lemma pot_step' {n H K : ℕ} (hH : 2 ≤ H) {𝒮 : Finset (Finset (Fin n))} (h𝒮 : ∀ S ∈ 𝒮,S.card ≤ H) (h𝒮1 : ∀ v,{v} ∈ 𝒮) (hK : K = 5 * H + 3) (hn : 1 ≤ n) {p e r l δ : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (he0 : 0 < e) (he1 : e ≤ 1/10) (hr : r * (p * (n : ℝ)^2) = 6)
    (hl : 1 ≤ l) (ha : (2 + 6 * l) * (H : ℝ)^2 * r ≤ e) (hb : 24 * l * H ≤ e * (p^H * n))
    (hc : 8 * l * (K : ℝ)^2 * e * r ≤ 1) (hδ : δ = e / (1 - r)^K - e)
    {A : System n} (h𝒮2 : ∀ v w,v ≠ w → (∀ B ∈ A,¬ (v ∈ B ∧ w ∈ B)) → {v,w} ∈ 𝒮) (hG : GoodS 𝒮 p e A) :
    ∑ T ∈ avail A,PotS 𝒮 (p * (1 - r)) (e + δ) l (insert T A) ≤
      ((avail A).card : ℝ) * PotS 𝒮 p e l A:=by
  have hn0 : (0 : ℝ) < n:=by exact_mod_cast hn
  have hpn : 0 < p * (n : ℝ)^2:=by positivity
  have hrp : 0 < r:=by by_contra hc; nlinarith
  have hH2 : (2 : ℝ) ≤ H:=by exact_mod_cast hH
  have hKr : (K : ℝ) = 5 * H + 3:=by rw [hK]; push_cast; ring
  have hl0 : 0 < l:=by linarith
  have hlH : l * (H * r) ≤ 1/120:=by
    have h1 : 0 ≤ l * (H * r):=by positivity
    have h2 : 0 ≤ (H : ℝ)^2 * r:=by positivity
    have h3 : l * (H * r) * 2 ≤ l * (H * r) * H:=by gcongr
    have h4 : (2 + 6 * l) * (H : ℝ)^2 * r = 2 * ((H : ℝ)^2 * r) + 6 * (l * (H * r) * H):=by ring
    linarith
  have hHr0 : 0 ≤ (H : ℝ) * r:=by positivity
  have hHr : (H : ℝ) * r ≤ 1/120:=by
    have : 1 * (H * r) ≤ l * (H * r):=by gcongr
    linarith
  have hrs : r ≤ 1/240:=by nlinarith
  have hKr2 : (K : ℝ) * r ≤ 1/2:=by rw [hKr]; linarith
  have hKr0 : 0 ≤ (K : ℝ) * r:=by positivity
  obtain ⟨q1,q2⟩:=pow_bounds r hrp.le (by linarith) K
  have hw : 0 < (1 - r)^K:=pow_pos (by linarith) K
  have hδ1 : K * (e * r) ≤ δ:=by
    rw [hδ,le_sub_iff_add_le,le_div_iff₀ hw]
    have:=mul_le_mul_of_nonneg_left q2 he0.le
    linarith
  have hδ2 : δ ≤ 2 * (K * (e * r)):=by
    rw [hδ,sub_le_iff_le_add,div_le_iff₀ hw]
    have h1 : 1 ≤ (1 + 2 * (K * r)) * (1 - r)^K:=by
      have : (1 + 2 * (K * r)) * (1 - K * r) ≤ (1 + 2 * (K * r)) * (1 - r)^K:=by gcongr
      nlinarith
    have:=mul_le_mul_of_nonneg_left h1 he0.le
    linarith
  have hδ0 : 0 ≤ δ:=le_trans (by positivity) hδ1
  have hHe : (H : ℝ) ≤ e * (p^2 * n):=by
    have h1 : p^H ≤ p^2:=pow_le_pow_of_le_one hp.le hp1 hH
    have h2 : e * (p^H * n) ≤ e * (p^2 * n):=by gcongr
    have h3 : 1 * (H : ℝ) ≤ l * H:=by gcongr
    linarith
  unfold PotS
  rw [qD,zQ]
  apply zG
  intro S hS
  have hSH:=h𝒮 S hS
  obtain ⟨D1,D2⟩:=good_D' hH h𝒮 h𝒮1 hn hp he0.le he1 hr hHe h𝒮2 hG S hSH
  rw [zW,mul_add]
  have hSHr : (S.card : ℝ) ≤ H:=by exact_mod_cast hSH
  obtain ⟨k,hk⟩ : ∃ k,k = S.card:=⟨_,rfl⟩
  have hgood:=hG S hS
  rw [← hk] at D1 D2 hSHr hgood ⊢
  have hGpos : 0 < p^k * (n : ℝ):=by positivity
  obtain ⟨w1,w2⟩:=pow_bounds r hrp.le (by linarith) k
  have hkr : (k : ℝ) * r ≤ H * r:=by gcongr
  have hkr0 : 0 ≤ (k : ℝ) * r:=by positivity
  have hGe : p^H * (n : ℝ) ≤ p^k * n:=by
    have : p^H ≤ p^k:=pow_le_pow_of_le_one hp.le hp1 (by omega)
    gcongr
  have hlG : 24 * l * H / (p^k * n) ≤ e:=by
    rw [div_le_iff₀ hGpos]
    refine hb.trans ?_
    gcongr
  have hpow : ∀ T ∈ avail A,((cn (insert T A) S).card : ℝ) / ((p * (1 - r))^k * n) =
      (((cn A S).card : ℝ) - DD A S T) / (p^k * n * (1 - r)^k):=by
    intro T _
    have : ((cn (insert T A) S).card : ℝ) + DD A S T = (cn A S).card:=by
      exact_mod_cast cn_insert A S T
    rw [← this,mul_pow]; congr 1 <;> ring
  have her : 0 < e * r:=by positivity
  have hc1 : 5 * e * (k * r) + 2 * (k * r)^2 +
      2 * l * (3 * (k * r)^2 + 12 * (k * r) / (p^k * n) + δ^2) ≤ δ:=by
    have t1 : 5 * e * (k * r) ≤ 5 * e * (H * r):=by gcongr
    have t2 : (2 + 6 * l) * (k * r)^2 ≤ e * r:=by
      calc (2 + 6 * l) * (k * r)^2 ≤ (2 + 6 * l) * (H * r)^2:=by gcongr
        _ = ((2 + 6 * l) * (H : ℝ)^2 * r) * r:=by ring
        _ ≤ e * r:=by gcongr
    have t3 : 24 * l * (k * r) / (p^k * n) ≤ e * r:=by
      calc 24 * l * (k * r) / (p^k * n) ≤ 24 * l * (H * r) / (p^k * n):=by gcongr
        _ = (24 * l * H / (p^k * n)) * r:=by ring
        _ ≤ e * r:=by gcongr
    have t4 : 2 * l * δ^2 ≤ e * r:=by
      calc 2 * l * δ^2 ≤ 2 * l * (2 * (K * (e * r)))^2:=by gcongr
        _ = (8 * l * (K : ℝ)^2 * e * r) * (e * r):=by ring
        _ ≤ 1 * (e * r):=by gcongr
        _ = _:=one_mul _
    have t5 : 2 * l * (12 * (k * r) / (p^k * n)) = 24 * l * (k * r) / (p^k * n):=by ring
    have t6 : (K : ℝ) * (e * r) = 5 * e * (H * r) + 3 * (e * r):=by rw [hKr]; ring
    linarith
  have hc2 : l * (13/10 * (k * r) + 4 / (p^k * n) + δ) ≤ 1:=by
    have t1 : l * (k * r) ≤ l * (H * r):=by gcongr
    have t2 : l * (4 / (p^k * n)) ≤ 1/10:=by
      have : l * (4 / (p^k * n)) * 12 ≤ 24 * l * H / (p^k * n):=by
        calc l * (4 / (p^k * n)) * 12 = 24 * l * 2 / (p^k * n):=by ring
          _ ≤ _:=by gcongr
      linarith
    have t3 : l * δ ≤ 1/4:=by
      have hK1 : (1 : ℝ) ≤ K:=by rw [hKr]; linarith
      have a0 : 0 ≤ l * (K * (e * r)):=by positivity
      have a1 : l * (K * (e * r)) * 1 ≤ l * (K * (e * r)) * K:=by gcongr
      have a2 : 8 * l * (K : ℝ)^2 * e * r = 8 * (l * (K * (e * r)) * K):=by ring
      have a3 : l * δ ≤ l * (2 * (K * (e * r))):=by gcongr
      linarith
    linarith
  have hb2 : (k : ℝ) * r - (k * r)^2 ≤ 1 - (1 - r)^k:=by
    have h1 : (1 - r)^k ≤ 1:=pow_le_one₀ (by linarith) (by linarith)
    by_contra hcon
    push Not at hcon
    have h2 : (1 - k * r + (k * r)^2) * (1 + k * r) < (1 - r)^k * (1 + k * r) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have h3 : (1 - k * r + (k * r)^2) * (1 + k * r) = 1 + ((k : ℝ) * r)^3:=by ring
    have h4 : 0 ≤ ((k : ℝ) * r)^3:=by positivity
    linarith
  have hXb : ((cn A S).card : ℝ) ≤ 11/10 * (p^k * n):=by
    have:=(abs_le.1 hgood).2
    have h2 : e * (p^k * n) ≤ 1/10 * (p^k * n):=by gcongr
    linarith
  have key : ∀ σ : ℝ,(σ = 1 ∨ σ = -1) →
      ∑ T ∈ avail A,zE (l * (σ * (((cn (insert T A) S).card : ℝ) /
        ((p * (1 - r))^k * n) - 1) - (e + δ))) ≤
      (avail A).card * zE (l * (σ * (((cn A S).card : ℝ) / (p^k * n) - 1) - e)):=by
    intro σ hσ
    rw [zJ rfl fun T hT => by rw [hpow T hT]]
    exact one_term (avail A) (fun T => (DD A S T : ℝ)) (fun T _ => qL _)
      (fun T hT => by exact_mod_cast DD_le A S T hT) _ _ _ (k * r) e δ l σ hσ hGpos
      (qL _) hXb hkr0 (by linarith) he0.le he1 (by linarith) (by linarith) hb2
      hl0.le hδ0 D1 D2 hc1 hc2
  exact add_le_add (key 1 (Or.inl rfl)) (key (-1) (Or.inr rfl))
set_option maxHeartbeats 1600000 in
lemma greedy_run' {n H K m i0 : ℕ} (hH : 2 ≤ H) {𝒮 : Finset (Finset (Fin n))} (h𝒮 : ∀ S ∈ 𝒮,S.card ≤ H)
    (h𝒮1 : ∀ v,{v} ∈ 𝒮) (hK : K = 5 * H + 3) (hn : 1 ≤ n) (P e0 l κ : ℝ)
    (hP : 0 < P) (he0 : 0 < e0) (hl : 1 ≤ l)
    (hm : ∀ i ≤ m,P ≤ 1 - i / ((n : ℝ)^2 / 6))
    (ha : (2 + 6 * l) * (H : ℝ)^2 * (6 / (P * (n : ℝ)^2)) ≤ e0)
    (hb : 24 * l * H ≤ e0 * (P^H * n))
    (hc : 8 * l * (K : ℝ)^2 * (e0 / P^K) * (6 / (P * (n : ℝ)^2)) ≤ 1)
    (hd : e0 / P^K ≤ 1/10) (hd' : e0 / P^K ≤ 1 - zE (-κ / 2))
    (hf : H * zB n + 4 ≤ l * (e0 / 2)) (hi0 : i0 ≤ m) (A0 : System n)
    (h𝒮2 : ∀ v w,v ≠ w → (∀ B ∈ A0,¬ (v ∈ B ∧ w ∈ B)) → {v,w} ∈ 𝒮)
    (hinit : ∀ S ∈ 𝒮,|((cn A0 S).card : ℝ) - (1 - i0 / ((n : ℝ)^2 / 6))^S.card * n| ≤
      e0 / 2 * ((1 - i0 / ((n : ℝ)^2 / 6))^S.card * n)) :
    (1/2 : ℝ) * ∏ i ∈ zI (m - i0),
        (zE (-κ) * ((1 - ((i0 + i : ℕ) : ℝ) / ((n : ℝ)^2 / 6))^3 * (n : ℝ)^3 / 6)) ≤
      ((m - i0).factorial : ℝ) * (Set.ncard {A : System n | (Linear A ∧ ∀ T ∈ A,T ∈ avail A0) ∧
        GoodS 𝒮 (1 - m / ((n : ℝ)^2 / 6)) (e0 / (1 - m / ((n : ℝ)^2 / 6))^K) (A0 ∪ A)} : ℝ):=by
  have hn0 : (0 : ℝ) < n:=by exact_mod_cast hn
  have hl0 : 0 < l:=by linarith
  obtain ⟨π,hπ⟩ : ∃ π : ℕ → ℝ,π = fun i : ℕ => 1 - ((i0 + i : ℕ) : ℝ) / ((n : ℝ)^2 / 6):=⟨_,rfl⟩
  have hπP : ∀ i ≤ m - i0,P ≤ π i:=by intro i hi; rw [hπ]; exact hm (i0 + i) (by omega)
  have hπ1 : ∀ i,π i ≤ 1:=by
    intro i; rw [hπ]; try dsimp only
    have : (0 : ℝ) ≤ ((i0 + i : ℕ) : ℝ) / ((n : ℝ)^2 / 6):=by positivity
    linarith
  have hπ0 : π 0 = 1 - i0 / ((n : ℝ)^2 / 6):=by rw [hπ]; simp
  have hπm : π (m - i0) = 1 - m / ((n : ℝ)^2 / 6):=by
    rw [hπ]; try dsimp only
    rw [jK hi0]
  have heπ : ∀ i ≤ m - i0,e0 / (π i)^K ≤ e0 / P^K:=by
    intro i hi
    have:=hπP i hi
    gcongr
  have heπ0 : ∀ i ≤ m - i0,e0 ≤ e0 / (π i)^K:=by
    intro i hi
    have h1:=hP.trans_le (hπP i hi)
    rw [le_div_iff₀ (by positivity)]
    have:=pow_le_one₀ h1.le (hπ1 i) (n:=K)
    nlinarith
  have hp00 : 0 < π 0:=hP.trans_le (hπP 0 (wZ _))
  have hP1 : P ≤ 1:=(hπP 0 (wZ _)).trans (hπ1 0)
  have hlogn : 0 ≤ zB n:=vC (by exact_mod_cast hn)
  rw [← hπ0] at hinit
  have he00:=heπ0 0 (wZ _)
  have h𝒮A : ∀ A : System n,∀ v w,v ≠ w → (∀ B ∈ A0 ∪ A,¬ (v ∈ B ∧ w ∈ B)) → {v,w} ∈ 𝒮 :=
    fun A v w h h' => h𝒮2 v w h fun B hB => h' B (zU _ hB)
  have hsubA : ∀ A : System n,avail (A0 ∪ A) ⊆ avail A:=fun A T hT => by
    rw [mem_avail] at hT ⊢
    exact ⟨hT.1,fun B hB => hT.2 B (qF _ hB)⟩
  have hsubA0 : ∀ A : System n,avail (A0 ∪ A) ⊆ avail A0:=fun A T hT => by
    rw [mem_avail] at hT ⊢
    exact ⟨hT.1,fun B hB => hT.2 B (zU _ hB)⟩
  have hpr:=process' (n:=n) (fun A => avail (A0 ∪ A)) (fun A => Linear A ∧ ∀ T ∈ A,T ∈ avail A0)
    ⟨⟨by simp,by simp⟩,by simp⟩ hsubA
    (fun A T hA hT => ⟨avail_linear hA.1 (hsubA A hT),fun B hB => by
      rcases zK.1 hB with rfl | hB
      · exact hsubA0 A hT
      · exact hA.2 B hB⟩)
    (fun i A => GoodS 𝒮 (π i) (e0 / (π i)^K) (A0 ∪ A))
    (fun i A => PotS 𝒮 (π i) (e0 / (π i)^K) l (A0 ∪ A))
    (fun i => zE (-κ) * ((π i)^3 * (n : ℝ)^3 / 6)) (m - i0)
    (by
      intro i hi
      have:=hP.trans_le (hπP i hi.le)
      positivity)
    (fun A => pot_nonneg' _ _ _ _ _)
    (by
      try dsimp only
      intro S hS
      rw [kE]
      refine (hinit S hS).trans ?_
      have : 0 ≤ (π 0)^S.card * (n : ℝ):=by positivity
      apply mul_le_mul_of_nonneg_right _ this
      linarith)
    (by
      try dsimp only
      rw [kE]
      unfold PotS
      have h0 : ∀ S ∈ 𝒮,
          (zE (l * (1 * (((cn A0 S).card : ℝ) / ((π 0)^S.card * n) - 1) - e0 / (π 0)^K)) +
           zE (l * (-1 * (((cn A0 S).card : ℝ) / ((π 0)^S.card * n) - 1) - e0 / (π 0)^K))) ≤
          2 * zE (1 - l * (e0 / 2)):=by
        intro S hS
        have hG : 0 < (π 0)^S.card * (n : ℝ):=by positivity
        have h1:=abs_le.1 (hinit S hS)
        have h2 : ((cn A0 S).card : ℝ) / ((π 0)^S.card * n) - 1 ≤ e0 / 2:=by
          rw [sub_le_iff_le_add,div_le_iff₀ hG]; linarith [h1.2]
        have h3 : -(e0 / 2) ≤ ((cn A0 S).card : ℝ) / ((π 0)^S.card * n) - 1:=by
          rw [le_sub_iff_add_le,le_div_iff₀ hG]; linarith [h1.1]
        have a1 : zE (l * (1 * (((cn A0 S).card : ℝ) / ((π 0)^S.card * n) - 1) - e0 / (π 0)^K)) ≤
            zE (1 - l * (e0 / 2)):=by
          apply qR.2
          have : l * (1 * (((cn A0 S).card : ℝ) / ((π 0)^S.card * n) - 1) - e0 / (π 0)^K) ≤
            l * (-(e0 / 2)):=by gcongr; linarith
          linarith
        have a2 : zE (l * (-1 * (((cn A0 S).card : ℝ) / ((π 0)^S.card * n) - 1) - e0 / (π 0)^K)) ≤
            zE (1 - l * (e0 / 2)):=by
          apply qR.2
          have : l * (-1 * (((cn A0 S).card : ℝ) / ((π 0)^S.card * n) - 1) - e0 / (π 0)^K) ≤
            l * (-(e0 / 2)):=by gcongr; linarith
          linarith
        linarith
      refine (zG h0).trans ?_
      rw [zN,nsmul_eq_mul]
      have hfs:=few_subsets (zA : Finset (Fin n)) (by simpa using hn) (H : ℝ)
      have hfe : 𝒮.card ≤ ((zA : Finset (Fin n)).powerset.filter (fun T => (T.card : ℝ) ≤ (H : ℝ))).card:=by
        apply zM
        intro S hS; simpa using h𝒮 S hS
      have hfe' : (𝒮.card : ℝ) ≤ _:=(vP (α:=ℝ).2 hfe).trans hfs
      rw [zR,zX] at hfe'
      calc _ ≤ zE (1 + H * zB n) * (2 * zE (1 - l * (e0 / 2))):=by gcongr
        _ = 2 * zE (1 + H * zB n + (1 - l * (e0 / 2))):=by rw [qZ (1 + H * zB n)]; ring
        _ ≤ 2 * zE (-2):=by
          have : zE (1 + H * zB n + (1 - l * (e0 / 2))) ≤ zE (-2) :=
            qR.2 (by linarith)
          linarith
        _ ≤ 1/2:=by
          have h1 : zE (-2) = (zE 1 ^ 2)⁻¹:=by
            rw [wO,← vD]; norm_num
          have h2 : (4 : ℝ) ≤ zE 1 ^ 2:=by nlinarith [Real.exp_one_gt_d9]
          have h3 : (zE 1 ^ 2)⁻¹ ≤ (4 : ℝ)⁻¹:=inv_anti₀ (by norm_num) h2
          rw [h1]; linarith)
    (fun i hi A h => pot_bad' hn 𝒮 _ _ l (hP.trans_le (hπP i hi)) hl0 _ h)
    (by
      intro i hi A _ hG
      have hp:=hP.trans_le (hπP i hi.le)
      have e1:=heπ i hi.le
      have e2 : 0 ≤ e0 / (π i)^K:=by positivity
      obtain ⟨z1,_⟩:=good_Z' hH h𝒮 h𝒮1 hp e2 (e1.trans hd) (h𝒮A A) hG
      have h1 : zE (-κ) ≤ (1 - e0 / (π i)^K)^2:=by
        have h2 : zE (-κ/2) ≤ 1 - e0 / (π i)^K:=by linarith
        calc zE (-κ) = (zE (-κ/2))^2:=by rw [← vD]; congr 1; push_cast; ring
          _ ≤ _:=by gcongr
      have h3 : zE (-κ) * ((π i)^3 * (n : ℝ)^3) ≤
          (1 - e0 / (π i)^K)^2 * ((π i)^3 * (n : ℝ)^3):=by gcongr
      try dsimp only
      linarith)
    (by
      intro i hi A _ hG
      have hPi:=hπP i hi.le
      have hp:=hP.trans_le hPi
      have e1:=heπ i hi.le
      have e3:=heπ0 i hi.le
      have e2 : 0 < e0 / (π i)^K:=by positivity
      have hr : 6 / (π i * (n : ℝ)^2) ≤ 6 / (P * (n : ℝ)^2):=by gcongr
      have hsucc : π (i+1) = π i * (1 - 6 / (π i * (n : ℝ)^2)):=by
        have : π i * (1 - 6 / (π i * (n : ℝ)^2)) = π i - 6 / (n : ℝ)^2:=by field_simp
        rw [this,hπ]; try dsimp only; push_cast; field_simp; ring
      have hp':=hP.trans_le (hπP (i+1) hi)
      have:=pot_step' (l:=l) (δ:=e0 / (π (i+1))^K - e0 / (π i)^K) hH h𝒮 h𝒮1 hK hn hp (hπ1 i) e2 (e1.trans hd)
        (r:=6 / (π i * (n : ℝ)^2)) (by field_simp) hl
        (by refine le_trans ?_ (ha.trans e3); gcongr)
        (by refine hb.trans ?_; gcongr)
        (by refine le_trans ?_ hc; gcongr)
        (by rw [hsucc,mul_pow,div_div]) (h𝒮A A) hG
      rw [← hsucc,add_sub_cancel] at this
      try dsimp only
      simp only [Finset.union_insert]
      exact this)
  try dsimp only at hpr
  rw [hπm] at hpr
  rw [hπ] at hpr
  exact hpr
set_option maxHeartbeats 3000000 in
lemma greedy_count' (κ : ℝ) (hκ : 0 < κ) : ∃ N : ℕ,∀ n : ℕ,N ≤ n →
    ∀ (𝒮 : Finset (Finset (Fin n))) (A0 : System n) (i0 : ℕ),(∀ S ∈ 𝒮,S.card ≤ 2) → (∀ v,{v} ∈ 𝒮) →
      (∀ v w,v ≠ w → (∀ B ∈ A0,¬ (v ∈ B ∧ w ∈ B)) → {v,w} ∈ 𝒮) →
      (i0 : ℝ) ≤ (n : ℝ)^2 / 12 → 3 * i0 * zB n ≤ κ * (n : ℝ)^2 →
      (∀ S ∈ 𝒮,|((cn A0 S).card : ℝ) - (1 - i0 / ((n : ℝ)^2 / 6))^S.card * n| ≤
        (n : ℝ)^(-(1/4) : ℝ) / 2 * ((1 - i0 / ((n : ℝ)^2 / 6))^S.card * n)) →
      zE (-2 * κ * (n : ℝ)^2 + (n : ℝ)^2 / 6 * (zB n - 2)) ≤
        (Set.ncard {A : System n | (Linear A ∧ ∀ T ∈ A,T ∈ avail A0) ∧
          ∀ v,((cn (A0 ∪ A) {v}).card : ℝ) ≤ 2 * ((n : ℝ)^(-(1/400) : ℝ) * n)} : ℝ):=by
  obtain ⟨C,hC⟩ : ∃ C : ℕ,C = 0:=⟨_,rfl⟩
  obtain ⟨H,hHd⟩ : ∃ H,H = 2:=⟨_,rfl⟩
  obtain ⟨K,hK⟩ : ∃ K,K = 5 * H + 3:=⟨_,rfl⟩
  have hH : 2 ≤ H:=by omega
  have hH0 : (0 : ℝ) < H:=by exact_mod_cast (by omega : 0 < H)
  have hK0 : (0 : ℝ) < K:=by exact_mod_cast (by omega : 0 < K)
  obtain ⟨α,hαe⟩ : ∃ α : ℝ,α = 1/400:=⟨_,rfl⟩
  have hα : 0 < α:=by rw [hαe]; norm_num
  have hα1 : α * (12 * ((H : ℝ) + K + C + 2)) ≤ 1:=by
    rw [hαe,hK,hHd,hC]; norm_num
  have q1 : 0 ≤ α * H:=by positivity
  have q2 : 0 ≤ α * K:=by positivity
  have q3 : 0 ≤ α * C:=by positivity
  have hq : α * H + α * K + α * C + 2 * α ≤ 1/12:=by linarith
  have hκ2 : 0 < 1 - zE (-κ/2):=by
    have : zE (-κ/2) < 1:=by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have ev:=(ev_small (5/4 - α) (1 / (48 * (H : ℝ)^2)) (by linarith) (by positivity)).and
    ((ev_small (1/4 - α * H) (1 / (24 * H)) (by linarith) (by positivity)).and
    ((ev_small (7/4 - α * (K+1)) (1 / (48 * (K : ℝ)^2)) (by linarith) (by positivity)).and
    ((ev_small (1/4 - α * K - C * α) (1/10) (by linarith) (by positivity)).and
    ((ev_small (1/4 - α * K) (1 - zE (-κ/2)) (by linarith) hκ2).and
    ((ev_small (2 - α - C * α) (1 / (48 * H)) (by linarith) (by positivity)).and
    ((ev_log (1/4) (1 / (4 * H)) (by norm_num) (by positivity)).and
    ((ev_small (1/4) (1/16) (by norm_num) (by norm_num)).and
    ((ev_small α (1/4) hα (by norm_num)).and
    ((ev_log α κ hα hκ).and
    ((ev_log 1 1 one_pos one_pos).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (8 / κ))))))))))))
  obtain ⟨N,hN⟩:=Filter.eventually_atTop.1 ev
  refine ⟨N + 1,fun n hnN 𝒮 A0 i0 h𝒮 h𝒮1 h𝒮2 hi1 hi2 hinit => ?_⟩
  obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v8',v9,v10,v11⟩:=hN n (by omega)
  have hn : 1 ≤ n:=by omega
  have hn1 : (1 : ℝ) ≤ n:=by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n:=by linarith
  have hadd : ∀ x y : ℝ,(n : ℝ)^x * (n : ℝ)^y = (n : ℝ)^(x + y):=fun x y =>
    (vQ hn0 x y).symm
  have hpos : ∀ x : ℝ,0 < (n : ℝ)^x:=fun x => vR hn0 x
  have hsq : (n : ℝ)^2 = (n : ℝ)^(2 : ℝ):=by rw [← vE]; norm_num
  have hone : (n : ℝ) = (n : ℝ)^(1 : ℝ):=(wP _).symm
  obtain ⟨P,hP⟩ : ∃ P : ℝ,P = (n : ℝ)^(-α):=⟨_,rfl⟩
  have hPk : ∀ k : ℕ,P^k = (n : ℝ)^(-(α * k)):=by
    intro k; rw [hP,← vE,← kF hn0.le]; congr 1; ring
  have hP0 : 0 < P:=by rw [hP]; exact hpos _
  have hP1 : P ≤ 1:=by
    rw [hP]; exact jL hn1 (by linarith)
  obtain ⟨e0,he⟩ : ∃ e0 : ℝ,e0 = (n : ℝ)^(-(1/4) : ℝ):=⟨_,rfl⟩
  obtain ⟨l,hl⟩ : ∃ l : ℝ,l = (n : ℝ)^(1/2 : ℝ):=⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t : ℝ,t = (n : ℝ)^(-(C * α)):=⟨_,rfl⟩
  have he0 : 0 < e0:=by rw [he]; exact hpos _
  have hl1 : 1 ≤ l:=by rw [hl]; exact kG hn1 (by norm_num)
  have ht0 : 0 < t:=by rw [ht]; exact hpos _
  have ht1 : t ≤ 1:=by
    rw [ht]; exact jL hn1 (by linarith)
  have i1 : l * (1 / (P * (n : ℝ)^2)) = e0 * (n : ℝ)^(-(5/4 - α)):=by
    rw [mul_one_div,div_eq_iff (by positivity),hl,he,hP,hsq,hadd,hadd,hadd]; congr 1; ring
  have i2 : l = e0 * (P^H * n) * (n : ℝ)^(-(1/4 - α * H)):=by
    rw [hPk,hl,he]; rw [← kH hn0.ne',hadd,hadd]; congr 1; ring
  have i3 : l * (e0 / P^K) * (1 / (P * (n : ℝ)^2)) = (n : ℝ)^(-(7/4 - α * (K+1))):=by
    rw [mul_one_div,div_eq_iff (by positivity),mul_div_assoc',div_eq_iff (by positivity),
      hPk,hl,he,hP,hsq,hadd,hadd,hadd,hadd]; congr 1; ring
  have i4 : e0 / P^K = t * (n : ℝ)^(-(1/4 - α * K - C * α)):=by
    rw [div_eq_iff (by positivity),hPk,he,ht,hadd,hadd]; congr 1; ring
  have i5 : e0 / P^K = (n : ℝ)^(-(1/4 - α * K)):=by
    rw [div_eq_iff (by positivity),hPk,he,hadd]; congr 1; ring
  have i6 : 1 / (P * (n : ℝ)^2) = t * (n : ℝ)^(-(2 - α - C * α)):=by
    rw [div_eq_iff (by positivity),hP,ht,hsq,hadd,hadd,hadd]
    rw [show -(↑C * α) + -(2 - α - ↑C * α) + (-α + 2) = (0 : ℝ) by ring,Real.rpow_zero]
  have i7 : l * e0 = (n : ℝ)^(1/4 : ℝ):=by rw [hl,he,hadd]; congr 1; norm_num
  have i8 : (n : ℝ)^(1/4 : ℝ) * (n : ℝ)^(-(1/4) : ℝ) = 1:=by rw [hadd]; simp
  have i9 : P * (n : ℝ)^α = 1:=by rw [hP,hadd]; simp
  have hy1 : 6 * (1 / (P * (n : ℝ)^2)) * H ≤ t / 8:=by
    rw [i6]
    have : t * (n : ℝ)^(-(2 - α - C * α)) ≤ t * (1 / (48 * H)):=by gcongr
    calc 6 * (t * (n : ℝ)^(-(2 - α - C * α))) * H ≤ 6 * (t * (1 / (48 * H))) * H:=by gcongr
      _ = t / 8:=by field_simp; norm_num
  have heK : e0 / P^K ≤ t / 10:=by
    rw [i4]
    have : t * (n : ℝ)^(-(1/4 - α * K - C * α)) ≤ t * (1/10):=by gcongr
    linarith
  obtain ⟨Mr,hM⟩ : ∃ Mr : ℝ,Mr = (n : ℝ)^2 / 6:=⟨_,rfl⟩
  have hM0 : 0 < Mr:=by rw [hM]; positivity
  have hPM : 1 ≤ P * Mr:=by
    have h1 : 6 * (1 / (P * (n : ℝ)^2)) * 1 ≤ 6 * (1 / (P * (n : ℝ)^2)) * H:=by
      gcongr; exact_mod_cast (by omega : 1 ≤ H)
    have h2 : 6 / (P * (n : ℝ)^2) ≤ 1:=by
      have : 6 / (P * (n : ℝ)^2) = 6 * (1 / (P * (n : ℝ)^2)) * 1:=by ring
      linarith
    rw [div_le_one (by positivity)] at h2
    rw [hM]; linarith
  obtain ⟨m,hm⟩ : ∃ m,m = ⌊(1 - P) * Mr⌋₊:=⟨_,rfl⟩
  have hm1 : (m : ℝ) ≤ (1 - P) * Mr:=by
    rw [hm]; exact kI (mul_nonneg (by linarith) hM0.le)
  have hm2 : (1 - P) * Mr < m + 1:=by rw [hm]; exact jM _
  have hiP : ∀ i ≤ m,P ≤ 1 - i / ((n : ℝ)^2 / 6):=by
    intro i hi
    rw [← hM]
    have h1 : (i : ℝ) ≤ m:=by exact_mod_cast hi
    have : (i : ℝ) / Mr ≤ 1 - P:=by rw [div_le_iff₀ hM0]; linarith
    linarith
  have hi0m : i0 ≤ m:=by
    have h1 : (i0 : ℝ) < m + 1:=by
      have : P ≤ 1/4:=by rw [hP]; exact v8'
      have h2 : (1/4 : ℝ) ≤ P * Mr / (4 * P):=by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have h3 : 3 / 4 * Mr ≤ (1 - P) * Mr:=by gcongr; linarith
      rw [hM] at h3 hm2 hM0
      linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h1)
  have hrun0:=greedy_run' (n:=n) (H:=H) (K:=K) (m:=m) (i0:=i0) hH (fun S hS => (h𝒮 S hS).trans hH) h𝒮1 hK hn P e0 l κ hP0 he0 hl1 hiP
    (by
      calc (2 + 6 * l) * (H : ℝ)^2 * (6 / (P * (n : ℝ)^2)) ≤
            (2 * l + 6 * l) * (H : ℝ)^2 * (6 / (P * (n : ℝ)^2)):=by gcongr; linarith
        _ = 48 * (H : ℝ)^2 * (l * (1 / (P * (n : ℝ)^2))):=by ring
        _ = 48 * (H : ℝ)^2 * (e0 * (n : ℝ)^(-(5/4 - α))):=by rw [i1]
        _ ≤ 48 * (H : ℝ)^2 * (e0 * (1 / (48 * (H : ℝ)^2))):=by gcongr
        _ = e0:=by field_simp)
    (by
      calc 24 * l * H = 24 * H * (e0 * (P^H * n) * (n : ℝ)^(-(1/4 - α * H))):=by
            rw [← i2]; ring
        _ ≤ 24 * H * (e0 * (P^H * n) * (1 / (24 * H))):=by gcongr
        _ = _:=by field_simp)
    (by
      calc 8 * l * (K : ℝ)^2 * (e0 / P^K) * (6 / (P * (n : ℝ)^2)) =
            48 * (K : ℝ)^2 * (l * (e0 / P^K) * (1 / (P * (n : ℝ)^2))):=by ring
        _ = 48 * (K : ℝ)^2 * (n : ℝ)^(-(7/4 - α * (K+1))):=by rw [i3]
        _ ≤ 48 * (K : ℝ)^2 * (1 / (48 * (K : ℝ)^2)):=by gcongr
        _ = 1:=by field_simp)
    (by linarith) (by rw [i5]; exact v5)
    (by
      have i7' : l * (e0 / 2) = (n : ℝ)^(1/4 : ℝ) / 2:=by rw [← i7]; ring
      rw [i7']
      have a1 : H * zB n ≤ H * (1 / (4 * H) * (n : ℝ)^(1/4 : ℝ)):=by gcongr
      have a2 : H * (1 / (4 * H) * (n : ℝ)^(1/4 : ℝ)) = (n : ℝ)^(1/4 : ℝ) / 4:=by field_simp
      have a3 : (n : ℝ)^(1/4 : ℝ) * (n : ℝ)^(-(1/4) : ℝ) ≤ (n : ℝ)^(1/4 : ℝ) * (1/16):=by gcongr
      linarith) hi0m A0 h𝒮2 (by rw [he]; exact hinit)
  have hmM : (m : ℝ) + 1 ≤ Mr:=by linarith
  have hlow:=prod_lower n m κ Mr hn hM hmM
  rw [← hM] at hrun0 hiP
  have hsub : {A : System n | (Linear A ∧ ∀ T ∈ A,T ∈ avail A0) ∧ GoodS 𝒮 (1 - m / Mr) (e0 / (1 - m / Mr)^K) (A0 ∪ A)} ⊆
      {A : System n | (Linear A ∧ ∀ T ∈ A,T ∈ avail A0) ∧
          ∀ v,((cn (A0 ∪ A) {v}).card : ℝ) ≤ 2 * ((n : ℝ)^(-(1/400) : ℝ) * n)}:=by
    rintro A ⟨hA,hG⟩
    refine ⟨hA,fun v => ?_⟩
    obtain ⟨S,hSv⟩ : ∃ S : Finset (Fin n),S = {v}:=⟨_,rfl⟩
    have hg:=hG S (by rw [hSv]; exact h𝒮1 v)
    have hS : S.card = 1:=by rw [hSv]; simp
    have hαP : (n : ℝ)^(-(1/400) : ℝ) = P:=by rw [hP,hαe]
    rw [← hSv,hαP]
    obtain ⟨k,hk⟩ : ∃ k,k = S.card:=⟨_,rfl⟩
    rw [← hk] at hg
    obtain ⟨p,hp⟩ : ∃ p : ℝ,p = 1 - m / Mr:=⟨_,rfl⟩
    rw [← hp] at hg
    have hpP : P ≤ p:=by rw [hp]; exact hiP m le_rfl
    have hp0 : 0 < p:=hP0.trans_le hpP
    obtain ⟨y,hy⟩ : ∃ y : ℝ,y = 6 * (1 / (P * (n : ℝ)^2)):=⟨_,rfl⟩
    have hy0 : 0 ≤ y:=by rw [hy]; positivity
    rw [← hy] at hy1
    have hpy : p ≤ P * (1 + y):=by
      have e1 : P * (1 + y) = P + 1 / Mr:=by rw [hy,hM]; field_simp
      have e2 : p = (Mr - m) / Mr:=by rw [hp]; field_simp
      have e3 : P + 1 / Mr = (P * Mr + 1) / Mr:=by field_simp
      rw [e1,e2,e3]; gcongr; linarith
    have hkH : (k : ℝ) ≤ H:=by exact_mod_cast (by omega : k ≤ H)
    have hky : (k : ℝ) * y ≤ t / 8:=by
      have : (k : ℝ) * y ≤ H * y:=by gcongr
      linarith
    have hky0 : 0 ≤ (k : ℝ) * y:=by positivity
    have hyk : (1 + y)^k ≤ 1 + t / 4:=by
      calc (1 + y)^k ≤ (zE y)^k:=by
            gcongr; rw [add_comm]; exact kB y
        _ = zE (k * y):=by rw [vD]
        _ ≤ 1 + 2 * (k * y):=by
            have:=(abs_le.1 (jH
              (show |(k : ℝ) * y| ≤ 1 by rw [abs_of_nonneg hky0]; linarith))).2
            have h2 : ((k : ℝ) * y)^2 ≤ k * y:=by
              rw [pow_two]
              exact mul_le_of_le_one_left hky0 (by linarith)
            linarith
        _ ≤ _:=by linarith
    have hpk1 : P^k ≤ p^k:=by gcongr
    have hpk2 : p^k ≤ P^k * (1 + t / 4):=by
      calc p^k ≤ (P * (1 + y))^k:=by gcongr
        _ = P^k * (1 + y)^k:=mul_pow _ _ _
        _ ≤ _:=by gcongr
    have hee : e0 / p^K ≤ t / 10:=by
      refine le_trans ?_ heK
      gcongr
    have hPn : 0 < P^k * (n : ℝ):=by positivity
    have g1 : p^k * (n : ℝ) ≤ P^k * n * (1 + t / 4):=by
      calc p^k * (n : ℝ) ≤ (P^k * (1 + t / 4)) * n:=by gcongr
        _ = _:=by ring
    have g2 : P^k * (n : ℝ) ≤ p^k * n:=by gcongr
    have g3 : e0 / p^K * (p^k * n) ≤ t / 10 * (P^k * n * (1 + t / 4)):=by gcongr
    have g4 : t / 10 * (P^k * n * (1 + t / 4)) ≤ t / 10 * (P^k * n * 2):=by
      gcongr; linarith
    have hg':=abs_le.1 hg
    have g5 : 0 ≤ t * (P^k * n):=by positivity
    have hk1 : k = 1:=by omega
    subst hk1
    rw [pow_one] at g1 g2 g3 g4 g5 hg' hPn
    have g6 : t * (P * n) ≤ 1 * (P * n):=by gcongr
    linarith [hg'.2]
  have hc : (Set.ncard {A : System n | (Linear A ∧ ∀ T ∈ A,T ∈ avail A0) ∧ GoodS 𝒮 (1 - m / Mr) (e0 / (1 - m / Mr)^K) (A0 ∪ A)} : ℝ) ≤ Set.ncard {A : System n | (Linear A ∧ ∀ T ∈ A,T ∈ avail A0) ∧
          ∀ v,((cn (A0 ∪ A) {v}).card : ℝ) ≤ 2 * ((n : ℝ)^(-(1/400) : ℝ) * n)}:=by
    exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
  refine le_trans ?_ hc
  obtain ⟨CC,hCC⟩ : ∃ CC : ℝ,CC = (n : ℝ)^(3 * i0) * Set.ncard {A : System n | (Linear A ∧ ∀ T ∈ A,T ∈ avail A0) ∧ GoodS 𝒮 (1 - m / Mr) (e0 / (1 - m / Mr)^K) (A0 ∪ A)}:=⟨_,rfl⟩
  have hrun : (1/2 : ℝ) * ∏ i ∈ zI m,(zE (-κ) * ((1 - (i : ℝ) / Mr)^3 * (n : ℝ)^3 / 6)) ≤
      (m.factorial : ℝ) * CC:=by
    have hz0 : ∀ i ≤ m,0 ≤ zE (-κ) * ((1 - (i : ℝ) / Mr)^3 * (n : ℝ)^3 / 6):=by
      intro i hi
      have:=hP0.trans_le (hiP i hi)
      positivity
    have h1 : ∏ i ∈ zI m,(zE (-κ) * ((1 - (i : ℝ) / Mr)^3 * (n : ℝ)^3 / 6)) =
        (∏ i ∈ zI i0,(zE (-κ) * ((1 - (i : ℝ) / Mr)^3 * (n : ℝ)^3 / 6))) *
        ∏ i ∈ zI (m - i0),(zE (-κ) * ((1 - ((i0 + i : ℕ) : ℝ) / Mr)^3 * (n : ℝ)^3 / 6)):=by
      rw [← Finset.prod_range_add]; rw [jK hi0m]
    have h2 : ∏ i ∈ zI i0,(zE (-κ) * ((1 - (i : ℝ) / Mr)^3 * (n : ℝ)^3 / 6)) ≤ (n : ℝ)^(3 * i0):=by
      rw [pow_mul]
      calc _ ≤ ∏ i ∈ zI i0,(n : ℝ)^3:=by
            apply Finset.prod_le_prod
            · intro i hi; exact hz0 i ((wG.1 hi).le.trans hi0m)
            · intro i hi
              have w1:=hP0.trans_le (hiP i ((wG.1 hi).le.trans hi0m))
              have w2 : (1 - (i : ℝ) / Mr) ≤ 1:=by
                have : (0:ℝ) ≤ i / Mr:=by positivity
                linarith
              have w3 : (1 - (i : ℝ) / Mr)^3 ≤ 1:=pow_le_one₀ w1.le w2
              have w4 : zE (-κ) ≤ 1:=Real.exp_le_one_iff.2 (by linarith)
              calc _ ≤ 1 * (1 * (n : ℝ)^3 / 6):=by gcongr
                _ ≤ (n : ℝ)^3 := by have : 0 ≤ (n : ℝ)^3 := by positivity
                                    linarith
        _ = _:=by simp
    have h3 : (((m - i0).factorial : ℕ) : ℝ) ≤ m.factorial:=by
      exact_mod_cast Nat.factorial_le (Nat.sub_le _ _)
    have h4 : 0 ≤ ∏ i ∈ zI (m - i0),(zE (-κ) * ((1 - ((i0 + i : ℕ) : ℝ) / Mr)^3 * (n : ℝ)^3 / 6)) :=
      jB fun i hi => hz0 (i0 + i) (by have:=wG.1 hi; omega)
    rw [h1,hCC]
    calc _ ≤ (1/2 : ℝ) * ((n : ℝ)^(3 * i0) * ∏ i ∈ zI (m - i0),(zE (-κ) * ((1 - ((i0 + i : ℕ) : ℝ) / Mr)^3 * (n : ℝ)^3 / 6))):=by gcongr
      _ = (n : ℝ)^(3 * i0) * ((1/2 : ℝ) * ∏ i ∈ zI (m - i0),(zE (-κ) * ((1 - ((i0 + i : ℕ) : ℝ) / Mr)^3 * (n : ℝ)^3 / 6))):=by ring
      _ ≤ (n : ℝ)^(3 * i0) * (((m - i0).factorial : ℝ) * Set.ncard {A : System n | (Linear A ∧ ∀ T ∈ A,T ∈ avail A0) ∧ GoodS 𝒮 (1 - m / Mr) (e0 / (1 - m / Mr)^K) (A0 ∪ A)}):=by gcongr
      _ ≤ (n : ℝ)^(3 * i0) * ((m.factorial : ℝ) * Set.ncard {A : System n | (Linear A ∧ ∀ T ∈ A,T ∈ avail A0) ∧ GoodS 𝒮 (1 - m / Mr) (e0 / (1 - m / Mr)^K) (A0 ∪ A)}):=by gcongr
      _ = _:=by ring
  suffices hmain : zE (-κ * (n : ℝ)^2 + (n : ℝ)^2 / 6 * (zB n - 2)) ≤ CC by
    have q1 : (n : ℝ)^(3 * i0) ≤ zE (κ * (n : ℝ)^2):=by
      rw [← wF (show 0 < (n : ℝ)^(3 * i0) by positivity),wE]
      apply qR.2; push_cast; linarith
    rw [hCC] at hmain
    have q2 : zE (-κ * (n : ℝ)^2 + (n : ℝ)^2 / 6 * (zB n - 2)) ≤
        zE (κ * (n : ℝ)^2) * Set.ncard {A : System n | (Linear A ∧ ∀ T ∈ A,T ∈ avail A0) ∧ GoodS 𝒮 (1 - m / Mr) (e0 / (1 - m / Mr)^K) (A0 ∪ A)}:=hmain.trans (by gcongr)
    have q3 : zE (-κ * (n : ℝ)^2 + (n : ℝ)^2 / 6 * (zB n - 2)) =
        zE (κ * (n : ℝ)^2) * zE (-2 * κ * (n : ℝ)^2 + (n : ℝ)^2 / 6 * (zB n - 2)):=by
      rw [← qZ]; congr 1; ring
    rw [q3] at q2
    exact le_of_mul_le_mul_left q2 (qV _)
  have hzpos : ∀ i ∈ zI m,
      0 < zE (-κ) * ((1 - (i : ℝ) / Mr)^3 * (n : ℝ)^3 / 6):=by
    intro i hi
    have:=hP0.trans_le (hiP i (wG.1 hi).le)
    positivity
  have hfac : (0 : ℝ) < m.factorial:=by exact_mod_cast Nat.factorial_pos m
  have hprod : zE (∑ i ∈ zI m,zB (zE (-κ) *
      ((1 - (i : ℝ) / Mr)^3 * (n : ℝ)^3 / 6)) - zB (m.factorial : ℝ)) =
      (∏ i ∈ zI m,zE (-κ) * ((1 - (i : ℝ) / Mr)^3 * (n : ℝ)^3 / 6)) /
        m.factorial:=by
    rw [Real.exp_sub,wF hfac,Real.exp_sum]
    congr 1
    exact jN rfl fun i hi => wF (hzpos i hi)
  have hfin : zE (∑ i ∈ zI m,zB (zE (-κ) *
      ((1 - (i : ℝ) / Mr)^3 * (n : ℝ)^3 / 6)) - zB (m.factorial : ℝ)) * zE (-1) ≤
      CC:=by
    rw [hprod]
    have h1 : zE (-1) ≤ 1/2:=by
      rw [wO,one_div]
      apply inv_anti₀ (by norm_num)
      have:=kB (1 : ℝ); linarith
    have hpp:=kD hzpos
    calc _ ≤ (∏ i ∈ zI m,zE (-κ) * ((1 - (i : ℝ) / Mr)^3 * (n : ℝ)^3 / 6)) /
          (m.factorial : ℝ) * (1/2):=by gcongr
      _ = (1/2 * ∏ i ∈ zI m,zE (-κ) * ((1 - (i : ℝ) / Mr)^3 * (n : ℝ)^3 / 6)) /
          (m.factorial : ℝ):=by ring
      _ ≤ _:=by rw [div_le_iff₀ hfac,mul_comm CC]; exact hrun
  refine le_trans ?_ hfin
  rw [← qZ]
  apply qR.2
  have hlogn : 0 ≤ zB n:=vC hn1
  have b1 : zB Mr ≤ 2 * zB n:=by
    have : zB Mr ≤ zB ((n : ℝ)^2):=by
      apply vA hM0
      rw [hM]; have : 0 < (n : ℝ)^2:=by positivity
      linarith
    rw [wE] at this
    exact_mod_cast this
  have b2 : (Mr - m) * zB n ≤ (P * Mr + 1) * zB n:=by gcongr; linarith
  have b3 : P * zB n ≤ κ:=by
    calc P * zB n ≤ P * (κ * (n : ℝ)^α):=by gcongr
      _ = κ * (P * (n : ℝ)^α):=by ring
      _ = κ:=by rw [i9,mul_one]
  have b4 : Mr * (P * zB n) ≤ Mr * κ:=by gcongr
  have b5 : (m : ℝ) * κ ≤ Mr * κ:=by gcongr; linarith
  rw [wP,one_mul] at v10
  rw [div_le_iff₀ hκ] at v11
  have b6 : 8 * (n : ℝ) ≤ κ * (n : ℝ)^2:=by nlinarith
  have b7 : Mr * κ = κ * (n : ℝ)^2 / 6:=by rw [hM]; ring
  rw [← hM]
  linarith
lemma regular_match {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (E : α → β → Prop) [∀ a,DecidablePred (E a)] [∀ b,DecidablePred (fun a => E a b)] (q : ℕ)
    (hq : 0 < q)
    (h1 : ∀ a,(zA.filter (fun b => E a b)).card = q)
    (h2 : ∀ b,(zA.filter (fun a => E a b)).card = q) :
    ∃ f : α ≃ β,∀ a,E a (f a):=by
  classical
  have hcard : zH α = zH β:=by
    have h:=jO (s:=(zA : Finset α))
      (t:=(zA : Finset β)) E
    have e1 : ∀ a ∈ (zA : Finset α),
        (jP E (zA : Finset β) a).card = q:=by
      intro a _; rw [← h1 a]; rfl
    have e2 : ∀ b ∈ (zA : Finset β),
        (jQ E (zA : Finset α) b).card = q:=by
      intro b _; rw [← h2 b]; rfl
    rw [zJ rfl e1,zJ rfl e2] at h
    simp only [zN,zR,smul_eq_mul] at h
    exact Nat.eq_of_mul_eq_mul_right hq h
  have hall : ∀ S : Finset α,S.card ≤ (S.biUnion fun a => zA.filter (fun b => E a b)).card:=by
    intro S
    have h:=Finset.card_mul_le_card_mul (s:=S)
      (t:=S.biUnion fun a => zA.filter (fun b => E a b)) (m:=q) (n:=q) E ?_ ?_
    · exact jD h hq
    · intro a ha
      rw [← h1 a]
      apply zM
      intro b hb
      rw [zC] at hb
      rw [Finset.mem_bipartiteAbove]
      exact ⟨zV.2 ⟨a,ha,zC.2 hb⟩,hb.2⟩
    · intro b _
      rw [← h2 b]
      apply zM
      intro a ha
      rw [Finset.mem_bipartiteBelow] at ha
      exact zC.2 ⟨zF _,ha.2⟩
  obtain ⟨f,hf,hf2⟩:=(jR _).1 hall
  have hb : Function.Bijective f:=(Fintype.bijective_iff_injective_and_card f).2 ⟨hf,hcard⟩
  exact ⟨wH f hb,fun a => (zC.1 (hf2 a)).2⟩
lemma regular_split {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (q : ℕ) :
    ∀ E : α → β → Prop,(∀ a,zD {b // E a b} = q) → (∀ b,zD {a // E a b} = q) →
    ∃ f : Fin q → (α ≃ β),(∀ a b,E a b ↔ ∃ i,f i a = b) ∧ ∀ i j a,f i a = f j a → i = j:=by
  classical
  induction q with
  | zero =>
    intro E h1 _
    refine ⟨fun i => i.elim0,fun a b => ⟨fun h => ?_,fun ⟨i,_⟩ => i.elim0⟩,fun i => i.elim0⟩
    have:=h1 a
    rw [Nat.card_eq_zero] at this
    rcases this with h' | h'
    · exact (h'.false ⟨b,h⟩).elim
    · exact (h'.not_finite inferInstance).elim
  | succ q ih =>
    intro E h1 h2
    have g1 : ∀ a,(zA.filter (fun b => E a b)).card = q + 1:=by
      intro a; rw [← h1 a,zO,zP]
    have g2 : ∀ b,(zA.filter (fun a => E a b)).card = q + 1:=by
      intro b; rw [← h2 b,zO,zP]
    obtain ⟨g,hg⟩:=regular_match E (q + 1) (Nat.succ_pos _) g1 g2
    have p1 : ∀ a,zD {b // E a b ∧ b ≠ g a} = q:=by
      intro a
      rw [zO,zP]
      have : zA.filter (fun b => E a b ∧ b ≠ g a) =
          (zA.filter (fun b => E a b)).erase (g a):=by
        ext b; simp [and_comm]
      rw [this,qY (by simp [hg a]),g1 a]
      try omega
    have p2 : ∀ b,zD {a // E a b ∧ b ≠ g a} = q:=by
      intro b
      rw [zO,zP]
      have : zA.filter (fun a => E a b ∧ b ≠ g a) =
          (zA.filter (fun a => E a b)).erase (g.symm b):=by
        ext a
        simp only [zC,zF,true_and,qB]
        rw [and_comm,ne_eq,ne_eq,jS,eq_comm]
      rw [this,qY (by simpa using hg (g.symm b)),g2 b]
      try omega
    obtain ⟨f,hf,hf'⟩:=ih (fun a b => E a b ∧ b ≠ g a) p1 p2
    · refine ⟨Fin.cons g f,fun a b => ?_,fun i j a => ?_⟩
      · rw [Fin.exists_fin_succ]
        simp only [Fin.cons_zero,Fin.cons_succ]
        rw [← hf a b]
        constructor
        · intro h
          by_cases hb : g a = b
          · exact Or.inl hb
          · exact Or.inr ⟨h,fun h => hb h.symm⟩
        · rintro (h | h)
          · exact h ▸ hg a
          · exact h.1
      · have hne : ∀ i a,f i a ≠ g a:=fun i a => ((hf a (f i a)).2 ⟨i,rfl⟩).2
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · simp only [Fin.cons_zero,Fin.cons_succ]; intro h; exact (hne j a h.symm).elim
        · simp only [Fin.cons_zero,Fin.cons_succ]; intro h; exact (hne i a h).elim
        · simp only [Fin.cons_succ]; intro h; rw [hf' i j a h]
lemma expand {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α) (T : Finset β)
    (E : α → β → Prop) [∀ a,DecidablePred (E a)] (d l D q : ℕ) (Bad : α → α → Prop)
    (hB : ∀ a ∈ S,∀ T : Finset α,(∀ x ∈ T,Bad a x) → T.card ≤ q) (h1' : ∀ a ∈ S,(T.filter (fun b => E a b)).card ≤ D)
    (h1 : ∀ a ∈ S,d ≤ (T.filter (fun b => E a b)).card)
    (h2 : ∀ a ∈ S,∀ a' ∈ S,a ≠ a' → ¬ Bad a a' → (T.filter (fun b => E a b ∧ E a' b)).card ≤ l) :
    (S.card * d)^2 ≤ T.card * (∑ a ∈ S,(T.filter (fun b => E a b)).card + (S.card * (q * D) + S.card^2 * l)):=by
  classical
  have hx : ∑ a ∈ S,(T.filter (fun b => E a b)).card = ∑ b ∈ T,(S.filter (fun a => E a b)).card:=by
    simp only [zZ]; exact qD
  have hc:=sq_sum_le_card_mul_sum_sq (s:=T) (f:=fun b => (S.filter (fun a => E a b)).card)
  have hs : ∑ b ∈ T,((S.filter (fun a => E a b)).card)^2 =
      ∑ a ∈ S,∑ a' ∈ S,(T.filter (fun b => E a b ∧ E a' b)).card:=by
    have : ∀ b ∈ T,((S.filter (fun a => E a b)).card)^2 =
        ∑ a ∈ S,∑ a' ∈ S,if E a b ∧ E a' b then 1 else 0:=by
      intro b _
      rw [sq,zZ,jT]
      refine zJ rfl fun a _ => zJ rfl fun a' _ => ?_
      by_cases h : E a b <;> by_cases h' : E a' b <;> simp [h,h']
    rw [zJ rfl this,qD]
    refine zJ rfl fun a _ => ?_
    rw [qD]
    refine zJ rfl fun a' _ => ?_
    rw [zZ]
  have hs2 : ∑ a ∈ S,∑ a' ∈ S,(T.filter (fun b => E a b ∧ E a' b)).card ≤
      ∑ a ∈ S,(T.filter (fun b => E a b)).card + (S.card * (q * D) + S.card^2 * l):=by
    have : S.card * (q * D) + S.card^2 * l = ∑ a ∈ S,(q * D + S.card * l):=by simp; ring
    rw [this,← zW]
    refine zG fun a ha => ?_
    rw [← Finset.add_sum_erase _ _ ha]
    have e : (T.filter (fun b => E a b ∧ E a b)) = T.filter (fun b => E a b):=by
      congr 1; ext b; simp
    rw [e]
    apply vB
    calc _ ≤ ∑ a' ∈ S.erase a,((if Bad a a' then D else 0) + l):=zG fun a' ha' => by
            by_cases hb : Bad a a'
            · rw [if_pos hb]
              refine le_trans (zM ?_) ((h1' a ha).trans (Nat.le_add_right _ _))
              intro b hb; simp only [zC] at hb ⊢; exact ⟨hb.1,hb.2.1⟩
            · rw [if_neg hb,zero_add]
              exact h2 a ha a' (vF ha') (Finset.ne_of_mem_erase ha').symm hb
      _ ≤ q * D + S.card * l:=by
            rw [zW,zN,smul_eq_mul,← qO,zN,smul_eq_mul]
            exact wQ (zT _ (hB a ha _ (fun x hx => (zC.1 hx).2)))
              (zT _ (zM (kZ _ _)))
  have h3 : S.card * d ≤ ∑ a ∈ S,(T.filter (fun b => E a b)).card:=by
    rw [← smul_eq_mul,← zN]; exact zG h1
  calc (S.card * d)^2 ≤ (∑ b ∈ T,(S.filter (fun a => E a b)).card)^2:=by
        rw [← hx]; exact Nat.pow_le_pow_left h3 2
    _ ≤ T.card * ∑ b ∈ T,((S.filter (fun a => E a b)).card)^2:=by simpa using hc
    _ ≤ _:=by rw [hs]; exact wD _ hs2
lemma hall_small {Y : Type*} [DecidableEq Y] (U V : Finset Y) (E : Y → Y → Prop)
    [∀ a,DecidablePred (E a)] (z : ℕ) (Bad : Y → Y → Prop) (hB : ∀ a,∀ T : Finset Y,(∀ x ∈ T,Bad a x) → T.card ≤ z) (d D l k : ℕ) (hd : 0 < d)
    (h1 : ∀ a ∈ U,d ≤ (V.filter (fun b => E a b)).card)
    (h1' : ∀ a ∈ U,(V.filter (fun b => E a b)).card ≤ D)
    (h2 : ∀ a ∈ U,∀ a' ∈ U,a ≠ a' → ¬ Bad a a' → (V.filter (fun b => E a b ∧ E a' b)).card ≤ l)
    (hk : D + z * D + k * l ≤ d^2) (S : Finset Y) (hS : S ⊆ U) (hSk : S.card ≤ k) :
    S.card ≤ (V.filter (fun b => ∃ a ∈ S,E a b)).card:=by
  classical
  obtain ⟨W,hW⟩ : ∃ W,W = V.filter (fun b => ∃ a ∈ S,E a b):=⟨_,rfl⟩
  rw [← hW]
  have e1 : ∀ a ∈ S,W.filter (fun b => E a b) = V.filter (fun b => E a b):=by
    intro a ha; ext b; rw [hW]; simp only [zC]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,a,ha,h.2⟩,h.2⟩⟩
  have hx:=expand S W E d l D z Bad (fun a _ => hB a) (fun a ha => by rw [e1 a ha]; exact h1' a (hS ha)) (fun a ha => by rw [e1 a ha]; exact h1 a (hS ha))
    (fun a ha a' ha' hne hbd => (zM (by
      rw [hW]; intro b hb; simp only [zC] at hb ⊢; exact ⟨hb.1.1,hb.2⟩)).trans
      (h2 a (hS ha) a' (hS ha') hne hbd))
  have h3 : ∑ a ∈ S,(W.filter (fun b => E a b)).card ≤ S.card * D:=by
    rw [← smul_eq_mul,← zN]
    exact zG fun a ha => by rw [e1 a ha]; exact h1' a (hS ha)
  by_contra hc
  push Not at hc
  have hS0 : 0 < S.card:=by omega
  have h4 : S.card * D + (S.card * (z * D) + S.card^2 * l) ≤ S.card * d^2:=by
    calc S.card * D + (S.card * (z * D) + S.card^2 * l) = S.card * (D + z * D + S.card * l):=by ring
      _ ≤ S.card * (D + z * D + k * l):=by gcongr
      _ ≤ _:=by gcongr
  have h5 : (S.card * d)^2 ≤ W.card * (S.card * d^2) :=
    hx.trans (wD _ ((jU h3 _).trans h4))
  have h6 : W.card * (S.card * d^2) < S.card * (S.card * d^2) :=
    Nat.mul_lt_mul_of_pos_right hc (by positivity)
  have h7 : (S.card * d)^2 = S.card * (S.card * d^2):=by ring
  omega
lemma hall_match {Y : Type*} [Fintype Y] [DecidableEq Y] (U V : Finset Y) (hUV : Disjoint U V)
    (hc : U.card = V.card) (E : Y → Y → Prop) [∀ a,DecidablePred (E a)]
    (hE : ∀ a b,E a b → E b a) (z : ℕ) (Bad : Y → Y → Prop) (hB : ∀ a,∀ T : Finset Y,(∀ x ∈ T,Bad a x) → T.card ≤ z) (d D l k : ℕ) (hd : 0 < d)
    (h1 : ∀ a ∈ U,d ≤ (V.filter (fun b => E a b)).card)
    (h1' : ∀ a ∈ U,(V.filter (fun b => E a b)).card ≤ D)
    (h2 : ∀ a ∈ U,∀ a' ∈ U,a ≠ a' → ¬ Bad a a' → (V.filter (fun b => E a b ∧ E a' b)).card ≤ l)
    (g1 : ∀ a ∈ V,d ≤ (U.filter (fun b => E a b)).card)
    (g1' : ∀ a ∈ V,(U.filter (fun b => E a b)).card ≤ D)
    (g2 : ∀ a ∈ V,∀ a' ∈ V,a ≠ a' → ¬ Bad a a' → (U.filter (fun b => E a b ∧ E a' b)).card ≤ l)
    (hk : D + z * D + k * l ≤ d^2) (hk2 : U.card + 1 ≤ 2 * k) :
    ∃ g : Y → Y,(∀ y,g (g y) = y) ∧ (∀ y,y ∈ U ∨ y ∈ V → E y (g y)) ∧
      (∀ y,y ∉ U → y ∉ V → g y = y):=by
  classical
  have hall : ∀ S : Finset U,S.card ≤ (S.biUnion fun a => V.filter (fun b => E a b)).card:=by
    intro S
    obtain ⟨S',hS'⟩ : ∃ S',S' = S.map (Function.Embedding.subtype _):=⟨_,rfl⟩
    have hSU : S' ⊆ U:=by
      intro a ha; rw [hS',qI] at ha; obtain ⟨b,_,rfl⟩:=ha; exact b.2
    have hcS : S'.card = S.card:=by rw [hS',qM]
    have hN : (S.biUnion fun a => V.filter (fun b => E a b)) = V.filter (fun b => ∃ a ∈ S',E a b):=by
      ext b
      simp only [hS',zV,zC,qI,
        Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨a,ha,hb,h⟩; exact ⟨hb,a,⟨a,ha,rfl⟩,h⟩
      · rintro ⟨hb,_,⟨a,ha,rfl⟩,h⟩; exact ⟨a,ha,hb,h⟩
    rw [hN,← hcS]
    by_cases hs : S'.card ≤ k
    · exact hall_small U V E z Bad hB d D l k hd h1 h1' h2 hk S' hSU hs
    · by_contra hcon
      push Not at hs hcon
      obtain ⟨W,hW⟩ : ∃ W,W = V.filter (fun b => ∃ a ∈ S',E a b):=⟨_,rfl⟩
      rw [← hW] at hcon
      have hWV : W ⊆ V:=by rw [hW]; exact vI _ _
      have c1:=vG hWV
      have c2:=vG hSU
      obtain ⟨Q,hQ,hQc⟩:=jV (s:=V \ W) (n:=(U \ S').card + 1) (by omega)
      have:=hall_small V U E z Bad hB d D l k hd g1 g1' g2 hk Q (hQ.trans Finset.sdiff_subset) (by omega)
      have hsub : U.filter (fun b => ∃ a ∈ Q,E a b) ⊆ U \ S':=by
        intro b hb
        obtain ⟨hb1,a,ha,hab⟩:=zC.1 hb
        have ha':=qE.1 (hQ ha)
        exact qE.2 ⟨hb1,fun hbS => ha'.2 (by
          rw [hW]; exact zC.2 ⟨ha'.1,b,hbS,hE _ _ hab⟩)⟩
      have:=zM hsub
      omega
  obtain ⟨f,hf,hf2⟩:=(jR _).1 hall
  have hfV : ∀ a,f a ∈ V:=fun a => (zC.1 (hf2 a)).1
  have hfE : ∀ a : U,E a (f a):=fun a => (zC.1 (hf2 a)).2
  have hsurj : ∀ b ∈ V,∃ a : U,f a = b:=by
    have : zA.image f = V:=by
      apply vM
      · intro b hb; obtain ⟨a,_,rfl⟩:=qG.1 hb; exact hfV a
      · rw [vS _ hf,zR,jW,hc]
    intro b hb; rw [← this] at hb; obtain ⟨a,_,h⟩:=qG.1 hb; exact ⟨a,h⟩
  have hsurj2 : ∀ b,∃ a : Y,b ∈ V → ∃ h : a ∈ U,f ⟨a,h⟩ = b:=by
    intro b
    by_cases hb : b ∈ V
    · obtain ⟨a,ha⟩:=hsurj b hb; exact ⟨a,fun _ => ⟨a.2,ha⟩⟩
    · exact ⟨b,fun h => absurd h hb⟩
  choose f' hf' using hsurj2
  have hnot : ∀ y,y ∈ U → y ∉ V:=fun y h => qH.1 hUV h
  obtain ⟨g,hg⟩ : ∃ g : Y → Y,g = fun y => if h : y ∈ U then f ⟨y,h⟩ else if y ∈ V then f' y else y :=
    ⟨_,rfl⟩
  have gU : ∀ y (h : y ∈ U),g y = f ⟨y,h⟩:=fun y h => by rw [hg]; simp [h]
  have gV : ∀ y,y ∈ V → g y = f' y:=fun y h => by
    have h' : y ∉ U:=fun h' => hnot y h' h
    rw [hg]; simp [h,h']
  have gN : ∀ y,y ∉ U → y ∉ V → g y = y:=fun y h h' => by rw [hg]; simp [h,h']
  refine ⟨g,fun y => ?_,fun y hy => ?_,gN⟩
  · by_cases h : y ∈ U
    · rw [gU y h,gV _ (hfV _)]
      obtain ⟨h1,h2⟩:=hf' _ (hfV ⟨y,h⟩)
      exact congrArg Subtype.val (hf h2)
    · by_cases h' : y ∈ V
      · obtain ⟨h1,h2⟩:=hf' y h'
        rw [gV y h',gU _ h1]; exact h2
      · rw [gN y h h',gN y h h']
  · by_cases h : y ∈ U
    · rw [gU y h]; exact hfE ⟨y,h⟩
    · have h':=hy.resolve_left h
      obtain ⟨h1,h2⟩:=hf' y h'
      rw [gV y h']; have:=hfE ⟨f' y,h1⟩; rw [h2] at this; exact hE _ _ this
lemma seq_complete {Y : Type*} [Fintype Y] [DecidableEq Y] (V1 V2 : Finset Y) (hV : Disjoint V1 V2)
    (H : Y → Y → Prop) (hH : ∀ a b,H a b → H b a) (z : ℕ) (Bad : Y → Y → Prop) (hB : ∀ a,∀ T : Finset Y,(∀ x ∈ T,Bad a x) → T.card ≤ z) (s D l d c k N : ℕ) (hd : 0 < d)
    (hs1 : ∀ a ∈ V1,s ≤ zD {b // b ∈ V2 ∧ H a b}) (hs2 : ∀ a ∈ V2,s ≤ zD {b // b ∈ V1 ∧ H a b})
    (hD1 : ∀ a ∈ V1,zD {b // b ∈ V2 ∧ H a b} ≤ D) (hD2 : ∀ a ∈ V2,zD {b // b ∈ V1 ∧ H a b} ≤ D)
    (hl1 : ∀ a ∈ V1,∀ a' ∈ V1,a ≠ a' → ¬ Bad a a' → zD {b // b ∈ V2 ∧ H a b ∧ H a' b} ≤ l)
    (hl2 : ∀ a ∈ V2,∀ a' ∈ V2,a ≠ a' → ¬ Bad a a' → zD {b // b ∈ V1 ∧ H a b ∧ H a' b} ≤ l)
    (hk : D + z * D + k * l ≤ d^2) (hk1 : V1.card + 1 ≤ 2 * k) (hds : d + c + N ≤ s) :
    ∀ m ≤ N,∀ U1 U2 : Fin m → Finset Y,(∀ x,U1 x ⊆ V1) → (∀ x,U2 x ⊆ V2) →
      (∀ x,(U1 x).card = (U2 x).card) → (∀ x,(V1 \ U1 x).card ≤ c) → (∀ x,(V2 \ U2 x).card ≤ c) →
    ∃ g : Fin m → Y → Y,(∀ x y,g x (g x y) = y) ∧ (∀ x y,y ∈ U1 x ∨ y ∈ U2 x → H y (g x y)) ∧
      (∀ x y,y ∉ U1 x → y ∉ U2 x → g x y = y) ∧
      (∀ x x' y,g x y = g x' y → g x y ≠ y → x = x'):=by
  classical
  intro m
  induction m with
  | zero => intro _ U1 U2 _ _ _ _ _; exact ⟨fun x => x.elim0,fun x => x.elim0,fun x => x.elim0,fun x => x.elim0,fun x => x.elim0⟩
  | succ m ih =>
    intro hm U1 U2 a1 a2 a3 a4 a5
    obtain ⟨g,b1,b2,b3,b4⟩:=ih (by omega) (fun x => U1 x.succ) (fun x => U2 x.succ)
      (fun x => a1 _) (fun x => a2 _) (fun x => a3 _) (fun x => a4 _) (fun x => a5 _)
    obtain ⟨E,hE⟩ : ∃ E : Y → Y → Prop,E = fun a b => H a b ∧ ∀ x,g x a ≠ b:=⟨_,rfl⟩
    have low : ∀ (V U : Finset Y),U ⊆ V → (V \ U).card ≤ c → ∀ a,s ≤ zD {b // b ∈ V ∧ H a b} →
        d ≤ (U.filter (fun b => E a b)).card:=by
      intro V U hUV hcU a ha
      rw [zO,zP] at ha
      have hsub : zA.filter (fun b => b ∈ V ∧ H a b) ⊆
          U.filter (fun b => E a b) ∪ ((V \ U) ∪ zA.image (fun x : Fin m => g x a)):=by
        intro b hb
        obtain ⟨_,hb1,hb2⟩:=zC.1 hb
        by_cases h1 : b ∈ U
        · by_cases h2 : ∃ x,g x a = b
          · obtain ⟨x,hx⟩:=h2
            exact qF _ (qF _ (qG.2 ⟨x,zF _,hx⟩))
          · push Not at h2
            exact zU _ (zC.2 ⟨h1,by rw [hE]; exact ⟨hb2,h2⟩⟩)
        · exact qF _ (zU _ (qE.2 ⟨hb1,h1⟩))
      have c1:=zM hsub
      have c2:=zS (U.filter (fun b => E a b)) ((V \ U) ∪ zA.image (fun x : Fin m => g x a))
      have c3:=zS (V \ U) (zA.image (fun x : Fin m => g x a))
      have c4 : (zA.image (fun x : Fin m => g x a)).card ≤ m:=by
        simpa using wR (s:=(zA : Finset (Fin m))) (f:=fun x => g x a)
      omega
    have up : ∀ (V U : Finset Y),U ⊆ V → ∀ a,zD {b // b ∈ V ∧ H a b} ≤ D →
        (U.filter (fun b => E a b)).card ≤ D:=by
      intro V U hUV a ha
      rw [zO,zP] at ha
      refine (zM ?_).trans ha
      intro b hb; rw [hE] at hb; simp only [zC,zF,true_and] at hb ⊢
      exact ⟨hUV hb.1,hb.2.1⟩
    have co : ∀ (V U : Finset Y),U ⊆ V → ∀ a a',zD {b // b ∈ V ∧ H a b ∧ H a' b} ≤ l →
        (U.filter (fun b => E a b ∧ E a' b)).card ≤ l:=by
      intro V U hUV a a' ha
      rw [zO,zP] at ha
      refine (zM ?_).trans ha
      intro b hb; rw [hE] at hb; simp only [zC,zF,true_and] at hb ⊢
      exact ⟨hUV hb.1,hb.2.1.1,hb.2.2.1⟩
    have hEs : ∀ a b,E a b → E b a:=by
      intro a b h; rw [hE] at h ⊢
      exact ⟨hH _ _ h.1,fun x hx => h.2 x (by rw [← hx,b1])⟩
    obtain ⟨f,f1,f2,f3⟩:=hall_match (U1 0) (U2 0) (Finset.disjoint_of_subset_left (a1 0)
      (Finset.disjoint_of_subset_right (a2 0) hV)) (a3 0) E hEs z Bad hB d D l k hd
      (fun a ha => low V2 _ (a2 0) (a5 0) a (hs1 a (a1 0 ha))) (fun a ha => up V2 _ (a2 0) a (hD1 a (a1 0 ha)))
      (fun a ha a' ha' h h' => co V2 _ (a2 0) a a' (hl1 a (a1 0 ha) a' (a1 0 ha') h h'))
      (fun a ha => low V1 _ (a1 0) (a4 0) a (hs2 a (a2 0 ha))) (fun a ha => up V1 _ (a1 0) a (hD2 a (a2 0 ha)))
      (fun a ha a' ha' h h' => co V1 _ (a1 0) a a' (hl2 a (a2 0 ha) a' (a2 0 ha') h h')) hk
      (by have:=zM (a1 0); omega)
    have hne : ∀ x y,f y ≠ y → g x y ≠ f y:=by
      intro x y hy
      have : y ∈ U1 0 ∨ y ∈ U2 0:=by
        by_contra hcon; push Not at hcon; exact hy (f3 y hcon.1 hcon.2)
      have:=f2 y this
      rw [hE] at this; exact this.2 x
    refine ⟨Fin.cons f g,fun x => ?_,fun x => ?_,fun x => ?_,fun x x' y => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) x
      · simpa using f1
      · simpa using b1 i
    · refine Fin.cases ?_ (fun i => ?_) x
      · intro y hy; have:=f2 y hy; rw [hE] at this; simpa using this.1
      · simpa using b2 i
    · refine Fin.cases ?_ (fun i => ?_) x
      · simpa using f3
      · simpa using b3 i
    · refine Fin.cases ?_ (fun i => ?_) x <;> refine Fin.cases ?_ (fun j => ?_) x'
      · simp
      · simp only [Fin.cons_zero,Fin.cons_succ]; intro h h'; exact absurd h.symm (hne j y h')
      · simp only [Fin.cons_zero,Fin.cons_succ]; intro h h'; exact absurd h (hne i y (h ▸ h'))
      · simp only [Fin.cons_succ]; intro h h'; rw [b4 i j y h h']
lemma cross_complete {Y : Type*} [Fintype Y] [DecidableEq Y] (V1 V2 : Finset Y) (hV : Disjoint V1 V2)
    (hcov : ∀ y,y ∈ V1 ∨ y ∈ V2)
    (H : Y → Y → Prop) (hH : ∀ a b,H a b → H b a)
    (hHV : ∀ a b,H a b → (a ∈ V1 ∧ b ∈ V2) ∨ (a ∈ V2 ∧ b ∈ V1)) (z : ℕ) (Bad : Y → Y → Prop) (hB : ∀ a,∀ T : Finset Y,(∀ x ∈ T,Bad a x) → T.card ≤ z) (s D l d c k N q : ℕ) (hd : 0 < d)
    (hs : ∀ a,s ≤ zD {b // H a b}) (hD : ∀ a,zD {b // H a b} ≤ D)
    (hl1 : ∀ a ∈ V1,∀ a' ∈ V1,a ≠ a' → ¬ Bad a a' → zD {b // H a b ∧ H a' b} ≤ l)
    (hl2 : ∀ a ∈ V2,∀ a' ∈ V2,a ≠ a' → ¬ Bad a a' → zD {b // H a b ∧ H a' b} ≤ l)
    (hk : D + z * D + k * l ≤ d^2) (hk1 : V1.card + 1 ≤ 2 * k) (hds : d + c + N ≤ s)
    (U1 U2 : Fin N → Finset Y) (a1 : ∀ x,U1 x ⊆ V1) (a2 : ∀ x,U2 x ⊆ V2)
    (a3 : ∀ x,(U1 x).card = (U2 x).card) (a4 : ∀ x,(V1 \ U1 x).card ≤ c) (a5 : ∀ x,(V2 \ U2 x).card ≤ c)
    (hq : ∀ y,zD {b // H y b} = zD {x // y ∈ U1 x ∨ y ∈ U2 x} + q) :
    ∃ M : Fin N ⊕ Fin q → Y → Y,(∀ x y,M x (M x y) = y) ∧
      (∀ x y,y ∈ U1 x ∨ y ∈ U2 x → H y (M (Sum.inl x) y)) ∧
      (∀ x y,y ∉ U1 x → y ∉ U2 x → M (Sum.inl x) y = y) ∧
      (∀ x y,H y (M (Sum.inr x) y)) ∧ (∀ a b,H a b → ∃ x,M x a = b) ∧
      (∀ x x' y,M x y = M x' y → M x y ≠ y → x = x'):=by
  classical
  have irr : ∀ y,¬ H y y:=by
    intro y h
    rcases hHV y y h with h | h
    · exact qH.1 hV h.1 h.2
    · exact qH.1 hV h.2 h.1
  have r1 : ∀ a ∈ V1,∀ b,(b ∈ V2 ∧ H a b) ↔ H a b:=by
    intro a ha b
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    rcases hHV a b h with h' | h'
    · exact h'.2
    · exact absurd h'.1 (qH.1 hV ha)
  have r2 : ∀ a ∈ V2,∀ b,(b ∈ V1 ∧ H a b) ↔ H a b:=by
    intro a ha b
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    rcases hHV a b h with h' | h'
    · exact absurd ha (qH.1 hV h'.1)
    · exact h'.2
  have w1 : ∀ a ∈ V1,zD {b // b ∈ V2 ∧ H a b} = zD {b // H a b}:=fun a ha =>
    zY (vT (r1 a ha))
  have w2 : ∀ a ∈ V2,zD {b // b ∈ V1 ∧ H a b} = zD {b // H a b}:=fun a ha =>
    zY (vT (r2 a ha))
  obtain ⟨g,b1,b2,b3,b4⟩:=seq_complete V1 V2 hV H hH z Bad hB s D l d c k N hd
    (fun a ha => by rw [w1 a ha]; exact hs a) (fun a ha => by rw [w2 a ha]; exact hs a)
    (fun a ha => by rw [w1 a ha]; exact hD a) (fun a ha => by rw [w2 a ha]; exact hD a)
    (fun a ha a' ha' h h' => by
      rw [zY (vT (q:=fun b => H a b ∧ H a' b) (fun b => by
        rw [← and_assoc,r1 a ha b]))]
      exact hl1 a ha a' ha' h h')
    (fun a ha a' ha' h h' => by
      rw [zY (vT (q:=fun b => H a b ∧ H a' b) (fun b => by
        rw [← and_assoc,r2 a ha b]))]
      exact hl2 a ha a' ha' h h') hk hk1 hds N le_rfl U1 U2 a1 a2 a3 a4 a5
  have deg : ∀ y,(zA.filter (fun b => H y b ∧ ∀ x,g x y ≠ b)).card = q:=by
    intro y
    have h:=hq y
    rw [zO,zO,zP,zP] at h
    have e : zA.filter (fun b => H y b) = zA.filter (fun b => H y b ∧ ∀ x,g x y ≠ b) ∪
        (zA.filter (fun x => y ∈ U1 x ∨ y ∈ U2 x)).image (fun x => g x y):=by
      ext b
      simp only [zC,zF,true_and,qJ,qG]
      constructor
      · intro hb
        by_cases h1 : ∃ x,g x y = b
        · obtain ⟨x,hx⟩:=h1
          refine Or.inr ⟨x,?_,hx⟩
          by_contra hcon; push Not at hcon
          rw [b3 x y hcon.1 hcon.2] at hx
          exact irr y (by rw [← hx] at hb; exact hb)
        · push Not at h1; exact Or.inl ⟨hb,h1⟩
      · rintro (hb | ⟨x,hx,rfl⟩)
        · exact hb.1
        · exact b2 x y hx
    rw [e,jX,kJ] at h
    · omega
    · intro x hx x' _ hxx
      simp only [qC,zF,true_and,Set.mem_setOf_eq] at hx
      exact b4 x x' y hxx (fun h' => irr y (by have:=b2 x y hx; rwa [h'] at this))
    · rw [qH]
      intro b hb hb'
      obtain ⟨x,_,hx⟩:=qG.1 hb'
      exact (zC.1 hb).2.2 x hx
  obtain ⟨f,f1,f2⟩:=regular_split (α:=V1) (β:=V2) q (fun a b => H a b ∧ ∀ x,g x a ≠ b)
    (by
      intro a
      rw [← deg a,zO,zP,
        ← qM (Function.Embedding.subtype _)]
      congr 1; ext b
      simp only [qI,zC,zF,true_and,Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨b,h,rfl⟩; exact h
      · intro h; exact ⟨⟨b,((r1 a a.2 b).2 h.1).1⟩,h,rfl⟩)
    (by
      intro a
      rw [← deg a,zO,zP,
        ← qM (Function.Embedding.subtype _)]
      congr 1; ext b
      simp only [qI,zC,zF,true_and,Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨b,h,rfl⟩; exact ⟨hH _ _ h.1,fun x hx => h.2 x (by rw [← hx,b1])⟩
      · intro h; exact ⟨⟨b,((r2 a a.2 b).2 h.1).1⟩,⟨hH _ _ h.1,fun x hx => h.2 x (by
          have:=b1 x b; rw [hx] at this; exact this)⟩,rfl⟩)
  have nV : ∀ y,y ∉ V1 → y ∈ V2:=fun y h => (hcov y).resolve_left h
  obtain ⟨F,hF⟩ : ∃ F : Fin q → Y → Y,F = fun i y => if h : y ∈ V1 then ((f i ⟨y,h⟩ : V2) : Y) else
      (((f i).symm ⟨y,nV y h⟩ : V1) : Y):=⟨_,rfl⟩
  have F1 : ∀ i y (h : y ∈ V1),F i y = f i ⟨y,h⟩:=fun i y h => by rw [hF]; simp [h]
  have F2 : ∀ i y (h : y ∈ V2),F i y = (f i).symm ⟨y,h⟩:=fun i y h => by
    rw [hF]; simp [jC.1 hV h]
  have FF : ∀ i y,F i (F i y) = y:=by
    intro i y
    by_cases h : y ∈ V1
    · rw [F1 i y h,F2 i _ (f i ⟨y,h⟩).2]; simp
    · rw [F2 i y (nV y h),F1 i _ ((f i).symm ⟨y,nV y h⟩).2]; simp
  have FE1 : ∀ i y,y ∈ V1 → H y (F i y) ∧ ∀ x,g x y ≠ F i y:=by
    intro i y h; rw [F1 i y h]; exact (f1 ⟨y,h⟩ (f i ⟨y,h⟩)).2 ⟨i,rfl⟩
  have FE : ∀ i y,H y (F i y) ∧ ∀ x,g x y ≠ F i y:=by
    intro i y
    by_cases h : y ∈ V1
    · exact FE1 i y h
    · have h1 : F i y ∈ V1:=by rw [F2 i y (nV y h)]; exact ((f i).symm _).2
      have h2:=FE1 i _ h1
      rw [FF] at h2
      exact ⟨hH _ _ h2.1,fun x hx => h2.2 x (by rw [← hx,b1])⟩
  have Finj : ∀ i j y,F i y = F j y → i = j:=by
    have : ∀ i j y,y ∈ V1 → F i y = F j y → i = j:=by
      intro i j y h hh
      rw [F1 i y h,F1 j y h] at hh
      exact f2 i j ⟨y,h⟩ (Subtype.ext hh)
    intro i j y hh
    by_cases h : y ∈ V1
    · exact this i j y h hh
    · have h1 : F i y ∈ V1:=by rw [F2 i y (nV y h)]; exact ((f i).symm _).2
      refine this i j _ h1 ?_
      rw [FF,hh,FF]
  refine ⟨Sum.elim g F,?_,b2,b3,fun x y => (FE x y).1,?_,?_⟩
  · rintro (x | x) y
    · exact b1 x y
    · exact FF x y
  · intro a b hab
    by_cases h1 : ∃ x,g x a = b
    · obtain ⟨x,hx⟩:=h1; exact ⟨Sum.inl x,hx⟩
    · push Not at h1
      by_cases h : a ∈ V1
      · obtain ⟨i,hi⟩:=(f1 ⟨a,h⟩ ⟨b,((r1 a h b).2 hab).1⟩).1 ⟨hab,h1⟩
        exact ⟨Sum.inr i,by simp only [Sum.elim_inr]; rw [F1 i a h,hi]⟩
      · have hb:=((r2 a (nV a h) b).2 hab).1
        obtain ⟨i,hi⟩:=(f1 ⟨b,hb⟩ ⟨a,nV a h⟩).1 ⟨hH _ _ hab,fun x hx => h1 x (by
          have:=b1 x b; rw [hx] at this; exact this)⟩
        refine ⟨Sum.inr i,?_⟩
        simp only [Sum.elim_inr]
        have:=FF i b
        rwa [F1 i b hb,hi] at this
  · rintro (x | x) (x' | x') y h h'
    · rw [b4 x x' y h h']
    · exact absurd h ((FE x' y).2 x)
    · exact absurd h.symm ((FE x y).2 x')
    · rw [Finj x x' y h]
lemma greedy_pair {α : Type*} [Fintype α] [DecidableEq α] : ∀ (Q : ℕ) (cand : Fin Q → Finset α)
    (conf : Fin Q → Fin Q → α → α → Prop),
    (∀ j,∀ g : Fin Q → α,(∀ i,g i ∈ cand i) → ∃ a ∈ cand j,∀ i,i ≠ j → ¬ conf j i a (g i)) →
    (∀ j i a b,conf j i a b → conf i j b a) → (∀ j,(cand j).Nonempty) →
    ∃ f : Fin Q → α,(∀ j,f j ∈ cand j) ∧ ∀ j i,i ≠ j → ¬ conf j i (f j) (f i):=by
  intro Q
  induction Q with
  | zero => intro _ _ _ _ _; exact ⟨fun j => j.elim0,fun j => j.elim0,fun j => j.elim0⟩
  | succ Q ih =>
    intro cand conf h hs hne
    choose dflt hd using hne
    obtain ⟨f,f1,f2⟩:=ih (fun j => cand j.succ) (fun j i => conf j.succ i.succ)
      (fun j g hg => by
        obtain ⟨a,ha,ha'⟩:=h j.succ (Fin.cons (dflt 0) g) (fun i => by
          refine Fin.cases ?_ (fun i => ?_) i
          · simpa using hd 0
          · simpa using hg i)
        exact ⟨a,ha,fun i hi => by have:=ha' i.succ (fun h => hi (Fin.succ_injective _ h)); simpa using this⟩)
      (fun j i a b => hs _ _ _ _) (fun j => ⟨_,hd j.succ⟩)
    obtain ⟨a,ha,ha'⟩:=h 0 (Fin.cons (dflt 0) f) (fun i => by
          refine Fin.cases ?_ (fun i => ?_) i
          · simpa using hd 0
          · simpa using f1 i)
    refine ⟨Fin.cons a f,fun j => ?_,fun j i => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa using ha
      · simpa using f1 i
    · refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun i => ?_) i
      · intro h; exact absurd rfl h
      · intro hi; have:=ha' i.succ hi; simpa using this
      · intro hi hc; have:=ha' j.succ hi.symm; simp only [Fin.cons_succ,Fin.cons_zero] at hc this
        exact this (hs _ _ _ _ hc)
      · intro hi; simpa using f2 j i (fun h => hi (by rw [h]))
def P3 {G : Type*} (op : G → G → G) (p : G × G) : Fin 3 → G:=![p.1,p.2,op p.1 p.2]
lemma T_stage {G Y : Type*} [Fintype G] [DecidableEq G] [DecidableEq Y] (op : G → G → G)
    (op1 : ∀ a b,op a b = op b a) (op2 : ∀ a b,op a (op a b) = b) (Q B : ℕ) (τ : Fin Q → Fin 3 → Y)
    (hτ : ∀ y,(zA.filter (fun p : Fin Q × Fin 3 => τ p.1 p.2 = y)).card ≤ B)
    (hsize : 81 * Q + 27 * B * zH G < zH G * zH G - zH G) :
    ∃ f : Fin Q → G × G,(∀ j,(f j).1 ≠ (f j).2) ∧
      (∀ j i,i ≠ j → ∀ k k' v v',k ≠ k' → v ≠ v' → P3 op (f j) k = P3 op (f i) v → P3 op (f j) k' ≠ P3 op (f i) v') ∧
      (∀ j i,i ≠ j → ∀ u v,τ j u = τ i v → ∀ k k',P3 op (f j) k ≠ P3 op (f i) k'):=by
  classical
  obtain ⟨t,ht⟩ : ∃ t,t = zH G:=⟨_,rfl⟩
  rw [← ht] at hsize
  have cand : (zA.filter (fun p : G × G => p.1 ≠ p.2)).card = t * t - t:=by
    have:=vL (zA : Finset G)
    rw [zR,← ht] at this
    rw [← this]; congr 1; ext p; simp [wY]
  have one : ∀ (k k' : Fin 3),k ≠ k' → ∀ c d : G,
      (zA.filter (fun p : G × G => P3 op p k = c ∧ P3 op p k' = d)).card ≤ 1:=by
    intro k k' hk c d
    rw [kK]
    rintro ⟨a,b⟩ h ⟨a',b'⟩ h'
    simp only [zC,zF,true_and] at h h'
    have h1 : P3 op (a,b) k = P3 op (a',b') k:=h.1.trans h'.1.symm
    have h2 : P3 op (a,b) k' = P3 op (a',b') k':=h.2.trans h'.2.symm
    have c1 : a = a' → op a b = op a' b' → b = b':=by
      rintro rfl h; have:=congrArg (op a) h; rwa [op2,op2] at this
    have c2 : b = b' → op a b = op a' b' → a = a':=by
      rintro rfl h; rw [op1 a,op1 a'] at h; have:=congrArg (op b) h; rwa [op2,op2] at this
    fin_cases k <;> fin_cases k' <;> simp [P3] at h1 h2 hk ⊢
    · exact ⟨h1,h2⟩
    · exact ⟨h1,c1 h1 h2⟩
    · exact ⟨h2,h1⟩
    · exact ⟨c2 h1 h2,h1⟩
    · exact ⟨h2,c1 h2 h1⟩
    · exact ⟨c2 h2 h1,h2⟩
  have two : ∀ (k : Fin 3) (c : G),(zA.filter (fun p : G × G => P3 op p k = c)).card ≤ t:=by
    intro k c
    rw [ht,← zR]
    by_cases hk : k = 0
    · apply qK (fun p => p.2) (fun _ _ => by simp)
      rintro ⟨a,b⟩ h ⟨a',b'⟩ h' (hh : b = b')
      subst hk
      simp only [qC,zF,true_and,Set.mem_setOf_eq] at h h'
      have h1 : a = c:=h
      have h2 : a' = c:=h'
      rw [h1,h2,hh]
    · apply qK (fun p => p.1) (fun _ _ => by simp)
      rintro ⟨a,b⟩ h ⟨a',b'⟩ h' (hh : a = a')
      simp only [qC,zF,true_and,Set.mem_setOf_eq] at h h'
      exact kK.1 (one 0 k (Ne.symm hk) a c) (a,b)
        (zC.2 ⟨zF _,rfl,h⟩) (a',b')
        (zC.2 ⟨zF _,hh.symm,h'⟩)
  obtain ⟨f,f1,f2⟩:=greedy_pair Q (fun _ => zA.filter (fun p : G × G => p.1 ≠ p.2))
    (fun (j i : Fin Q) (p q : G × G) => (∃ k k' v v',k ≠ k' ∧ v ≠ v' ∧ P3 op p k = P3 op q v ∧ P3 op p k' = P3 op q v') ∨
      ((∃ u v,τ j u = τ i v) ∧ ∃ k k',P3 op p k = P3 op q k'))
    (by
      intro j g hg
      by_contra hcon
      push Not at hcon
      have hsub : zA.filter (fun p : G × G => p.1 ≠ p.2) ⊆
          (zA : Finset (Fin Q)).biUnion (fun i => (zA : Finset ((Fin 3 × Fin 3) × (Fin 3 × Fin 3))).biUnion
            (fun z => if z.1.1 ≠ z.1.2 then zA.filter (fun p : G × G => P3 op p z.1.1 = P3 op (g i) z.2.1 ∧ P3 op p z.1.2 = P3 op (g i) z.2.2) else ∅)) ∪
          ((zA : Finset (Fin 3)).biUnion fun u => zA.filter (fun p : Fin Q × Fin 3 => τ p.1 p.2 = τ j u)).biUnion
            (fun i => (zA : Finset (Fin 3 × Fin 3)).biUnion fun z => zA.filter (fun p : G × G => P3 op p z.1 = P3 op (g i.1) z.2)):=by
        intro p hp
        obtain ⟨i,hi,h⟩:=hcon p hp
        rcases h with ⟨k,k',v,v',hk,_,h1,h2⟩ | ⟨⟨u,v,h1⟩,k,k',h2⟩
        · apply zU
          refine zV.2 ⟨i,zF _,zV.2 ⟨((k,k'),(v,v')),zF _,?_⟩⟩
          rw [if_pos hk]; simp [h1,h2]
        · apply qF
          refine zV.2 ⟨(i,v),zV.2 ⟨u,zF _,by simp [h1]⟩,
            zV.2 ⟨(k,k'),zF _,by simp [h2]⟩⟩
      have c0:=(zM hsub).trans (zS _ _)
      rw [cand] at c0
      have c1 : ((zA : Finset (Fin Q)).biUnion (fun i => (zA : Finset ((Fin 3 × Fin 3) × (Fin 3 × Fin 3))).biUnion
            (fun z => if z.1.1 ≠ z.1.2 then zA.filter (fun p : G × G => P3 op p z.1.1 = P3 op (g i) z.2.1 ∧ P3 op p z.1.2 = P3 op (g i) z.2.2) else ∅))).card ≤ Q * 81:=by
        refine (qT _ _ 81 (fun i _ => ?_)).trans (by simp)
        refine (qT _ _ 1 (fun z _ => ?_)).trans (by simp)
        split_ifs with h
        · exact one _ _ h _ _
        · simp
      have c2 : (((zA : Finset (Fin 3)).biUnion fun u => zA.filter (fun p : Fin Q × Fin 3 => τ p.1 p.2 = τ j u)).biUnion
            (fun i => (zA : Finset (Fin 3 × Fin 3)).biUnion fun z => zA.filter (fun p : G × G => P3 op p z.1 = P3 op (g i.1) z.2))).card ≤ (3 * B) * (9 * t):=by
        refine (qT _ _ (9 * t) (fun i _ => ?_)).trans (zT _ ?_)
        · refine (qT _ _ t (fun z _ => two _ _)).trans (by simp)
        · refine (qT _ _ B (fun u _ => hτ _)).trans (by simp)
      have c3 : (3 * B) * (9 * t) = 27 * B * t:=by ring
      omega)
    (by
      rintro j i p q (⟨k,k',v,v',hk,hv,h1,h2⟩ | ⟨⟨u,v,h1⟩,k,k',h2⟩)
      · exact Or.inl ⟨v,v',k,k',hv,hk,h1.symm,h2.symm⟩
      · exact Or.inr ⟨⟨v,u,h1.symm⟩,k',k,h2.symm⟩)
    (by
      intro j
      rw [← qX,cand]; omega)
  refine ⟨f,fun j => (zC.1 (f1 j)).2,fun j i hij k k' v v' hk hv h h' => ?_,fun j i hij u v h k k' h' => ?_⟩
  · exact f2 j i hij (Or.inl ⟨k,k',v,v',hk,hv,h,h'⟩)
  · exact f2 j i hij (Or.inr ⟨⟨u,v,h⟩,k,k',h'⟩)
lemma P3_inj {G : Type*} (op : G → G → G) (op1 : ∀ a b,op a b = op b a) (op3 : ∀ a b,a ≠ b → op a b ≠ a)
    (p : G × G) (hp : p.1 ≠ p.2) : ∀ k k',P3 op p k = P3 op p k' → k = k':=by
  have h1:=op3 _ _ hp
  have h2 : op p.1 p.2 ≠ p.2:=by rw [op1]; exact op3 _ _ hp.symm
  intro k k' h
  fin_cases k <;> fin_cases k' <;> simp [P3] at h ⊢
  · exact hp h
  · exact h1 h.symm
  · exact hp h.symm
  · exact h2 h.symm
  · exact h1 h
  · exact h2 h
lemma T_rel {G Y : Type*} [Nonempty Y] (op : G → G → G) (op1 : ∀ a b,op a b = op b a)
    (op2 : ∀ a b,op a (op a b) = b) (op3 : ∀ a b,a ≠ b → op a b ≠ a) (Q : ℕ) (τ : Fin Q → Fin 3 → Y)
    (hτ : ∀ j,Function.Injective (τ j)) (f : Fin Q → G × G) (f1 : ∀ j,(f j).1 ≠ (f j).2)
    (f2 : ∀ j i,i ≠ j → ∀ k k' v v',k ≠ k' → v ≠ v' → P3 op (f j) k = P3 op (f i) v → P3 op (f j) k' ≠ P3 op (f i) v')
    (f3 : ∀ j i,i ≠ j → ∀ u v,τ j u = τ i v → ∀ k k',P3 op (f j) k ≠ P3 op (f i) k') :
    ∃ (T : G → G → Prop) (tt : G → G → Y),(∀ a b,T a b → T b a) ∧ (∀ a b,T a b → T a (op a b)) ∧
      (∀ a b,T a b → a ≠ b) ∧ (∀ a b,tt a b = tt b a) ∧
      (∀ x y,(∃ x',T x x' ∧ tt x x' = y) ↔ ∃ j k k',k ≠ k' ∧ P3 op (f j) k = x ∧ τ j k' = y) ∧
      (∀ x x' x'',T x x' → T x x'' → tt x x' = tt x x'' → x' = x'') ∧
      (∀ x x',T x x' ↔ ∃ j k k',k ≠ k' ∧ P3 op (f j) k = x ∧ P3 op (f j) k' = x'):=by
  classical
  have inj:=fun j => P3_inj op op1 op3 (f j) (f1 j)
  have third : ∀ k k' : Fin 3,k ≠ k' → ∃ l,l ≠ k ∧ l ≠ k':=by decide
  have third_u : ∀ k k' l l' : Fin 3,k ≠ k' → l ≠ k → l ≠ k' → l' ≠ k → l' ≠ k' → l = l':=by decide
  have opP : ∀ j (k k' l : Fin 3),k ≠ k' → l ≠ k → l ≠ k' →
      op (P3 op (f j) k) (P3 op (f j) k') = P3 op (f j) l:=by
    intro j k k' l h1 h2 h3
    have e1 : ∀ a b,op b (op a b) = a:=fun a b => by rw [op1 a b]; exact op2 b a
    have e2 : ∀ a b,op (op a b) a = b:=fun a b => by rw [op1]; exact op2 a b
    have e3 : ∀ a b,op (op a b) b = a:=fun a b => by rw [op1 (op a b)]; exact e1 a b
    fin_cases k <;> fin_cases k' <;> fin_cases l <;> simp [P3] at h1 h2 h3 ⊢
    · exact op2 _ _
    · exact op1 _ _
    · exact e1 _ _
    · exact e2 _ _
    · exact e3 _ _
  have uniq : ∀ j i k k' v v',k ≠ k' → P3 op (f j) k = P3 op (f i) v → P3 op (f j) k' = P3 op (f i) v' →
      j = i ∧ k = v ∧ k' = v':=by
    intro j i k k' v v' hk h1 h2
    by_cases hij : i = j
    · subst hij; exact ⟨rfl,inj _ _ _ h1,inj _ _ _ h2⟩
    · have hv : v ≠ v':=by
        rintro rfl; exact hk (inj _ _ _ (h1.trans h2.symm))
      exact absurd h2 (f2 j i hij k k' v v' hk hv h1)
  obtain ⟨T,hT⟩ : ∃ T : G → G → Prop,∀ x x',T x x' ↔ ∃ j k k',k ≠ k' ∧ P3 op (f j) k = x ∧ P3 op (f j) k' = x' :=
    ⟨_,fun _ _ => Iff.rfl⟩
  have ex : ∀ x x',∃ y : Y,∀ j k k' l,k ≠ k' → l ≠ k → l ≠ k' → P3 op (f j) k = x → P3 op (f j) k' = x' → y = τ j l:=by
    intro x x'
    by_cases h : T x x'
    · obtain ⟨j,k,k',hk,h1,h2⟩:=(hT x x').1 h
      obtain ⟨l,l1,l2⟩:=third k k' hk
      refine ⟨τ j l,fun i v v' l' hv l3 l4 h3 h4 => ?_⟩
      obtain ⟨rfl,rfl,rfl⟩:=uniq j i k k' v v' hk (h1.trans h3.symm) (h2.trans h4.symm)
      rw [third_u _ _ _ _ hk l1 l2 l3 l4]
    · exact ⟨Classical.arbitrary Y,fun j k k' l hk _ _ h1 h2 => absurd ((hT x x').2 ⟨j,k,k',hk,h1,h2⟩) h⟩
  choose tt0 htt0 using ex
  obtain ⟨tt,htt⟩ : ∃ tt : G → G → Y,tt = fun x x' => if T x x' then tt0 x x' else Classical.arbitrary Y:=⟨_,rfl⟩
  have Tsymm : ∀ a b,T a b → T b a:=by
    intro a b h; obtain ⟨j,k,k',hk,h1,h2⟩:=(hT a b).1 h
    exact (hT b a).2 ⟨j,k',k,hk.symm,h2,h1⟩
  have ttv : ∀ j k k' l,k ≠ k' → l ≠ k → l ≠ k' → tt (P3 op (f j) k) (P3 op (f j) k') = τ j l:=by
    intro j k k' l hk h1 h2
    rw [htt]; simp only
    rw [if_pos ((hT _ _).2 ⟨j,k,k',hk,rfl,rfl⟩)]
    exact htt0 _ _ j k k' l hk h1 h2 rfl rfl
  refine ⟨T,tt,Tsymm,?_,?_,?_,?_,?_,hT⟩
  · intro a b h
    obtain ⟨j,k,k',hk,rfl,rfl⟩:=(hT a b).1 h
    obtain ⟨l,l1,l2⟩:=third k k' hk
    exact (hT _ _).2 ⟨j,k,l,l1.symm,rfl,(opP j k k' l hk l1 l2).symm⟩
  · intro a b h
    obtain ⟨j,k,k',hk,rfl,rfl⟩:=(hT a b).1 h
    exact fun h' => hk (inj _ _ _ h')
  · intro a b
    by_cases h : T a b
    · obtain ⟨j,k,k',hk,rfl,rfl⟩:=(hT a b).1 h
      obtain ⟨l,l1,l2⟩:=third k k' hk
      rw [ttv j k k' l hk l1 l2,ttv j k' k l hk.symm l2 l1]
    · have h' : ¬ T b a:=fun h' => h (Tsymm _ _ h')
      rw [htt]; simp [h,h']
  · intro x y
    constructor
    · rintro ⟨x',h,rfl⟩
      obtain ⟨j,k,k',hk,rfl,rfl⟩:=(hT x x').1 h
      obtain ⟨l,l1,l2⟩:=third k k' hk
      exact ⟨j,k,l,l1.symm,rfl,(ttv j k k' l hk l1 l2).symm⟩
    · rintro ⟨j,k,l,hk,rfl,rfl⟩
      obtain ⟨k',l1,l2⟩:=third k l hk
      exact ⟨_,(hT _ _).2 ⟨j,k,k',l1.symm,rfl,rfl⟩,ttv j k k' l l1.symm hk.symm l2.symm⟩
  · intro x x' x'' h h' he
    obtain ⟨j,k,k',hk,rfl,rfl⟩:=(hT _ _).1 h
    obtain ⟨i,v,v',hv,h1,rfl⟩:=(hT _ _).1 h'
    obtain ⟨l,l1,l2⟩:=third k k' hk
    obtain ⟨w,w1,w2⟩:=third v v' hv
    rw [ttv j k k' l hk l1 l2,← h1,ttv i v v' w hv w1 w2] at he
    by_cases hij : i = j
    · subst hij
      obtain rfl:=hτ i he
      obtain rfl:=inj _ _ _ h1
      rw [third_u v l k' v' w1.symm hk.symm l2.symm hv.symm w2.symm]
    · exact absurd h1.symm (f3 j i hij l w he k v)
lemma T_units {G Y : Type*} [Fintype G] [DecidableEq G] (op : G → G → G) (op1 : ∀ a b,op a b = op b a)
    (op3 : ∀ a b,a ≠ b → op a b ≠ a) (Q : ℕ) (τ : Fin Q → Fin 3 → Y) (f : Fin Q → G × G)
    (f1 : ∀ j,(f j).1 ≠ (f j).2)
    (f2 : ∀ j i,i ≠ j → ∀ k k' v v',k ≠ k' → v ≠ v' → P3 op (f j) k = P3 op (f i) v → P3 op (f j) k' ≠ P3 op (f i) v')
    (f3 : ∀ j i,i ≠ j → ∀ u v,τ j u = τ i v → ∀ k k',P3 op (f j) k ≠ P3 op (f i) k') :
    (∀ p q : Fin Q × Fin 3,p ≠ q → P3 op (f p.1) p.2 = P3 op (f q.1) q.2 → ∀ u v,τ p.1 u ≠ τ q.1 v) ∧
    (∀ x,(zA.filter (fun p : Fin Q × Fin 3 => P3 op (f p.1) p.2 = x)).card ≤ zH G):=by
  classical
  have inj:=fun j => P3_inj op op1 op3 (f j) (f1 j)
  have ne : ∀ p q : Fin Q × Fin 3,p ≠ q → P3 op (f p.1) p.2 = P3 op (f q.1) q.2 → q.1 ≠ p.1:=by
    rintro ⟨j,k⟩ ⟨i,v⟩ hpq h (hij : i = j)
    subst hij
    have h9 : k = v:=inj i k v h
    exact hpq (by rw [h9])
  refine ⟨fun p q hpq h u v huv => f3 p.1 q.1 (ne p q hpq h) u v huv _ _ h,fun x => ?_⟩
  rw [← zR]
  apply qK (fun p => P3 op (f p.1) (p.2 + 1)) (fun _ _ => by simp)
  intro p hp q hq h
  simp only [qC,zF,true_and,Set.mem_setOf_eq] at hp hq
  by_contra hpq
  have hs : ∀ k : Fin 3,k ≠ k + 1:=by decide
  exact f2 p.1 q.1 (ne p q hpq (hp.trans hq.symm)) p.2 (p.2 + 1) q.2 (q.2 + 1) (hs _) (hs _) (hp.trans hq.symm) h
lemma demands {m : ℕ} (b : Fin m → ℕ) (Q : ℕ) (hQ : ∑ y,b y = 3 * Q) (hb : ∀ y,b y ≤ Q) :
    ∃ τ : Fin Q → Fin 3 → Fin m,(∀ j,Function.Injective (τ j)) ∧
      ∀ y,(zA.filter (fun p : Fin Q × Fin 3 => τ p.1 p.2 = y)).card = b y:=by
  classical
  let e : (Σ i : Fin m,Fin (b i)) ≃ Fin (∑ i,b i):=finSigmaFinEquiv
  let c : Fin Q × Fin 3 ≃ Fin (∑ i,b i) :=
    ((kL _ _).trans finProdFinEquiv).trans (finCongr hQ.symm)
  have hc : ∀ j i,((c (j,i)) : ℕ) = j + Q * i:=by
    intro j i; simp [c,finProdFinEquiv]
  have hpos : ∀ p q : Fin (∑ i,b i),(e.symm p).1 = (e.symm q).1 → (p : ℕ) < q + Q:=by
    intro p q h
    obtain ⟨⟨y,u⟩,rfl⟩:=e.surjective p
    obtain ⟨⟨z,v⟩,rfl⟩:=e.surjective q
    simp only [wI] at h
    subst h
    have h1:=hb y
    have h2:=u.2
    simp only [e,finSigmaFinEquiv_apply]
    omega
  refine ⟨fun j i => (e.symm (c (j,i))).1,fun j i i' h => ?_,fun y => ?_⟩
  · have h1:=hpos _ _ h
    have h2:=hpos _ _ h.symm
    rw [hc,hc] at h1 h2
    have hQ0 : 0 < Q:=j.pos
    by_contra hne
    rcases lt_or_gt_of_ne (fun h' => hne (Fin.ext h') : (i : ℕ) ≠ i') with h3 | h3
    · have : Q * (i + 1) ≤ Q * i':=wD _ h3
      rw [kM] at this; omega
    · have : Q * (i' + 1) ≤ Q * i:=wD _ h3
      rw [kM] at this; omega
  · have h1 : (zA.filter (fun p : Fin Q × Fin 3 => (e.symm (c (p.1,p.2))).1 = y)).card =
        (zA.filter (fun z : (Σ i : Fin m,Fin (b i)) => z.1 = y)).card:=by
      apply vH (fun p _ => e.symm (c p))
      · intro p hp; simpa using hp
      · intro p _ q _ h; exact c.injective (e.symm.injective h)
      · intro z hz; exact ⟨c.symm (e z),by simpa using hz,by simp⟩
    rw [h1]
    have h2 : (zA.filter (fun z : (Σ i : Fin m,Fin (b i)) => z.1 = y)) =
        (zA : Finset (Fin (b y))).map ⟨fun u => ⟨y,u⟩,fun u v h => by simpa using h⟩:=by
      ext ⟨z,u⟩
      simp only [zC,zF,true_and,qI,Function.Embedding.coeFn_mk]
      constructor
      · rintro rfl; exact ⟨u,rfl⟩
      · rintro ⟨v,h⟩; exact (congrArg Sigma.fst h).symm
    rw [h2,qM,zR,zX]
lemma greedy_colour {W : Type*} [Fintype W] [DecidableEq W] (Q c : ℕ) (Cf : Fin Q → Fin Q → Prop)
    (hs : ∀ j i,Cf j i → Cf i j) (hc : ∀ j,∀ T : Finset (Fin Q),(∀ i ∈ T,Cf j i) → T.card ≤ c)
    (hW : c < zH W) : ∃ f : Fin Q → W,∀ j i,i ≠ j → Cf j i → f j ≠ f i:=by
  classical
  obtain ⟨f,_,hf⟩:=greedy_pair Q (fun _ => (zA : Finset W)) (fun j i a b => Cf j i ∧ a = b)
    (by
      intro j g _
      by_contra hcon
      push Not at hcon
      have hsub : (zA : Finset W) ⊆ (zA.filter (fun i => Cf j i)).image g:=by
        intro a ha
        obtain ⟨i,_,h1,h2⟩:=hcon a ha
        exact qG.2 ⟨i,by simp [h1],h2.symm⟩
      have h1:=(zM hsub).trans wR
      have h2:=hc j (zA.filter (fun i => Cf j i)) (fun i hi => (zC.1 hi).2)
      rw [zR] at h1; omega)
    (fun j i a b h => ⟨hs _ _ h.1,h.2.symm⟩)
    (fun j => qX.1 (by rw [zR]; omega))
  exact ⟨f,fun j i hij h h' => hf j i hij ⟨h,h'⟩⟩
lemma op3k (k : ℕ) : ∃ op : (Fin k → ZMod 3) → (Fin k → ZMod 3) → (Fin k → ZMod 3),
    (∀ a b,op a b = op b a) ∧ (∀ a b,op a (op a b) = b) ∧ (∀ a b,a ≠ b → op a b ≠ a) ∧
    (∀ (i : Fin k) a b,a i = 0 → b i = 0 → op a b i = 0):=by
  refine ⟨fun a b => -a - b,fun a b => by ring,fun a b => by ring,fun a b h h' => h ?_,fun i a b ha hb => by simp [ha,hb]⟩
  funext i
  have h1:=congrFun h' i
  simp only [Pi.sub_apply,Pi.neg_apply] at h1
  generalize a i = x at h1 ⊢
  generalize b i = y at h1 ⊢
  revert x y; decide
lemma edge_swap {Y J : Type*} [DecidableEq Y] (S : J → Prop) (e : J → Y × Y) (hne : ∀ j,S j → (e j).1 ≠ (e j).2)
    (hd : ∀ i j,S i → S j → i ≠ j → (e i).1 ≠ (e j).1 ∧ (e i).1 ≠ (e j).2 ∧ (e i).2 ≠ (e j).1 ∧ (e i).2 ≠ (e j).2) :
    ∃ g : Y → Y,(∀ y,g (g y) = y) ∧ (∀ j,S j → g (e j).1 = (e j).2 ∧ g (e j).2 = (e j).1) ∧
      ∀ y,g y ≠ y → ∃ j,S j ∧ (y = (e j).1 ∨ y = (e j).2):=by
  classical
  have key : ∀ y,∃ z,(∀ j,S j → (y = (e j).1 → z = (e j).2) ∧ (y = (e j).2 → z = (e j).1)) ∧
      ((∀ j,S j → y ≠ (e j).1 ∧ y ≠ (e j).2) → z = y):=by
    intro y
    by_cases h : ∃ j,S j ∧ (y = (e j).1 ∨ y = (e j).2)
    · obtain ⟨j,hj,h1⟩:=h
      rcases h1 with h1 | h1
      · refine ⟨(e j).2,fun i hi => ?_,fun h => absurd h1 (h j hj).1⟩
        by_cases hij : i = j
        · subst hij; exact ⟨fun _ => rfl,fun h2 => absurd (h1.symm.trans h2) (hne i hi)⟩
        · have:=hd i j hi hj hij
          exact ⟨fun h2 => absurd (h2.symm.trans h1) this.1,fun h2 => absurd (h2.symm.trans h1) this.2.2.1⟩
      · refine ⟨(e j).1,fun i hi => ?_,fun h => absurd h1 (h j hj).2⟩
        by_cases hij : i = j
        · subst hij; exact ⟨fun h2 => absurd (h2.symm.trans h1) (hne i hi),fun _ => rfl⟩
        · have:=hd i j hi hj hij
          exact ⟨fun h2 => absurd (h2.symm.trans h1) this.2.1,fun h2 => absurd (h2.symm.trans h1) this.2.2.2⟩
    · push Not at h
      exact ⟨y,fun j hj => ⟨fun h' => absurd h' (h j hj).1,fun h' => absurd h' (h j hj).2⟩,fun _ => rfl⟩
  choose g g1 g2 using key
  have g3 : ∀ j,S j → g (e j).1 = (e j).2 ∧ g (e j).2 = (e j).1:=fun j hj =>
    ⟨(g1 _ j hj).1 rfl,(g1 _ j hj).2 rfl⟩
  have g4 : ∀ y,g y ≠ y → ∃ j,S j ∧ (y = (e j).1 ∨ y = (e j).2):=by
    intro y hy; by_contra hcon; push Not at hcon; exact hy (g2 y hcon)
  refine ⟨g,fun y => ?_,g3,g4⟩
  by_cases h : g y = y
  · rw [h,h]
  · obtain ⟨j,hj,h1 | h1⟩:=g4 y h
    · rw [h1,(g3 j hj).1,(g3 j hj).2]
    · rw [h1,(g3 j hj).2,(g3 j hj).1]
lemma balance_stage {Y G : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq G] (I : Y → Y → Prop)
    (hI : ∀ a b,I a b → I b a) (sd : Y → Bool) (Q g z t E : ℕ) (col : Fin Q → G) (Zs : Fin Q → Finset Y)
    (want : Fin Q → Option Bool)
    (hg : ∀ a,∀ T : Finset Y,(∀ b ∈ T,I a b) → T.card ≤ g) (hz : ∀ p,(Zs p).card ≤ z)
    (ht : ∀ p,∀ T : Finset (Fin Q),(∀ q ∈ T,col q = col p) → T.card ≤ t)
    (hE : ∀ b : Bool,∃ T : Finset (Y × Y),(∀ u ∈ T,I u.1 u.2 ∧ sd u.1 = b) ∧ E ≤ T.card)
    (hsize : 2 * (z * g) + 2 * Q + 4 * (t * g) < E) :
    ∃ e : Fin Q → Option (Y × Y),(∀ p,want p = none → e p = none) ∧
      (∀ p b,want p = some b → ∃ u,e p = some u ∧ I u.1 u.2 ∧ sd u.1 = b ∧ u.1 ∉ Zs p ∧ u.2 ∉ Zs p) ∧
      (∀ p q u v,q ≠ p → e p = some u → e q = some v → u ≠ v ∧ u ≠ (v.2,v.1) ∧
        (col p = col q → u.1 ≠ v.1 ∧ u.1 ≠ v.2 ∧ u.2 ≠ v.1 ∧ u.2 ≠ v.2)):=by
  classical
  have star : ∀ a,(zA.filter (fun u : Y × Y => I u.1 u.2 ∧ (u.1 = a ∨ u.2 = a))).card ≤ 2 * g:=by
    intro a
    have hsub : zA.filter (fun u : Y × Y => I u.1 u.2 ∧ (u.1 = a ∨ u.2 = a)) ⊆
        (zA.filter (fun b => I a b)).image (fun b => (a,b)) ∪
        (zA.filter (fun b => I a b)).image (fun b => (b,a)):=by
      rintro ⟨x,y⟩ hu
      obtain ⟨_,h1,h2 | h2⟩:=zC.1 hu
      · exact zU _ (qG.2 ⟨y,by simp only at h2; subst h2; simpa using h1,by simp only at h2; rw [h2]⟩)
      · exact qF _ (qG.2 ⟨x,by simp only at h2; subst h2; simpa using hI _ _ h1,by simp only at h2; rw [h2]⟩)
    have h1:=hg a (zA.filter (fun b => I a b)) (fun b hb => (zC.1 hb).2)
    calc _ ≤ _:=(zM hsub).trans (zS _ _)
      _ ≤ g + g:=wQ (wR.trans h1) (wR.trans h1)
      _ = _:=by ring
  let cand : Fin Q → Finset (Option (Y × Y)):=fun p => zA.filter (fun o =>
    match want p with
    | none => o = none
    | some b => ∃ u,o = some u ∧ I u.1 u.2 ∧ sd u.1 = b ∧ u.1 ∉ Zs p ∧ u.2 ∉ Zs p)
  have cn0 : ∀ p,want p = none → ∀ o,o ∈ cand p ↔ o = none:=by
    intro p hp o; simp [cand,hp]
  have cs0 : ∀ p b,want p = some b → ∀ o,o ∈ cand p ↔
      ∃ u,o = some u ∧ I u.1 u.2 ∧ sd u.1 = b ∧ u.1 ∉ Zs p ∧ u.2 ∉ Zs p:=by
    intro p b hp o; simp only [cand,hp,zC,zF,true_and]
  let conf : Fin Q → Fin Q → Option (Y × Y) → Option (Y × Y) → Prop:=fun p q o o' =>
    ∃ u v,o = some u ∧ o' = some v ∧ (u = v ∨ u = (v.2,v.1) ∨
      (col p = col q ∧ (u.1 = v.1 ∨ u.1 = v.2 ∨ u.2 = v.1 ∨ u.2 = v.2)))
  have main : ∀ p,∀ h : Fin Q → Option (Y × Y),∃ a ∈ cand p,∀ i,i ≠ p → ¬ conf p i a (h i):=by
    intro p h
    cases hw : want p with
    | none => exact ⟨none,(cn0 p hw _).2 rfl,fun i _ => by rintro ⟨u,v,h1,_⟩; exact absurd h1 (by simp)⟩
    | some b =>
      by_contra hcon
      push Not at hcon
      obtain ⟨T,hT,hTE⟩:=hE b
      let St : Y → Finset (Y × Y):=fun a => zA.filter (fun u : Y × Y => I u.1 u.2 ∧ (u.1 = a ∨ u.2 = a))
      let S1 : Fin Q → Finset (Y × Y):=fun i => match h i with
        | none => ∅
        | some v => {v,(v.2,v.1)}
      let S2 : Fin Q → Finset (Y × Y):=fun i => match h i with
        | none => ∅
        | some v => St v.1 ∪ St v.2
      have s1 : ∀ i,(S1 i).card ≤ 2:=by
        intro i; simp only [S1]; split
        · simp
        · exact wA
      have s2 : ∀ i,(S2 i).card ≤ 4 * g:=by
        intro i; simp only [S2]; split
        · simp
        · refine (zS _ _).trans ?_
          have a1:=star (‹Y × Y›).1
          rename_i v _
          have a1:=star v.1
          have a2:=star v.2
          simp only [St]; omega
      have hsub : T ⊆ ((Zs p).biUnion St ∪ (zA : Finset (Fin Q)).biUnion S1) ∪
          (zA.filter (fun i => col i = col p)).biUnion S2:=by
        intro u hu
        obtain ⟨u1,u2⟩:=hT u hu
        by_cases k1 : u.1 ∈ Zs p
        · exact zU _ (zU _ (zV.2 ⟨u.1,k1,by simp [St,u1]⟩))
        by_cases k2 : u.2 ∈ Zs p
        · exact zU _ (zU _ (zV.2 ⟨u.2,k2,by simp [St,u1]⟩))
        obtain ⟨i,_,u',v,e1,e2,e3⟩:=hcon (some u) ((cs0 p b hw _).2 ⟨u,rfl,u1,u2,k1,k2⟩)
        obtain rfl : u = u':=Option.some.inj e1
        rcases e3 with e3 | e3 | ⟨e3,e4⟩
        · exact zU _ (qF _ (zV.2 ⟨i,zF _,by simp [S1,e2,e3]⟩))
        · exact zU _ (qF _ (zV.2 ⟨i,zF _,by simp [S1,e2,e3]⟩))
        · refine qF _ (zV.2 ⟨i,by simp [e3],?_⟩)
          simp only [S2,e2,St,qJ,zC,zF,true_and]
          tauto
      have c0:=zM hsub
      have c1:=zS ((Zs p).biUnion St ∪ (zA : Finset (Fin Q)).biUnion S1)
          ((zA.filter (fun i => col i = col p)).biUnion S2)
      have c2:=zS ((Zs p).biUnion St) ((zA : Finset (Fin Q)).biUnion S1)
      have c3 : ((Zs p).biUnion St).card ≤ z * (2 * g) :=
        (qT _ _ (2 * g) (fun a _ => star a)).trans (zT _ (hz p))
      have c4 : ((zA : Finset (Fin Q)).biUnion S1).card ≤ Q * 2 :=
        (qT _ _ 2 (fun a _ => s1 a)).trans (by simp)
      have c5 : ((zA.filter (fun i => col i = col p)).biUnion S2).card ≤ t * (4 * g) :=
        (qT _ _ (4 * g) (fun a _ => s2 a)).trans
          (zT _ (ht p _ (fun q hq => (zC.1 hq).2)))
      have c6 : z * (2 * g) = 2 * (z * g):=by ring
      have c7 : t * (4 * g) = 4 * (t * g):=by ring
      omega
  obtain ⟨e,e1,e2⟩:=greedy_pair Q cand conf (fun p h _ => main p h)
    (by
      rintro p q o o' ⟨u,v,h1,h2,h3⟩
      refine ⟨v,u,h2,h1,?_⟩
      rcases h3 with h3 | h3 | ⟨h3,h4⟩
      · exact Or.inl h3.symm
      · exact Or.inr (Or.inl (by rw [h3]))
      · refine Or.inr (Or.inr ⟨h3.symm,?_⟩)
        rcases h4 with h | h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr (Or.inl h.symm))
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr (Or.inr h.symm)))
    (fun p => by obtain ⟨a,ha,_⟩:=main p (fun _ => none); exact ⟨a,ha⟩)
  refine ⟨e,fun p hp => (cn0 p hp _).1 (e1 p),fun p b hp => (cs0 p b hp _).1 (e1 p),fun p q u v hpq h1 h2 => ?_⟩
  have h3:=e2 p q hpq
  refine ⟨fun h => h3 ⟨u,v,h1,h2,Or.inl h⟩,fun h => h3 ⟨u,v,h1,h2,Or.inr (Or.inl h)⟩,fun hc => ?_⟩
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩ <;>
    exact h3 ⟨u,v,h1,h2,Or.inr (Or.inr ⟨hc,by tauto⟩)⟩
lemma pair_colour {Y W : Type*} [DecidableEq Y] [Fintype W] [DecidableEq W] (Q g L : ℕ) (hL : 0 < L)
    (S : Fin Q → Finset Y) (hS : ∀ j,(S j).card ≤ 4)
    (hg : ∀ a,(zA.filter (fun j => a ∈ S j)).card ≤ g) (hW : 4 * g + L < zH W) :
    ∃ c : Fin Q → W,(∀ j i,i ≠ j → c j = c i → Disjoint (S j) (S i)) ∧
      ∀ w,(zA.filter (fun j => c j = w)).card ≤ Q / L + 1:=by
  classical
  obtain ⟨c,hc⟩:=greedy_colour (W:=W) Q (4 * g + L)
    (fun j i => ¬ Disjoint (S j) (S i) ∨ (j : ℕ) / L = (i : ℕ) / L)
    (fun j i h => h.elim (fun h => Or.inl (fun h' => h h'.symm)) (fun h => Or.inr h.symm))
    (by
      intro j T hT
      have hsub : T ⊆ ((S j).biUnion fun a => zA.filter (fun i => a ∈ S i)) ∪
          zA.filter (fun i : Fin Q => (j : ℕ) / L = (i : ℕ) / L):=by
        intro i hi
        rcases hT i hi with h | h
        · obtain ⟨a,h1,h2⟩:=jY.1 h
          exact zU _ (zV.2 ⟨a,h1,by simp [h2]⟩)
        · exact qF _ (by simp [h])
      have c1 : ((S j).biUnion fun a => zA.filter (fun i => a ∈ S i)).card ≤ 4 * g :=
        (qT _ _ g (fun a _ => hg a)).trans (zT _ (hS j))
      have c2 : (zA.filter (fun i : Fin Q => (j : ℕ) / L = (i : ℕ) / L)).card ≤ L:=by
        calc _ ≤ (zI L).card:=by
              apply qK (fun i : Fin Q => (i : ℕ) % L)
              · intro i _; simpa using Nat.mod_lt _ hL
              · intro i hi i' hi' h
                simp only [qC,zF,true_and,Set.mem_setOf_eq] at hi hi'
                have h' : (i : ℕ) % L = (i' : ℕ) % L:=h
                apply Fin.ext
                rw [← Nat.div_add_mod (i : ℕ) L,← Nat.div_add_mod (i' : ℕ) L,h',← hi,← hi']
          _ = L:=vN L
      exact (zM hsub).trans ((zS _ _).trans (wQ c1 c2)))
    hW
  refine ⟨c,fun j i hij h => ?_,fun w => ?_⟩
  · by_contra hd; exact hc j i hij (Or.inl hd) h
  · calc _ ≤ (zI (Q / L + 1)).card:=by
          apply qK (fun i : Fin Q => (i : ℕ) / L)
          · intro i _
            have : (i : ℕ) / L ≤ Q / L:=jZ i.2.le
            simp only [Finset.coe_range,Set.mem_Iio]; omega
          · intro i hi i' hi' h
            simp only [qC,zF,true_and,Set.mem_setOf_eq] at hi hi'
            by_contra hne
            exact hc i i' (Ne.symm hne) (Or.inr h) (hi.trans hi'.symm)
      _ = _:=vN _
def coreP {M : ℕ} (c : ZMod M) (y : Bool × ZMod M) : Bool × ZMod M :=
  if c - y.2 = y.2 then (!y.1,y.2) else (y.1,c - y.2)
lemma coreP_spec {M : ℕ} (c : ZMod M) (y : Bool × ZMod M) : coreP c (coreP c y) = y ∧ coreP c y ≠ y ∧
    ∀ c',coreP c y = coreP c' y → c = c':=by
  obtain ⟨i,a⟩:=y
  refine ⟨?_,?_,fun c' h => ?_⟩
  · unfold coreP
    by_cases h : c - a = a
    · simp [h]
    · have h' : ¬ a = c - a:=fun h' => h h'.symm
      simp [h,h']
  · unfold coreP
    by_cases h : c - a = a
    · simp [h]
    · simp [h]
  · unfold coreP at h
    by_cases h1 : c - a = a <;> by_cases h2 : c' - a = a
    · have:=h1.trans h2.symm; exact sub_left_injective this
    · simp [h1,h2] at h
    · simp [h1,h2] at h
    · simp only [h1,h2,if_false,Prod.mk.injEq,true_and] at h
      exact sub_left_injective h
lemma few_bad {D : Type*} (S : Finset D) (x : D → ℝ) (C θ : ℝ) (hθ : 0 < θ) (h : ∑ d ∈ S,(x d)^2 ≤ C) :
    ∀ T ⊆ S,(∀ d ∈ T,θ < |x d|) → (T.card : ℝ) ≤ C / θ^2:=by
  intro T hT hb
  rw [le_div_iff₀ (by positivity)]
  calc (T.card : ℝ) * θ^2 = ∑ d ∈ T,θ^2:=by simp
    _ ≤ ∑ d ∈ T,(x d)^2:=zG fun d hd => by
        rw [← sq_abs (x d)]; exact pow_le_pow_left₀ hθ.le (hb d hd).le 2
    _ ≤ ∑ d ∈ S,(x d)^2:=jI hT fun d _ _ => sq_nonneg _
    _ ≤ C:=h
lemma count_box {I : Type*} [Fintype I] [DecidableEq I] (b s : ℕ) (hb : 0 < b) (hs : s ≤ b) (U : Finset I) :
    ∑ f : I → Fin b,(if ∀ i ∈ U,(f i).val < s then (1:ℝ) else 0) =
      (b : ℝ)^(zH I) * ((s : ℝ)/b)^U.card:=by
  classical
  have h1 : (zA.filter (fun f : I → Fin b => ∀ i ∈ U,(f i).val < s)) =
      Fintype.piFinset (fun i => if i ∈ U then zA.filter (fun a : Fin b => a.val < s) else zA):=by
    ext f
    simp only [zC,zF,true_and,Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ U <;> simp [h]
  have h2 : (zA.filter (fun a : Fin b => a.val < s)).card = s:=by
    have : (zA.filter (fun a : Fin b => a.val < s)) = (zA : Finset (Fin s)).map (Fin.castLEEmb hs):=by
      ext a
      simp only [zC,zF,true_and,qI]
      constructor
      · intro h; exact ⟨⟨a,h⟩,by ext; simp⟩
      · rintro ⟨c,rfl⟩; simp
    rw [this,qM,zR,zX]
  rw [← qO,zN,nsmul_eq_mul,mul_one,h1,Fintype.card_piFinset]
  have h3 : ∀ i,(if i ∈ U then zA.filter (fun a : Fin b => a.val < s) else zA).card =
      if i ∈ U then s else b:=by
    intro i; split_ifs
    · exact h2
    · simp
  have hb' : (b : ℝ) ≠ 0:=by exact_mod_cast hb.ne'
  have h4 : ∀ i,((if i ∈ U then s else b : ℕ) : ℝ) = b * (if i ∈ U then (s:ℝ)/b else 1):=by
    intro i; split_ifs
    · field_simp
    · simp
  simp_rw [h3]
  push_cast [← Finset.prod_natCast]
  rw [jN rfl (g:=fun i => (b:ℝ) * (if i ∈ U then (s:ℝ)/b else 1)) (fun i _ => by
    rw [← h4 i]; push_cast; rfl),Finset.prod_mul_distrib]
  simp [Finset.prod_ite_mem,div_pow]
lemma second_moment {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] (b s : ℕ) (hb : 0 < b) (hs : s ≤ b)
    (W : J → Finset I) (w : ℕ) (hw : ∀ j,(W j).card = w) (K : ℕ)
    (hK : ∀ j,(zA.filter (fun j' => ¬ Disjoint (W j) (W j'))).card ≤ K) :
    ∑ f : I → Fin b,(((zA.filter (fun j => ∀ i ∈ W j,(f i).val < s)).card : ℝ) -
      ((s : ℝ)/b)^w * zH J)^2 ≤ (b : ℝ)^(zH I) * (zH J * K):=by
  classical
  obtain ⟨N,hN⟩ : ∃ N : ℝ,N = (b : ℝ)^(zH I):=⟨_,rfl⟩
  obtain ⟨ρ,hρ⟩ : ∃ ρ : ℝ,ρ = (s : ℝ)/b:=⟨_,rfl⟩
  have hρ0 : 0 ≤ ρ:=by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1:=by
    rw [hρ]; apply div_le_one_of_le₀ (by exact_mod_cast hs) (by positivity)
  have hN0 : 0 ≤ N:=by rw [hN]; positivity
  have hc : ∀ U : Finset I,∑ f : I → Fin b,(if ∀ i ∈ U,(f i).val < s then (1:ℝ) else 0) = N * ρ^U.card:=by
    intro U; rw [hN,hρ]; exact count_box b s hb hs U
  rw [← hN,← hρ]
  have h1 : ∀ f : I → Fin b,(((zA.filter (fun j => ∀ i ∈ W j,(f i).val < s)).card : ℝ) -
      ρ^w * zH J)^2 = ∑ j,∑ j',((if ∀ i ∈ W j,(f i).val < s then (1:ℝ) else 0) - ρ^w) *
        ((if ∀ i ∈ W j',(f i).val < s then (1:ℝ) else 0) - ρ^w):=by
    intro f
    rw [← jT,← sq]
    congr 1
    rw [qU,zZ]
    push_cast
    simp [mul_comm]
  have h2 : ∀ j j',∑ f : I → Fin b,((if ∀ i ∈ W j,(f i).val < s then (1:ℝ) else 0) - ρ^w) *
        ((if ∀ i ∈ W j',(f i).val < s then (1:ℝ) else 0) - ρ^w) = N * (ρ^(W j ∪ W j').card - ρ^w * ρ^w):=by
    intro j j'
    have e : ∀ f : I → Fin b,((if ∀ i ∈ W j,(f i).val < s then (1:ℝ) else 0) - ρ^w) *
        ((if ∀ i ∈ W j',(f i).val < s then (1:ℝ) else 0) - ρ^w) =
        (if ∀ i ∈ W j ∪ W j',(f i).val < s then (1:ℝ) else 0)
        - ρ^w * (if ∀ i ∈ W j,(f i).val < s then (1:ℝ) else 0)
        - ρ^w * (if ∀ i ∈ W j',(f i).val < s then (1:ℝ) else 0)
        + ρ^w * ρ^w * (if ∀ i ∈ (∅ : Finset I),(f i).val < s then (1:ℝ) else 0):=by
      intro f
      by_cases p : ∀ i ∈ W j,(f i).val < s <;> by_cases q : ∀ i ∈ W j',(f i).val < s
      · have : ∀ i ∈ W j ∪ W j',(f i).val < s:=fun i hi =>
          (qJ.1 hi).elim (p i) (q i)
        rw [if_pos p,if_pos q,if_pos this,if_pos (by simp)]; ring
      · have : ¬ ∀ i ∈ W j ∪ W j',(f i).val < s:=fun h => q fun i hi => h i (qF _ hi)
        rw [if_pos p,if_neg q,if_neg this,if_pos (by simp)]; ring
      · have : ¬ ∀ i ∈ W j ∪ W j',(f i).val < s:=fun h => p fun i hi => h i (zU _ hi)
        rw [if_neg p,if_pos q,if_neg this,if_pos (by simp)]; ring
      · have : ¬ ∀ i ∈ W j ∪ W j',(f i).val < s:=fun h => p fun i hi => h i (zU _ hi)
        rw [if_neg p,if_neg q,if_neg this,if_pos (by simp)]; ring
    rw [zJ rfl fun f _ => e f,zW,qU,
      qU,← zQ,← zQ,← zQ,hc,hc,hc,hc,hw,hw]
    simp only [Finset.card_empty,pow_zero]; ring
  rw [zJ rfl fun f _ => h1 f,qD]
  calc _ = ∑ j,∑ j',N * (ρ^(W j ∪ W j').card - ρ^w * ρ^w):=by
        refine zJ rfl fun j _ => ?_
        rw [qD]
        exact zJ rfl fun j' _ => h2 j j'
    _ ≤ ∑ j,∑ j',N * (if ¬ Disjoint (W j) (W j') then 1 else 0):=by
        refine zG fun j _ => zG fun j' _ => ?_
        by_cases h : Disjoint (W j) (W j')
        · rw [if_neg (not_not.2 h),jX h,hw,hw,pow_add]; simp
        · rw [if_pos h]
          have:=pow_le_one₀ hρ0 hρ1 (n:=(W j ∪ W j').card)
          have h0 : 0 ≤ ρ^w * ρ^w:=by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) hN0
    _ = ∑ j,N * ((zA.filter (fun j' => ¬ Disjoint (W j) (W j'))).card : ℝ):=by
        refine zJ rfl fun j _ => ?_
        rw [← zQ,zZ]; push_cast; rfl
    _ ≤ ∑ j : J,N * (K : ℝ):=by
        refine zG fun j _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hK j) hN0
    _ = _:=by simp; ring
lemma sq_exists {I : Type*} [Fintype I] [DecidableEq I] (b s : ℕ) (hb : 0 < b) (g : (I → Fin b) → ℝ) (C : ℝ)
    (h : ∑ f : I → Fin b,g f ≤ (b : ℝ)^(zH I) * C) : ∃ f,g f ≤ C:=by
  classical
  by_contra hcon
  push Not at hcon
  haveI : Nonempty (Fin b):=⟨⟨0,hb⟩⟩
  have h1 : ∑ f : I → Fin b,C < ∑ f : I → Fin b,g f :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => hcon f)
  simp only [zN,zR,Fintype.card_fun,zX,nsmul_eq_mul] at h1
  push_cast at h1
  linarith
lemma quasi_sets (M s : ℕ) [NeZero M] (hs : s ≤ M) :
    ∃ S1 S2 : Finset (ZMod M),
      (((S1.card : ℝ) - s)^2 ≤ 20 * M) ∧ (((S2.card : ℝ) - s)^2 ≤ 20 * M) ∧
      (∑ d ∈ (zA : Finset (ZMod M)).erase 0,
        (((zA.filter (fun x => x ∈ S1 ∧ x + d ∈ S1)).card : ℝ) - (s:ℝ)^2 / M)^2 ≤ 20 * (M:ℝ)^2) ∧
      (∑ d ∈ (zA : Finset (ZMod M)).erase 0,
        (((zA.filter (fun x => x ∈ S2 ∧ x + d ∈ S2)).card : ℝ) - (s:ℝ)^2 / M)^2 ≤ 20 * (M:ℝ)^2) ∧
      (∑ d : ZMod M,(((zA.filter (fun x => x ∈ S1 ∧ d - x ∈ S2)).card : ℝ) - (s:ℝ)^2 / M)^2 ≤ 20 * (M:ℝ)^2) ∧
      (∑ d : ZMod M,(((zA.filter (fun x => x ∈ S1 ∧ x + d ∈ S2)).card : ℝ) - (s:ℝ)^2 / M)^2 ≤ 20 * (M:ℝ)^2):=by
  classical
  have hM : 0 < M:=Nat.pos_of_ne_zero (NeZero.ne M)
  have hMr : (0 : ℝ) < M:=by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M:=by exact_mod_cast hM
  have hcard : zH (ZMod M) = M:=ZMod.card M
  let I:=ZMod M × Bool
  let Sf : (I → Fin M) → Bool → Finset (ZMod M):=fun f i => zA.filter (fun x => (f (x,i)).val < s)
  have hSf : ∀ f i x,x ∈ Sf f i ↔ (f (x,i)).val < s:=fun f i x => by simp [Sf]
  have single : ∀ i : Bool,∑ f : I → Fin M,(((Sf f i).card : ℝ) - s)^2 ≤ (M:ℝ)^(zH I) * M:=by
    intro i
    have h:=second_moment (I:=I) (J:=ZMod M) M s hM hs (fun x => {(x,i)}) 1 (fun x => by simp) 1
      (fun x => by
        rw [kK]; intro a ha b hb
        simp only [zC,zF,true_and,Finset.disjoint_singleton,ne_eq,not_not,Prod.mk.injEq,and_true] at ha hb
        rw [← ha,← hb])
    rw [hcard] at h
    refine le_trans (le_of_eq ?_) (h.trans (by push_cast; rw [mul_one]))
    refine zJ rfl fun f _ => ?_
    have e : (s:ℝ)/M ^1 * M = s:=by rw [pow_one]; field_simp
    simp only [zL,forall_eq,pow_one]
    congr 2
    field_simp
  have pair : ∀ (i j : Bool) (φ : ZMod M ≃ ZMod M),(∀ x,(x,i) ≠ (φ x,j)) →
      ∑ f : I → Fin M,(((zA.filter (fun x => x ∈ Sf f i ∧ φ x ∈ Sf f j)).card : ℝ) - (s:ℝ)^2/M)^2 ≤
        (M:ℝ)^(zH I) * (4 * M):=by
    intro i j φ hφ
    have h:=second_moment (I:=I) (J:=ZMod M) M s hM hs (fun x => {(x,i),(φ x,j)}) 2
      (fun x => qS (hφ x)) 4
      (fun x => by
        have : zA.filter (fun x' => ¬ Disjoint ({(x,i),(φ x,j)} : Finset I) {(x',i),(φ x',j)}) ⊆
            {x,φ x,φ.symm x,φ.symm (φ x)}:=by
          intro x' hx'
          have hx2:=(zC.1 hx').2
          rw [jY] at hx2
          obtain ⟨a,ha,hb⟩:=hx2
          simp only [zK,zL] at ha hb ⊢
          rcases ha with rfl | rfl <;> rcases hb with hb | hb <;> replace hb:=congrArg Prod.fst hb <;> dsimp only at hb
          · exact Or.inl hb.symm
          · right; right; left; rw [hb]; simp
          · right; left; exact hb.symm
          · right; right; right; rw [hb]; simp
        exact (zM this).trans Finset.card_le_four)
    rw [hcard] at h
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by push_cast; ring)))
    refine zJ rfl fun f _ => ?_
    have e : ((s:ℝ)/M)^2 * M = (s:ℝ)^2/M:=by field_simp
    rw [e]
    congr 3
    apply congrArg
    ext x; simp [hSf]
  let q1 : (I → Fin M) → ℝ:=fun f => M * (((Sf f false).card : ℝ) - s)^2 + M * (((Sf f true).card : ℝ) - s)^2 +
      (∑ d ∈ (zA : Finset (ZMod M)).erase 0,
        (((zA.filter (fun x => x ∈ Sf f false ∧ x + d ∈ Sf f false)).card : ℝ) - (s:ℝ)^2 / M)^2) +
      (∑ d ∈ (zA : Finset (ZMod M)).erase 0,
        (((zA.filter (fun x => x ∈ Sf f true ∧ x + d ∈ Sf f true)).card : ℝ) - (s:ℝ)^2 / M)^2) +
      (∑ d : ZMod M,(((zA.filter (fun x => x ∈ Sf f false ∧ d - x ∈ Sf f true)).card : ℝ) - (s:ℝ)^2 / M)^2) +
      (∑ d : ZMod M,(((zA.filter (fun x => x ∈ Sf f false ∧ x + d ∈ Sf f true)).card : ℝ) - (s:ℝ)^2 / M)^2)
  obtain ⟨N,hN⟩ : ∃ N : ℝ,N = (M:ℝ)^(zH I):=⟨_,rfl⟩
  have hN0 : 0 ≤ N:=by rw [hN]; positivity
  have sumd : ∀ (D : Finset (ZMod M)) (i j : Bool) (φ : ZMod M → (ZMod M ≃ ZMod M)),(∀ d ∈ D,∀ x,(x,i) ≠ (φ d x,j)) →
      ∑ f : I → Fin M,∑ d ∈ D,(((zA.filter (fun x => x ∈ Sf f i ∧ φ d x ∈ Sf f j)).card : ℝ) - (s:ℝ)^2/M)^2 ≤
        N * (4 * M^2):=by
    intro D i j φ h
    rw [qD]
    calc _ ≤ ∑ d ∈ D,N * (4 * M):=zG fun d hd => by rw [hN]; exact pair i j (φ d) (h d hd)
      _ ≤ M * (N * (4 * M)):=by
          rw [zN,nsmul_eq_mul]
          have : (D.card : ℝ) ≤ M:=by
            have:=vV D; rw [hcard] at this; exact_mod_cast this
          gcongr
      _ = _:=by ring
  obtain ⟨f,hf⟩:=sq_exists (I:=I) M s hM q1 (18 * (M:ℝ)^2) (by
    have k1:=sumd ((zA : Finset (ZMod M)).erase 0) false false (fun d => vU d)
      (fun d hd x h => (qB.1 hd).1 (by simpa using h))
    have k2:=sumd ((zA : Finset (ZMod M)).erase 0) true true (fun d => vU d)
      (fun d hd x h => (qB.1 hd).1 (by simpa using h))
    have k3:=sumd zA false true (fun d => Equiv.subLeft d) (fun d hd x h => by simp at h)
    have k4:=sumd zA false true (fun d => vU d) (fun d hd x h => by simp at h)
    have k5:=mul_le_mul_of_nonneg_left (single false) hMr.le
    have k6:=mul_le_mul_of_nonneg_left (single true) hMr.le
    rw [← hN] at k5 k6 ⊢
    simp only [Equiv.coe_addRight,Equiv.subLeft_apply] at k1 k2 k3 k4
    simp only [q1,zW]
    rw [← zQ,← zQ]
    have k7 : N * (18 * (M:ℝ)^2) = (M:ℝ) * (N * M) + M * (N * M) + N * (4 * (M:ℝ)^2) + N * (4 * (M:ℝ)^2) +
      N * (4 * (M:ℝ)^2) + N * (4 * (M:ℝ)^2):=by ring
    rw [k7]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add k5 k6) k1) k2) k3) k4)
  simp only [q1] at hf
  have p1 : 0 ≤ (M:ℝ) * (((Sf f false).card : ℝ) - s)^2:=by positivity
  have p2 : 0 ≤ (M:ℝ) * (((Sf f true).card : ℝ) - s)^2:=by positivity
  have p3:=wC (s:=(zA : Finset (ZMod M)).erase 0) (f:=fun d => (((zA.filter (fun x => x ∈ Sf f false ∧ x + d ∈ Sf f false)).card : ℝ) - (s:ℝ)^2 / M)^2) (fun d _ => sq_nonneg _)
  have p4:=wC (s:=(zA : Finset (ZMod M)).erase 0) (f:=fun d => (((zA.filter (fun x => x ∈ Sf f true ∧ x + d ∈ Sf f true)).card : ℝ) - (s:ℝ)^2 / M)^2) (fun d _ => sq_nonneg _)
  have p5:=wC (s:=(zA : Finset (ZMod M))) (f:=fun d => (((zA.filter (fun x => x ∈ Sf f false ∧ d - x ∈ Sf f true)).card : ℝ) - (s:ℝ)^2 / M)^2) (fun d _ => sq_nonneg _)
  have p6:=wC (s:=(zA : Finset (ZMod M))) (f:=fun d => (((zA.filter (fun x => x ∈ Sf f false ∧ x + d ∈ Sf f true)).card : ℝ) - (s:ℝ)^2 / M)^2) (fun d _ => sq_nonneg _)
  have hMM : 0 ≤ (M:ℝ)^2:=by positivity
  refine ⟨Sf f false,Sf f true,?_,?_,by linarith,by linarith,by linarith,by linarith⟩
  · apply le_of_mul_le_mul_left _ hMr; nlinarith
  · apply le_of_mul_le_mul_left _ hMr; nlinarith
lemma embed {Y X : Type*} [Fintype Y] [Fintype X] [DecidableEq Y] [DecidableEq X]
    (A : Finset (Finset Y)) (hA3 : ∀ B ∈ A,B.card = 3)
    (hA : ∀ B ∈ A,∀ D ∈ A,∀ a b,a ≠ b → a ∈ B → b ∈ B → a ∈ D → b ∈ D → B = D)
    (op : X → X → X) (op1 : ∀ a b,op a b = op b a) (op2 : ∀ a b,op a (op a b) = b)
    (op3 : ∀ a b,a ≠ b → op a b ≠ a)
    (T : X → X → Prop) (T1 : ∀ a b,T a b → T b a) (T2 : ∀ a b,T a b → T a (op a b))
    (T0 : ∀ a b,T a b → a ≠ b)
    (tt : X → X → Y) (tt1 : ∀ a b,tt a b = tt b a)
    (M : X → Y → Y) (M1 : ∀ x y,M x (M x y) = y)
    (M2 : ∀ y y',y ≠ y' → ((¬ ∃ B ∈ A,y ∈ B ∧ y' ∈ B) ↔ ∃ x,M x y = y'))
    (M3 : ∀ x x' y,M x y = M x' y → M x y ≠ y → x = x')
    (Z1 : ∀ x y,M x y = y → ∃ x',T x x' ∧ tt x x' = y)
    (Z2 : ∀ x x',T x x' → M x (tt x x') = tt x x')
    (Z3 : ∀ x x' x'',T x x' → T x x'' → tt x x' = tt x x'' → x' = x'') :
    ∃ F : Finset (Finset (Y ⊕ X)),(∀ B ∈ F,B.card = 3) ∧
      (∀ a b,a ≠ b → ∃ B ∈ F,a ∈ B ∧ b ∈ B ∧ ∀ D ∈ F,a ∈ D → b ∈ D → D = B) ∧
      (∀ B : Finset Y,B.map Function.Embedding.inl ∈ F ↔ B ∈ A):=by
  classical
  obtain ⟨F,hF⟩ : ∃ F : Finset (Finset (Y ⊕ X)),∀ D,D ∈ F ↔
      ((∃ B ∈ A,D = B.map Function.Embedding.inl) ∨
       (∃ x y,M x y ≠ y ∧ D = {Sum.inr x,Sum.inl y,Sum.inl (M x y)}) ∨
       (∃ x x',T x x' ∧ D = {Sum.inr x,Sum.inr x',Sum.inl (tt x x')}) ∨
       (∃ x x',x ≠ x' ∧ ¬ T x x' ∧ D = {Sum.inr x,Sum.inr x',Sum.inr (op x x')})) :=
    ⟨zA.filter _,fun D => by simp only [zC,zF,true_and]; rfl⟩
  have op3' : ∀ a b,a ≠ b → op a b ≠ b:=fun a b h => by rw [op1]; exact op3 b a h.symm
  have uYY : ∀ y y',y ≠ y' → ∀ D ∈ F,Sum.inl y ∈ D → Sum.inl y' ∈ D →
      (∃ B ∈ A,y ∈ B ∧ y' ∈ B ∧ D = B.map Function.Embedding.inl) ∨
      (∃ x,M x y = y' ∧ D = {Sum.inr x,Sum.inl y,Sum.inl y'}):=by
    intro y y' hne D hD h1 h2
    rcases (hF D).1 hD with ⟨B,hB,rfl⟩ | ⟨x,w,hw,rfl⟩ | ⟨x,x',hx,rfl⟩ | ⟨x,x',hx,hx',rfl⟩
    · left; exact ⟨B,hB,by simpa using h1,by simpa using h2,rfl⟩
    · right
      simp only [zK,zL,reduceCtorEq,false_or,Sum.inl.injEq] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨x,rfl,rfl⟩
      · exact ⟨x,M1 _ _,by congr 1; exact kN _ _⟩
      · exact absurd rfl hne
    · simp only [zK,zL,reduceCtorEq,false_or,Sum.inl.injEq] at h1 h2
      exact absurd (h1.trans h2.symm) hne
    · simp at h1
  have uXY : ∀ x y,∀ D ∈ F,Sum.inr x ∈ D → Sum.inl y ∈ D →
      (M x y ≠ y ∧ D = {Sum.inr x,Sum.inl y,Sum.inl (M x y)}) ∨
      (∃ x',T x x' ∧ tt x x' = y ∧ D = {Sum.inr x,Sum.inr x',Sum.inl y}):=by
    intro x y D hD h1 h2
    rcases (hF D).1 hD with ⟨B,hB,rfl⟩ | ⟨z,w,hw,rfl⟩ | ⟨z,z',hx,rfl⟩ | ⟨z,x',hx,hx',rfl⟩
    · simp at h1
    · left
      simp only [zK,zL,reduceCtorEq,false_or,or_false,Sum.inl.injEq,
        Sum.inr.injEq] at h1 h2
      subst h1
      rcases h2 with rfl | rfl
      · exact ⟨hw,rfl⟩
      · rw [M1]; exact ⟨hw.symm,by congr 1; exact kN _ _⟩
    · right
      simp only [zK,zL,reduceCtorEq,false_or,or_false,Sum.inl.injEq,
        Sum.inr.injEq] at h1 h2
      rcases h1 with rfl | rfl
      · exact ⟨z',hx,h2.symm,by rw [h2]⟩
      · refine ⟨z,T1 _ _ hx,by rw [tt1]; exact h2.symm,?_⟩
        rw [h2]; exact kO _ _ _
    · simp at h2
  have uXX : ∀ x x',x ≠ x' → ∀ D ∈ F,Sum.inr x ∈ D → Sum.inr x' ∈ D →
      (T x x' ∧ D = {Sum.inr x,Sum.inr x',Sum.inl (tt x x')}) ∨
      (¬ T x x' ∧ D = {Sum.inr x,Sum.inr x',Sum.inr (op x x')}):=by
    intro x x' hne D hD h1 h2
    rcases (hF D).1 hD with ⟨B,hB,rfl⟩ | ⟨z,w,hw,rfl⟩ | ⟨z,z',hx,rfl⟩ | ⟨z,z',hx,hx',rfl⟩
    · simp at h1
    · simp only [zK,zL,reduceCtorEq,or_false,
        Sum.inr.injEq] at h1 h2
      exact absurd (h1.trans h2.symm) hne
    · left
      simp only [zK,zL,reduceCtorEq,or_false,
        Sum.inr.injEq] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨hx,rfl⟩
      · exact ⟨T1 _ _ hx,by rw [tt1]; exact kO _ _ _⟩
      · exact absurd rfl hne
    · right
      have k1 : op z (op z z') = z':=op2 _ _
      have k2 : op z' (op z z') = z:=by rw [op1 z z']; exact op2 _ _
      have k3 : ¬ T z (op z z'):=fun h => hx' (by have:=T2 _ _ h; rwa [op2] at this)
      have k4 : ¬ T z' (op z z'):=fun h => hx' (by
        have:=T2 _ _ h; rw [k2] at this; exact T1 _ _ this)
      simp only [zK,zL,Sum.inr.injEq] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact ⟨hx',rfl⟩
      · exact ⟨k3,by rw [k1]; congr 1; exact kN _ _⟩
      · exact ⟨fun h => hx' (T1 _ _ h),by rw [op1 x x']; exact kO _ _ _⟩
      · exact absurd rfl hne
      · refine ⟨k4,?_⟩
        rw [k2]; ext a; simp only [zK,zL]; tauto
      · refine ⟨fun h => k3 (T1 _ _ h),?_⟩
        rw [op1 (op _ _),k1]; ext a; simp only [zK,zL]; tauto
      · refine ⟨fun h => k4 (T1 _ _ h),?_⟩
        rw [op1 (op _ _),k2]; ext a; simp only [zK,zL]; tauto
      · exact absurd rfl hne
  refine ⟨F,?_,?_,?_⟩
  · intro D hD
    rcases (hF D).1 hD with ⟨B,hB,rfl⟩ | ⟨x,w,hw,rfl⟩ | ⟨x,x',hx,rfl⟩ | ⟨x,x',hx,hx',rfl⟩
    · rw [qM]; exact hA3 B hB
    · exact wN.2 ⟨_,_,_,by simp,by simp,by simpa using hw.symm,rfl⟩
    · exact wN.2 ⟨_,_,_,by simpa using T0 _ _ hx,by simp,by simp,rfl⟩
    · exact wN.2 ⟨_,_,_,by simpa using hx,by simpa using (op3 _ _ hx).symm,
        by simpa using (op3' _ _ hx).symm,rfl⟩
  · have hXY : ∀ x y,∃ B ∈ F,Sum.inr x ∈ B ∧ Sum.inl y ∈ B ∧
        ∀ D ∈ F,Sum.inr x ∈ D → Sum.inl y ∈ D → D = B:=by
      intro x y
      by_cases h : M x y = y
      · obtain ⟨x',h1,h2⟩:=Z1 x y h
        refine ⟨{Sum.inr x,Sum.inr x',Sum.inl y},(hF _).2 (Or.inr (Or.inr (Or.inl ⟨x,x',h1,by rw [h2]⟩))),
          by simp,by simp,fun D hD d1 d2 => ?_⟩
        rcases uXY x y D hD d1 d2 with ⟨h3,_⟩ | ⟨z,h3,h4,rfl⟩
        · exact absurd h h3
        · rw [Z3 x x' z h1 h3 (h2.trans h4.symm)]
      · refine ⟨{Sum.inr x,Sum.inl y,Sum.inl (M x y)},(hF _).2 (Or.inr (Or.inl ⟨x,y,h,rfl⟩)),
          by simp,by simp,fun D hD d1 d2 => ?_⟩
        rcases uXY x y D hD d1 d2 with ⟨_,h3⟩ | ⟨z,h3,h4,rfl⟩
        · exact h3
        · exact absurd (by have:=Z2 x z h3; rwa [h4] at this) h
    rintro (y | x) (y' | x') hne
    · have hne' : y ≠ y':=fun h => hne (by rw [h])
      by_cases h : ∃ B ∈ A,y ∈ B ∧ y' ∈ B
      · obtain ⟨B,hB,h1,h2⟩:=h
        refine ⟨B.map Function.Embedding.inl,(hF _).2 (Or.inl ⟨B,hB,rfl⟩),by simpa using h1,
          by simpa using h2,fun D hD d1 d2 => ?_⟩
        rcases uYY y y' hne' D hD d1 d2 with ⟨C,hC,c1,c2,rfl⟩ | ⟨x,h3,_⟩
        · rw [hA C hC B hB y y' hne' c1 c2 h1 h2]
        · exact absurd ⟨B,hB,h1,h2⟩ ((M2 y y' hne').2 ⟨x,h3⟩)
      · obtain ⟨x,hx⟩:=(M2 y y' hne').1 h
        refine ⟨{Sum.inr x,Sum.inl y,Sum.inl y'},(hF _).2 (Or.inr (Or.inl ⟨x,y,by rw [hx]; exact hne'.symm,
          by rw [hx]⟩)),by simp,by simp,fun D hD d1 d2 => ?_⟩
        rcases uYY y y' hne' D hD d1 d2 with ⟨C,hC,c1,c2,rfl⟩ | ⟨z,h3,rfl⟩
        · exact absurd ⟨C,hC,c1,c2⟩ h
        · rw [M3 z x y (h3.trans hx.symm) (by rw [h3]; exact hne'.symm)]
    · obtain ⟨B,hB,h1,h2,h3⟩:=hXY x' y
      exact ⟨B,hB,h2,h1,fun D hD d1 d2 => h3 D hD d2 d1⟩
    · exact hXY x y'
    · have hne' : x ≠ x':=fun h => hne (by rw [h])
      by_cases h : T x x'
      · refine ⟨{Sum.inr x,Sum.inr x',Sum.inl (tt x x')},(hF _).2 (Or.inr (Or.inr (Or.inl ⟨x,x',h,rfl⟩))),
          by simp,by simp,fun D hD d1 d2 => ?_⟩
        rcases uXX x x' hne' D hD d1 d2 with ⟨_,h3⟩ | ⟨h3,_⟩
        · exact h3
        · exact absurd h h3
      · refine ⟨{Sum.inr x,Sum.inr x',Sum.inr (op x x')},(hF _).2 (Or.inr (Or.inr (Or.inr ⟨x,x',hne',h,rfl⟩))),
          by simp,by simp,fun D hD d1 d2 => ?_⟩
        rcases uXX x x' hne' D hD d1 d2 with ⟨h3,_⟩ | ⟨_,h3⟩
        · exact absurd h3 h
        · exact h3
  · intro B
    rw [hF]
    constructor
    · rintro (⟨C,hC,h⟩ | ⟨x,y,_,h⟩ | ⟨x,y,_,h⟩ | ⟨x,y,_,_,h⟩)
      · rwa [Finset.map_injective _ h]
      all_goals
        have : (Sum.inr x : Y ⊕ X) ∈ B.map Function.Embedding.inl:=by rw [h]; simp
        simp at this
    · intro h; exact Or.inl ⟨B,h,rfl⟩
lemma transport {m n : ℕ} {X : Type*} [Fintype X] [DecidableEq X] (hn : m + zH X = n)
    (𝒜 : Set (System m)) (h : ∀ A ∈ 𝒜,∃ F : Finset (Finset (Fin m ⊕ X)),(∀ B ∈ F,B.card = 3) ∧
      (∀ a b,a ≠ b → ∃ B ∈ F,a ∈ B ∧ b ∈ B ∧ ∀ D ∈ F,a ∈ D → b ∈ D → D = B) ∧
      (∀ B : Finset (Fin m),B.map Function.Embedding.inl ∈ F ↔ B ∈ A)) :
    𝒜.ncard ≤ Set.ncard {F : System n | Steiner F}:=by
  classical
  choose! F h1 h2 h3 using h
  let e : (Fin m ⊕ X) ≃ Fin n:=Fintype.equivOfCardEq (by simp [hn])
  let φ : Finset (Fin m ⊕ X) ↪ Finset (Fin n):=(Finset.mapEmbedding e.toEmbedding).toEmbedding
  have hφ : ∀ B,φ B = B.map e.toEmbedding:=fun B => rfl
  apply Set.ncard_le_ncard_of_injOn (fun A => (F A).map φ) _ _ (Set.toFinite _)
  · intro A hA
    have hmem : ∀ x (B : Finset (Fin m ⊕ X)),x ∈ B.map e.toEmbedding ↔ e.symm x ∈ B:=by
      intro x B; simp [qI,jS,← Equiv.symm_apply_eq]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro B hB
      obtain ⟨C,hC,rfl⟩:=qI.1 hB
      rw [hφ,qM]; exact h1 A hA C hC
    · intro B hB D hD hne
      obtain ⟨C,hC,rfl⟩:=qI.1 hB
      obtain ⟨C',hC',rfl⟩:=qI.1 hD
      by_contra hc
      obtain ⟨x,hx,y,hy,hxy⟩:=wB.1 (not_le.1 hc)
      rw [qA,hφ,hφ,hmem,hmem] at hx hy
      obtain ⟨B,_,_,_,hu⟩:=h2 A hA (e.symm x) (e.symm y) (fun h => hxy (e.symm.injective h))
      exact hne (by rw [hu C hC hx.1 hy.1,hu C' hC' hx.2 hy.2])
    · intro x y hxy
      obtain ⟨B,hB,b1,b2,_⟩:=h2 A hA (e.symm x) (e.symm y) (fun h => hxy (e.symm.injective h))
      exact ⟨φ B,Finset.mem_map_of_mem _ hB,by rw [hφ,hmem]; exact b1,by rw [hφ,hmem]; exact b2⟩
  · intro A hA A' hA' he
    have he' : F A = F A':=Finset.map_injective φ he
    ext B
    rw [← h3 A hA B,← h3 A' hA' B,he']
lemma loss (n m r : ℕ) (κ : ℝ) (hκ : 0 < κ) (h : m + r = n) (hr : 2 * r ≤ n) (hn : 1 ≤ n) (hlog : 2 ≤ zB n)
    (hs : (r : ℝ) * (zB n + 1) ≤ κ * n) :
    -3 * κ * (n : ℝ)^2 + (n : ℝ)^2 / 6 * (zB n - 2) ≤
      -2 * κ * (m : ℝ)^2 + (m : ℝ)^2 / 6 * (zB m - 2):=by
  have hn0 : (0 : ℝ) < n:=by exact_mod_cast hn
  have hr0 : (0 : ℝ) ≤ r:=qL r
  have hmr : (m : ℝ) = n - r:=by rw [← h]; push_cast; ring
  have hr2 : 2 * (r : ℝ) ≤ n:=by exact_mod_cast hr
  have hm0 : (0 : ℝ) < m:=by rw [hmr]; linarith
  have h1 : zB n - zB m ≤ r / m:=by
    rw [← wL hn0.ne' hm0.ne']
    refine (vJ (by positivity)).trans (le_of_eq ?_)
    rw [hmr] at hm0 ⊢; field_simp; ring
  have h2 : (m : ℝ)^2 * (zB n - zB m) ≤ m * r:=by
    calc (m : ℝ)^2 * (zB n - zB m) ≤ (m : ℝ)^2 * (r / m):=by gcongr
      _ = _:=by field_simp
  have h3 : (m : ℝ) * r ≤ n * r:=by gcongr; linarith
  have h4 : (m : ℝ)^2 ≤ (n : ℝ)^2:=by gcongr; linarith
  have h5 : (n : ℝ)^2 - (m : ℝ)^2 ≤ 2 * (n * r):=by rw [hmr]; nlinarith
  have h6 : ((n : ℝ)^2 - (m : ℝ)^2) * (zB n - 2) ≤ 2 * (n * r) * (zB n - 2) :=
    mul_le_mul_of_nonneg_right h5 (by linarith)
  have h7 : (n : ℝ) * (r * (zB n + 1)) ≤ n * (κ * n):=by gcongr
  have h8 : 0 ≤ (n : ℝ) * r:=by positivity
  have h9 : κ * (m : ℝ)^2 ≤ κ * (n : ℝ)^2:=by gcongr
  nlinarith
lemma card_split {α : Type*} [Finite α] (p q r : α → Prop) (h : ∀ a,p a ↔ q a ∨ r a) (hd : ∀ a,q a → ¬ r a) :
    zD {a // p a} = zD {a // q a} + zD {a // r a}:=by
  have h1 : {a | p a} = {a | q a} ∪ {a | r a}:=by ext a; exact h a
  change Set.ncard {a | p a} = Set.ncard {a | q a} + Set.ncard {a | r a}
  rw [h1]
  exact Set.ncard_union_eq (s:={a | q a}) (t:={a | r a}) (Set.disjoint_left.2 hd) (Set.toFinite _) (Set.toFinite _)
lemma swap_family {Y XX Uu : Type*} [DecidableEq Y] (cu : Uu → XX) (ac : Uu × Bool → Prop) (e : Uu × Bool → Y × Y)
    (D : Uu → Finset Y) (h1 : ∀ j,ac j → (e j).1 ≠ (e j).2)
    (h2 : ∀ j,ac j → (e j).1 ∈ D j.1 ∧ (e j).2 ∈ D j.1)
    (h3 : ∀ u,ac (u,false) → ac (u,true) → (e (u,false)).1 ≠ (e (u,true)).1 ∧ (e (u,false)).1 ≠ (e (u,true)).2 ∧
      (e (u,false)).2 ≠ (e (u,true)).1 ∧ (e (u,false)).2 ≠ (e (u,true)).2)
    (h4 : ∀ u v,u ≠ v → cu u = cu v → Disjoint (D u) (D v)) :
    ∃ C : XX → Y → Y,(∀ x y,C x (C x y) = y) ∧
      (∀ j,ac j → C (cu j.1) (e j).1 = (e j).2 ∧ C (cu j.1) (e j).2 = (e j).1) ∧
      ∀ x y,C x y ≠ y → ∃ j,ac j ∧ cu j.1 = x ∧ (y = (e j).1 ∨ y = (e j).2):=by
  have H : ∀ x,∃ g : Y → Y,(∀ y,g (g y) = y) ∧
      (∀ j,(ac j ∧ cu j.1 = x) → g (e j).1 = (e j).2 ∧ g (e j).2 = (e j).1) ∧
      ∀ y,g y ≠ y → ∃ j,(ac j ∧ cu j.1 = x) ∧ (y = (e j).1 ∨ y = (e j).2):=by
    intro x
    apply edge_swap (fun j => ac j ∧ cu j.1 = x) e (fun j hj => h1 j hj.1)
    rintro ⟨u,bu⟩ ⟨v,bv⟩ ⟨hi,hxi⟩ ⟨hj,hxj⟩ hne
    by_cases huv : u = v
    · subst huv
      cases bu <;> cases bv
      · exact absurd rfl hne
      · exact h3 u hi hj
      · obtain ⟨a1,a2,a3,a4⟩:=h3 u hj hi
        exact ⟨a1.symm,a3.symm,a2.symm,a4.symm⟩
      · exact absurd rfl hne
    · have hd:=qH.1 (h4 u v huv (hxi.trans hxj.symm))
      have p:=h2 _ hi
      have q:=h2 _ hj
      exact ⟨fun h => hd p.1 (h ▸ q.1),fun h => hd p.1 (h ▸ q.2),fun h => hd p.2 (h ▸ q.1),
        fun h => hd p.2 (h ▸ q.2)⟩
  choose C c1 c2 c3 using H
  exact ⟨C,c1,fun j hj => c2 _ j ⟨hj,rfl⟩,fun x y h => by
    obtain ⟨j,⟨a,b⟩,c⟩:=c3 x y h; exact ⟨j,a,b,c⟩⟩
lemma bal_count {Y XX Uu : Type*} [DecidableEq Y] [Fintype Y] [Fintype Uu] [DecidableEq XX] (sd : Y → Bool)
    (cu : Uu → XX) (D : Uu → Finset Y) (h4 : ∀ u v,u ≠ v → cu u = cu v → Disjoint (D u) (D v))
    (hb : ∀ u,((D u).filter (fun y => sd y = false)).card = ((D u).filter (fun y => sd y = true)).card)
    (hD : ∀ u,(D u).card ≤ 4) (x : XX) (c : ℕ) (hc : (zA.filter (fun u => cu u = x)).card * 4 ≤ c)
    (P : Y → Prop) [DecidablePred P] (hP : ∀ y,P y ↔ ∃ u,cu u = x ∧ y ∈ D u) :
    (zA.filter (fun y => sd y = false ∧ P y)).card = (zA.filter (fun y => sd y = true ∧ P y)).card ∧
      ∀ i,(zA.filter (fun y => sd y = i ∧ P y)).card ≤ c:=by
  classical
  have key : ∀ i,(zA.filter (fun y => sd y = i ∧ P y)).card =
      ∑ u ∈ zA.filter (fun u => cu u = x),((D u).filter (fun y => sd y = i)).card:=by
    intro i
    rw [← wU]
    · congr 1
      ext y
      simp only [zC,zF,true_and,zV,hP]
      constructor
      · rintro ⟨a,u,b,c⟩; exact ⟨u,b,c,a⟩
      · rintro ⟨u,b,c,a⟩; exact ⟨a,u,b,c⟩
    · intro u hu v hv huv
      have hu':=(zC.1 hu).2
      have hv':=(zC.1 hv).2
      exact Finset.disjoint_filter_filter (h4 u v huv (hu'.trans hv'.symm))
  refine ⟨?_,fun i => ?_⟩
  · rw [key,key]; exact zJ rfl fun u _ => hb u
  · rw [key]
    refine le_trans (Finset.sum_le_card_nsmul _ _ 4 fun u _ => ?_) (by simpa using hc)
    exact (Finset.card_filter_le _ _).trans (hD u)
lemma cross_finish {Y XX : Type*} [Fintype Y] [DecidableEq Y] [Fintype XX] (sd : Y → Bool) (L : Y → Y → Prop)
    (hL : ∀ a b,L a b → L b a) (hL0 : ∀ a,¬ L a a) (M0 : ℕ)
    (hM : ∀ i,(zA.filter (fun y => sd y = i)).card = M0) (z : ℕ) (Bad : Y → Y → Prop)
    (hB : ∀ a,∀ T : Finset Y,(∀ x ∈ T,Bad a x) → T.card ≤ z) (s D l d c k q : ℕ) (hd : 0 < d)
    (hs : ∀ a,s ≤ zD {b // L a b ∧ sd a ≠ sd b}) (hD : ∀ a,zD {b // L a b ∧ sd a ≠ sd b} ≤ D)
    (hl : ∀ a a',a ≠ a' → sd a = sd a' → ¬ Bad a a' →
      zD {b // (L a b ∧ sd a ≠ sd b) ∧ (L a' b ∧ sd a' ≠ sd b)} ≤ l)
    (hk : D + z * D + k * l ≤ d^2) (hk1 : M0 + 1 ≤ 2 * k) (hds : d + c + zH XX ≤ s)
    (C : XX → Y → Y) (C1 : ∀ x y,C x (C x y) = y) (C2 : ∀ x y,C x y ≠ y → L y (C x y) ∧ sd y = sd (C x y))
    (C3 : ∀ a b,L a b → sd a = sd b → ∃ x,C x a = b)
    (C4 : ∀ x x' y,C x y = C x' y → C x y ≠ y → x = x') (Zz : XX → Y → Prop)
    (C5 : ∀ x y,Zz x y → C x y = y)
    (C6 : ∀ x,zD {y // sd y = false ∧ (Zz x y ∨ C x y ≠ y)} = zD {y // sd y = true ∧ (Zz x y ∨ C x y ≠ y)})
    (C7 : ∀ x i,zD {y // sd y = i ∧ (Zz x y ∨ C x y ≠ y)} ≤ c)
    (C8 : ∀ y,zD {b // L y b} + zD {x // Zz x y} = zH XX + q) :
    ∃ M : XX ⊕ Fin q → Y → Y,(∀ x y,M x (M x y) = y) ∧ (∀ x y,M x y ≠ y → L y (M x y)) ∧
      (∀ a b,L a b → ∃ x,M x a = b) ∧ (∀ x x' y,M x y = M x' y → M x y ≠ y → x = x') ∧
      (∀ x y,M (Sum.inl x) y = y ↔ Zz x y) ∧ (∀ x y,M (Sum.inr x) y ≠ y):=by
  classical
  have nc : ∀ {α : Type _} [Fintype α] (p : α → Prop),zD {a // p a} = (zA.filter p).card:=by
    intro α _ p; rw [zO,zP]
  have nc' : ∀ (p : XX → Prop),zD {a // p a} = (zA.filter p).card:=by
    intro p; rw [zO,zP]
  have ncF : ∀ (p : Fin (zH XX) → Prop),zD {a // p a} = (zA.filter p).card:=by
    intro p; rw [zO,zP]
  let ε : XX ≃ Fin (zH XX):=Fintype.equivFin XX
  let V : Bool → Finset Y:=fun i => zA.filter (fun y => sd y = i)
  let P : XX → Y → Prop:=fun x y => Zz x y ∨ C x y ≠ y
  let U : Bool → Fin (zH XX) → Finset Y:=fun i x =>
    zA.filter (fun y => sd y = i ∧ ¬ P (ε.symm x) y)
  have hUV : ∀ i x,(V i \ U i x).card = zD {y // sd y = i ∧ P (ε.symm x) y}:=by
    intro i x
    rw [nc]; congr 1; ext y
    simp only [V,U,qE,zC,zF,true_and]; tauto
  have hUs : ∀ i x,U i x ⊆ V i:=by
    intro i x y; simp only [V,U,zC,zF,true_and]; tauto
  have hUc : ∀ i x,(U i x).card + zD {y // sd y = i ∧ P (ε.symm x) y} = M0:=by
    intro i x
    have:=vG (hUs i x)
    rw [hUV] at this; rw [← hM i]; exact (add_comm _ _).trans this
  have hUm : ∀ x y,(y ∈ U false x ∨ y ∈ U true x) ↔ ¬ P (ε.symm x) y:=by
    intro x y
    simp only [U,zC,zF,true_and]
    cases sd y <;> simp
  obtain ⟨M',m1,m2,m3,m4,m5,m6⟩:=cross_complete (V false) (V true)
    (by
      rw [qH]; intro y h1 h2
      simp only [V,zC,zF,true_and] at h1 h2
      rw [h1] at h2; exact absurd h2 (by simp))
    (by intro y; simp only [V,zC,zF,true_and]; cases sd y <;> simp)
    (fun a b => L a b ∧ sd a ≠ sd b) (fun a b h => ⟨hL _ _ h.1,h.2.symm⟩)
    (by
      intro a b h
      have h2:=h.2
      simp only [V,zC,zF,true_and]
      revert h2; cases sd a <;> cases sd b <;> simp)
    z Bad hB s D l d c k (zH XX) q hd hs hD
    (by
      intro a ha a' ha' hne hb
      simp only [V,zC,zF,true_and] at ha ha'
      exact hl a a' hne (ha.trans ha'.symm) hb)
    (by
      intro a ha a' ha' hne hb
      simp only [V,zC,zF,true_and] at ha ha'
      exact hl a a' hne (ha.trans ha'.symm) hb)
    hk (by have:=hM false; simp only [V]; omega) hds (U false) (U true) (hUs _) (hUs _)
    (by intro x; have h1:=hUc false x; have h2:=hUc true x; have h3:=C6 (ε.symm x); simp only [P] at h1 h2; omega)
    (fun x => (hUV _ x).trans_le (C7 _ _)) (fun x => (hUV _ x).trans_le (C7 _ _))
    (by
      intro y
      have e0 : zD {x // y ∈ U false x ∨ y ∈ U true x} + zD {x : XX // P x y} = zH XX:=by
        have q1 : zD {x // y ∈ U false x ∨ y ∈ U true x} = zD {x : XX // ¬ P x y}:=by
          refine zY (wS ε.symm fun x => ?_)
          exact hUm x y
        rw [q1,nc',nc',add_comm,vO,zR]
      have e1 : zD {x : XX // P x y} = zD {x // Zz x y} + zD {x // C x y ≠ y}:=by
        exact card_split _ _ _ (fun x => Iff.rfl) (fun x h1 h2 => h2 (C5 x y h1))
      have e2 : zD {x // C x y ≠ y} = zD {b // L y b ∧ sd y = sd b}:=by
        refine zY (wH (fun x => ⟨C x.1 y,C2 x.1 y x.2⟩) ⟨?_,?_⟩)
        · rintro ⟨x,hx⟩ ⟨x',hx'⟩ h
          simp only [Subtype.mk.injEq] at h
          exact Subtype.ext (C4 x x' y h hx)
        · rintro ⟨b,hb1,hb2⟩
          obtain ⟨x,hx⟩:=C3 y b hb1 hb2
          exact ⟨⟨x,fun h => hL0 y (by rw [hx] at h; rw [h] at hb1; exact hb1)⟩,Subtype.ext hx⟩
      have e3 : zD {b // L y b} = zD {b // L y b ∧ sd y = sd b} + zD {b // L y b ∧ sd y ≠ sd b}:=by
        exact card_split _ _ _ (fun x => by tauto) (fun x h1 h2 => h2.2 h1.2)
      have e4:=C8 y
      omega)
  have mP : ∀ x y,P x y → M' (Sum.inl (ε x)) y = y:=by
    intro x y h
    have:=hUm (ε x) y
    rw [wI] at this
    exact m3 _ _ (fun h' => this.1 (Or.inl h') h) (fun h' => this.1 (Or.inr h') h)
  have mN : ∀ x y,¬ P x y → L y (M' (Sum.inl (ε x)) y) ∧ sd y ≠ sd (M' (Sum.inl (ε x)) y):=by
    intro x y h
    have:=hUm (ε x) y
    rw [wI] at this
    exact m2 _ _ (this.2 h)
  let R : XX ⊕ Fin q → Y → Y:=fun x y => match x with
    | Sum.inl x => if C x y ≠ y then C x y else M' (Sum.inl (ε x)) y
    | Sum.inr i => M' (Sum.inr i) y
  have rl1 : ∀ x y,C x y ≠ y → R (Sum.inl x) y = C x y:=fun x y h => by simp only [R]; rw [if_pos h]
  have rl2 : ∀ x y,C x y = y → R (Sum.inl x) y = M' (Sum.inl (ε x)) y:=fun x y h => by
    simp only [R]; rw [if_neg (not_not.2 h)]
  have rr : ∀ i y,R (Sum.inr i) y = M' (Sum.inr i) y:=fun i y => rfl
  have mv : ∀ x y,R x y ≠ y → (∃ x0,x = Sum.inl x0 ∧ C x0 y ≠ y ∧ R x y = C x0 y) ∨
      ((L y (R x y) ∧ sd y ≠ sd (R x y)) ∧ R x y = M' (Sum.map ε id x) y):=by
    rintro (x | i) y h
    · by_cases hc : C x y = y
      · right
        rw [rl2 x y hc] at h ⊢
        refine ⟨mN x y fun hp => h (mP x y hp),rfl⟩
      · left; exact ⟨x,rfl,hc,rl1 x y hc⟩
    · right; exact ⟨m4 i y,rfl⟩
  refine ⟨R,?_,?_,?_,?_,?_,?_⟩
  · rintro (x | i) y
    · by_cases hc : C x y = y
      · rw [rl2 x y hc]
        have hw : C x (M' (Sum.inl (ε x)) y) = M' (Sum.inl (ε x)) y:=by
          by_contra hcon
          have h1:=mP x _ (Or.inr hcon)
          rw [m1] at h1
          exact hcon (by rw [← h1]; exact hc)
        rw [rl2 _ _ hw,m1]
      · rw [rl1 x y hc,rl1 x (C x y) (by rw [C1]; exact fun h => hc h.symm),C1]
    · rw [rr,rr,m1]
  · intro x y h
    rcases mv x y h with ⟨x0,_,h1,h2⟩ | ⟨h1,_⟩
    · rw [h2]; exact (C2 _ _ h1).1
    · exact h1.1
  · intro a b h
    have hab : a ≠ b:=fun h' => hL0 a (by rw [← h'] at h; exact h)
    by_cases hs : sd a = sd b
    · obtain ⟨x,hx⟩:=C3 a b h hs
      exact ⟨Sum.inl x,by rw [rl1 x a (by rw [hx]; exact hab.symm),hx]⟩
    · obtain ⟨x,hx⟩:=m5 a b ⟨h,hs⟩
      rcases x with i | i
      · refine ⟨Sum.inl (ε.symm i),?_⟩
        have hc : C (ε.symm i) a = a:=by
          by_contra hcon
          have:=mP _ a (Or.inr hcon)
          rw [qW,hx] at this
          exact hab this.symm
        rw [rl2 _ _ hc,qW,hx]
      · exact ⟨Sum.inr i,hx⟩
  · intro x x' y h hne
    have hne' : R x' y ≠ y:=h ▸ hne
    rcases mv x y hne with ⟨x0,a1,a2,a3⟩ | ⟨a1,a2⟩ <;> rcases mv x' y hne' with ⟨x1,b1,b2,b3⟩ | ⟨b1,b2⟩
    · rw [a1,b1,C4 x0 x1 y (by rw [← a3,← b3,h]) a2]
    · exact absurd (by rw [← h,a3]; exact (C2 _ _ a2).2) b1.2
    · exact absurd (by rw [h,b3]; exact (C2 _ _ b2).2) a1.2
    · have:=m6 (Sum.map ε id x) (Sum.map ε id x') y (by rw [← a2,← b2]; exact h) (by rw [← a2]; exact hne)
      exact (Sum.map_injective.2 ⟨ε.injective,Function.injective_id⟩) this
  · intro x y
    constructor
    · intro h
      by_cases hc : C x y = y
      · rw [rl2 x y hc] at h
        by_contra hz
        have:=(mN x y (by simp only [P]; tauto)).1
        rw [h] at this; exact hL0 y this
      · rw [rl1 x y hc] at h; exact absurd h hc
    · intro h; rw [rl2 x y (C5 x y h)]; exact mP x y (Or.inl h)
  · intro i y h
    have:=(m4 i y).1
    rw [rr] at h
    rw [h] at this; exact hL0 y this
lemma sum_side {m : ℕ} (sd : Fin m → Bool) (R : Fin m → Fin m → Prop) (i : Bool) :
    zD {u : Fin m × Fin m // sd u.1 = i ∧ R u.1 u.2} =
      ∑ y ∈ zA.filter (fun y => sd y = i),zD {b // R y b}:=by
  classical
  rw [zO,zP,zZ,Fintype.sum_prod_type,qO]
  refine zJ rfl fun a _ => ?_
  by_cases h : sd a = i
  · simp only [h,true_and,if_true]
    rw [zO,zP,zZ]
  · simp [h]
lemma rem_count {m : ℕ} (sd : Fin m → Bool) (L : Fin m → Fin m → Prop) (hL : ∀ a b,L a b → L b a)
    (hL0 : ∀ a,¬ L a a) (M0 : ℕ) (hM : ∀ i,(zA.filter (fun y => sd y = i)).card = M0) (r : ℕ)
    (b : Fin m → ℕ) (hdeg : ∀ y,zD {b' // L y b'} + 2 * b y = r) {P : Type*} [Fintype P]
    (y1 y2 : P → Fin m) (hcount : ∀ y,zD {p // y1 p = y} + zD {p // y2 p = y} = 2 * b y)
    (want : P → Option Bool) (hw1 : ∀ p,sd (y1 p) = sd (y2 p) → want p = some (!(sd (y1 p))))
    (hw2 : ∀ p,sd (y1 p) ≠ sd (y2 p) → want p = none) (eb : P → Option (Fin m × Fin m))
    (e1 : ∀ p,want p = none → eb p = none)
    (e2 : ∀ p i,want p = some i → ∃ u,eb p = some u ∧ (L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ sd u.1 = i)
    (e3 : ∀ p q u v,q ≠ p → eb p = some u → eb q = some v → u ≠ v ∧ u ≠ (v.2,v.1)) :
    zD {u : Fin m × Fin m // u.1 < u.2 ∧ (L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ sd u.1 = false ∧
        ∀ p,eb p ≠ some u ∧ eb p ≠ some (u.2,u.1)} =
      zD {u : Fin m × Fin m // u.1 < u.2 ∧ (L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ sd u.1 = true ∧
        ∀ p,eb p ≠ some u ∧ eb p ≠ some (u.2,u.1)}:=by
  classical
  let Rm : Bool → ℕ:=fun i => zD {u : Fin m × Fin m // u.1 < u.2 ∧ (L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ sd u.1 = i ∧
        ∀ p,eb p ≠ some u ∧ eb p ≠ some (u.2,u.1)}
  let K : Bool → ℕ:=fun i => zD {u : Fin m × Fin m // sd u.1 = i ∧ (L u.1 u.2 ∧ sd u.1 ≠ sd u.2)}
  let Eo : Bool → ℕ:=fun i => zD {u : Fin m × Fin m // u.1 < u.2 ∧ (L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ sd u.1 = i}
  have k1 : K false = K true:=by
    refine zY (wS (kL _ _) ?_)
    rintro ⟨a,c⟩
    simp only [Equiv.prodComm_apply,Prod.swap_prod_mk]
    constructor
    · rintro ⟨h1,h2,h3⟩
      refine ⟨?_,hL _ _ h2,h3.symm⟩
      revert h1 h3; cases sd a <;> cases sd c <;> simp
    · rintro ⟨h1,h2,h3⟩
      refine ⟨?_,hL _ _ h2,h3.symm⟩
      revert h1 h3; cases sd a <;> cases sd c <;> simp
  have k2 : ∀ i,zD {u : Fin m × Fin m // sd u.1 = i ∧ L u.1 u.2} = K i + 2 * Eo i:=by
    intro i
    have s1 : zD {u : Fin m × Fin m // sd u.1 = i ∧ L u.1 u.2} = K i +
        zD {u : Fin m × Fin m // sd u.1 = i ∧ (L u.1 u.2 ∧ sd u.1 = sd u.2)} :=
      card_split _ _ _ (fun u => by tauto) (fun u h1 h2 => h1.2.2 h2.2.2)
    have s2 : zD {u : Fin m × Fin m // sd u.1 = i ∧ (L u.1 u.2 ∧ sd u.1 = sd u.2)} = Eo i +
        zD {u : Fin m × Fin m // u.2 < u.1 ∧ (L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ sd u.1 = i}:=by
      refine card_split _ _ _ (fun u => ?_) (fun u h1 h2 => absurd h1.1 (not_lt.2 h2.1.le))
      constructor
      · rintro ⟨h1,h2,h3⟩
        have hne : u.1 ≠ u.2:=fun h => hL0 u.2 (by rw [h] at h2; exact h2)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨h,⟨h2,h3⟩,h1⟩
        · exact Or.inr ⟨h,⟨h2,h3⟩,h1⟩
      · rintro (⟨_,h,h'⟩ | ⟨_,h,h'⟩) <;> exact ⟨h',h⟩
    have s3 : zD {u : Fin m × Fin m // u.2 < u.1 ∧ (L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ sd u.1 = i} = Eo i:=by
      refine zY (wS (kL _ _) ?_)
      rintro ⟨a,c⟩
      simp only [Equiv.prodComm_apply,Prod.swap_prod_mk]
      constructor
      · rintro ⟨h0,⟨h1,h2⟩,h3⟩; exact ⟨h0,⟨hL _ _ h1,h2.symm⟩,h2.symm.trans h3⟩
      · rintro ⟨h0,⟨h1,h2⟩,h3⟩; exact ⟨h0,⟨hL _ _ h1,h2.symm⟩,h2.symm.trans h3⟩
    omega
  have k3 : ∀ i,Eo i = Rm i + zD {p // want p = some i}:=by
    intro i
    have s1 : Eo i = Rm i + zD {u : Fin m × Fin m // (u.1 < u.2 ∧ (L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ sd u.1 = i) ∧
        ∃ p,eb p = some u ∨ eb p = some (u.2,u.1)}:=by
      refine card_split _ _ _ (fun u => ?_) (fun u h1 h2 => ?_)
      · by_cases h : ∃ p,eb p = some u ∨ eb p = some (u.2,u.1)
        · constructor
          · intro h'; exact Or.inr ⟨h',h⟩
          · rintro (⟨a,b,c,_⟩ | ⟨h',_⟩)
            · exact ⟨a,b,c⟩
            · exact h'
        · constructor
          · rintro ⟨a,b,c⟩; exact Or.inl ⟨a,b,c,fun p => ⟨fun h' => h ⟨p,Or.inl h'⟩,fun h' => h ⟨p,Or.inr h'⟩⟩⟩
          · rintro (⟨a,b,c,_⟩ | ⟨h',_⟩)
            · exact ⟨a,b,c⟩
            · exact h'
      · obtain ⟨p,h3 | h3⟩:=h2.2
        · exact (h1.2.2.2 p).1 h3
        · exact (h1.2.2.2 p).2 h3
    rw [s1]; congr 1; symm
    have e2' : ∀ p i,∃ u,want p = some i → (eb p = some u ∧ (L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ sd u.1 = i):=by
      intro p i
      by_cases h : want p = some i
      · obtain ⟨u,hu⟩:=e2 p i h; exact ⟨u,fun _ => hu⟩
      · exact ⟨(y1 p,y1 p),fun h' => absurd h' h⟩
    choose w w0 using e2'
    have w1:=fun p i h => (w0 p i h).1
    have w2:=fun p i h => (w0 p i h).2.1
    have w3:=fun p i h => (w0 p i h).2.2
    refine zY (wH (fun p : {p // want p = some i} =>
      if h : (w p.1 i).1 < (w p.1 i).2 then
        ⟨w p.1 i,⟨h,w2 p.1 i p.2,w3 p.1 i p.2⟩,p.1,Or.inl (w1 p.1 i p.2)⟩
      else ⟨((w p.1 i).2,(w p.1 i).1),⟨lt_of_le_of_ne (not_lt.1 h) (fun h' => hL0 (w p.1 i).1 (by
          have:=(w2 p.1 i p.2).1; have h'' : (w p.1 i).2 = (w p.1 i).1:=h'; rw [h''] at this; exact this)),⟨hL _ _ (w2 p.1 i p.2).1,(w2 p.1 i p.2).2.symm⟩,
            (w2 p.1 i p.2).2.symm.trans (w3 p.1 i p.2)⟩,p.1,Or.inr (w1 p.1 i p.2)⟩) ⟨?_,?_⟩)
    · rintro ⟨p,hp⟩ ⟨q,hq⟩ h
      by_contra hne
      have hne' : q ≠ p:=fun h' => hne (Subtype.ext h'.symm)
      obtain ⟨c1,c2⟩:=e3 p q _ _ hne' (w1 p i hp) (w1 q i hq)
      dsimp only at h
      split_ifs at h <;> simp only [Subtype.mk.injEq,Prod.mk.injEq] at h
      · exact c1 h
      · exact c2 h
      · exact c2 (by rw [← h])
      · exact c1 (Prod.ext h.2 h.1)
    · rintro ⟨u,⟨h1,h2,h3⟩,p,hp⟩
      have hwp : want p = some i:=by
        cases hh : want p with
        | none => rw [e1 p hh] at hp; simp at hp
        | some j =>
          have a1:=w1 p j hh
          have a3:=w3 p j hh
          rcases hp with hp | hp
          · rw [a1] at hp; rw [Option.some.inj hp] at a3; rw [← a3,h3]
          · rw [a1] at hp; rw [Option.some.inj hp] at a3; rw [← a3]; exact congrArg some (h2.2.symm.trans h3)
      refine ⟨⟨p,hwp⟩,?_⟩
      have a1:=w1 p i hwp
      rcases hp with hp | hp
      · have : w p i = u:=Option.some.inj (a1.symm.trans hp)
        simp only [this,dif_pos h1]
      · have : w p i = (u.2,u.1):=Option.some.inj (a1.symm.trans hp)
        simp only [this,dif_neg (not_lt.2 h1.le)]
  have k4 : ∀ i,∑ y ∈ zA.filter (fun y => sd y = i),2 * b y =
      zD {p // sd (y1 p) = i} + zD {p // sd (y2 p) = i}:=by
    intro i
    have aux : ∀ yy : P → Fin m,∑ y ∈ zA.filter (fun y => sd y = i),zD {p // yy p = y} =
        zD {p // sd (yy p) = i}:=by
      intro yy
      rw [zO,zP,Finset.card_eq_sum_card_fiberwise (f:=yy)
        (t:=zA.filter (fun y => sd y = i)) (by intro p hp; simpa using hp)]
      refine zJ rfl fun y hy => ?_
      rw [zO,zP,jG]
      congr 1; ext p
      simp only [zC,zF,true_and] at hy ⊢
      constructor
      · intro h; exact ⟨by rw [h]; exact hy,h⟩
      · exact fun h => h.2
    rw [← aux,← aux,← zW]
    exact zJ rfl fun y _ => (hcount y).symm
  have k5 : ∀ i,K i + 2 * Eo i + (zD {p // sd (y1 p) = i} + zD {p // sd (y2 p) = i}) = M0 * r:=by
    intro i
    rw [← k2,sum_side,← k4,← zW,zJ rfl (fun y _ => hdeg y),zN,hM]
    simp
  have k6 : zD {p // sd (y1 p) = false} + zD {p // sd (y2 p) = false} + 2 * zD {p // want p = some false} =
      zD {p // sd (y1 p) = true} + zD {p // sd (y2 p) = true} + 2 * zD {p // want p = some true}:=by
    simp only [zO,zP,zZ]
    simp only [zQ,← zW]
    refine zJ rfl fun p _ => ?_
    by_cases h : sd (y1 p) = sd (y2 p)
    · rw [hw1 p h,← h]; cases sd (y1 p) <;> simp
    · rw [hw2 p h]; revert h; cases sd (y1 p) <;> cases sd (y2 p) <;> simp
  have a1:=k5 false; have a2:=k5 true; have a3:=k3 false; have a4:=k3 true
  change Rm false = Rm true
  omega
lemma four_bal {Y : Type*} [DecidableEq Y] (sd : Y → Bool) (a a' b b' : Y) (h1 : a ≠ a') (h2 : b ≠ b')
    (h3 : sd a = sd a') (h4 : sd b = sd b') (h5 : sd a ≠ sd b) :
    ((({a,a'} : Finset Y) ∪ {b,b'}).filter (fun y => sd y = false)).card =
      ((({a,a'} : Finset Y) ∪ {b,b'}).filter (fun y => sd y = true)).card:=by
  have key : ∀ (i j : Bool) (a a' b b' : Y),i ≠ j → a ≠ a' → sd a = i → sd a' = i → sd b = j → sd b' = j →
      (({a,a'} : Finset Y) ∪ {b,b'}).filter (fun y => sd y = i) = {a,a'}:=by
    intro i j a a' b b' hij h1 q1 q2 q3 q4
    ext y
    simp only [zC,qJ,zK,zL]
    constructor
    · rintro ⟨(h | h) | (h | h),hy⟩
      · exact Or.inl h
      · exact Or.inr h
      · rw [h,q3] at hy; exact absurd hy.symm hij
      · rw [h,q4] at hy; exact absurd hy.symm hij
    · rintro (h | h)
      · exact ⟨Or.inl (Or.inl h),by rw [h]; exact q1⟩
      · exact ⟨Or.inl (Or.inr h),by rw [h]; exact q2⟩
  have hc : ∀ i j : Bool,i ≠ j → sd a = i → sd b = j →
      ((({a,a'} : Finset Y) ∪ {b,b'}).filter (fun y => sd y = i)).card = 2 ∧
      ((({a,a'} : Finset Y) ∪ {b,b'}).filter (fun y => sd y = j)).card = 2:=by
    intro i j hij q1 q2
    constructor
    · rw [key i j a a' b b' hij h1 q1 (h3 ▸ q1) q2 (h4 ▸ q2),qS h1]
    · rw [Finset.union_comm,key j i b b' a a' hij.symm h2 q2 (h4 ▸ q2) q1 (h3 ▸ q1),qS h2]
  cases ha : sd a <;> cases hb : sd b
  · exact absurd (ha.trans hb.symm) h5
  · have:=hc false true (by simp) ha hb; omega
  · have:=hc true false (by simp) ha hb; omega
  · exact absurd (ha.trans hb.symm) h5
set_option maxHeartbeats 1000000 in
lemma inner_stage {m : ℕ} {G W : Type*} [Fintype G] [DecidableEq G] [Fintype W] [DecidableEq W]
    (op : G → G → G) (op1 : ∀ a b,op a b = op b a) (op2 : ∀ a b,op a (op a b) = b)
    (op3 : ∀ a b,a ≠ b → op a b ≠ a) (sd : Fin m → Bool) (L : Fin m → Fin m → Prop)
    (hL : ∀ a b,L a b → L b a) (hL0 : ∀ a,¬ L a a) (M0 : ℕ)
    (hM : ∀ i,(zA.filter (fun y => sd y = i)).card = M0) (b : Fin m → ℕ) (Q Bm q : ℕ)
    (hQ : ∑ y,b y = 3 * Q) (hb : ∀ y,b y ≤ Q) (hb' : ∀ y,b y ≤ Bm)
    (hdeg : ∀ y,zD {b' // L y b'} + 2 * b y = zH G + zH W + q)
    (hsize : 81 * Q + 27 * Bm * zH G < zH G * zH G - zH G) (g E : ℕ)
    (hg : ∀ a,∀ T : Finset (Fin m),(∀ b ∈ T,L a b ∧ sd a = sd b) → T.card ≤ g)
    (hE : ∀ i,∃ T : Finset (Fin m × Fin m),(∀ u ∈ T,(L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ sd u.1 = i) ∧ E ≤ T.card)
    (hsize2 : 2 * ((2 * zH G) * g) + 2 * (Q * 3) + 4 * (zH G * g) < E) (Lw : ℕ) (hLw : 0 < Lw)
    (hW : 4 * g + Lw < zH W) (c : ℕ) (hc1 : zH G * 4 ≤ c) (hc2 : (M0 * g / Lw + 1) * 4 ≤ c)
    (z : ℕ) (Bad : Fin m → Fin m → Prop) (hB : ∀ a,∀ T : Finset (Fin m),(∀ x ∈ T,Bad a x) → T.card ≤ z)
    (s D l d k : ℕ) (hd : 0 < d)
    (hs : ∀ a,s ≤ zD {b // L a b ∧ sd a ≠ sd b}) (hD : ∀ a,zD {b // L a b ∧ sd a ≠ sd b} ≤ D)
    (hl : ∀ a a',a ≠ a' → sd a = sd a' → ¬ Bad a a' →
      zD {b // (L a b ∧ sd a ≠ sd b) ∧ (L a' b ∧ sd a' ≠ sd b)} ≤ l)
    (hk : D + z * D + k * l ≤ d^2) (hk1 : M0 + 1 ≤ 2 * k) (hds : d + c + (zH G + zH W) ≤ s) :
    ∃ (T : G → G → Prop) (tt : G → G → Fin m) (M : (G ⊕ W) ⊕ Fin q → Fin m → Fin m),
      (∀ a b,T a b → T b a) ∧ (∀ a b,T a b → T a (op a b)) ∧ (∀ a b,T a b → a ≠ b) ∧ (∀ a b,tt a b = tt b a) ∧
      (∀ x x' x'',T x x' → T x x'' → tt x x' = tt x x'' → x' = x'') ∧
      (∀ x y,M x (M x y) = y) ∧ (∀ x y,M x y ≠ y → L y (M x y)) ∧
      (∀ a b,L a b → ∃ x,M x a = b) ∧ (∀ x x' y,M x y = M x' y → M x y ≠ y → x = x') ∧
      (∀ x y,M (Sum.inl (Sum.inl x)) y = y ↔ ∃ x',T x x' ∧ tt x x' = y) ∧
      (∀ x y,M (Sum.inl (Sum.inr x)) y ≠ y) ∧ (∀ x y,M (Sum.inr x) y ≠ y):=by
  classical
  haveI : Nonempty (Fin m):=by
    obtain ⟨T,_,hT⟩:=hE false
    obtain ⟨u,_⟩:=qX.1 (show 0 < T.card by omega)
    exact ⟨u.1⟩
  obtain ⟨τ,τ1,τ2⟩:=demands b Q hQ hb
  obtain ⟨f,f1,f2,f3⟩:=T_stage op op1 op2 Q Bm τ (fun y => (τ2 y).trans_le (hb' y)) hsize
  obtain ⟨T,tt,t1,t2,t3,t4,t5,t6,t7⟩:=T_rel op op1 op2 op3 Q τ τ1 f f1 f2 f3
  obtain ⟨u1,u2⟩:=T_units op op1 op3 Q τ f f1 f2 f3
  obtain ⟨pt,hpt⟩ : ∃ pt : Fin Q × Fin 3 → G,pt = fun p => P3 op (f p.1) p.2:=⟨_,rfl⟩
  obtain ⟨y1,hy1⟩ : ∃ y1 : Fin Q × Fin 3 → Fin m,y1 = fun p => τ p.1 (p.2 + 1):=⟨_,rfl⟩
  obtain ⟨y2,hy2⟩ : ∃ y2 : Fin Q × Fin 3 → Fin m,y2 = fun p => τ p.1 (p.2 + 2):=⟨_,rfl⟩
  have fin3 : ∀ k k' : Fin 3,k ≠ k' ↔ (k' = k + 1 ∨ k' = k + 2):=by decide
  have y12 : ∀ p,y1 p ≠ y2 p:=by
    intro p h; rw [hy1,hy2] at h
    exact absurd (τ1 _ h) (by have : ∀ k : Fin 3,k + 1 ≠ k + 2:=by decide
                              exact this _)
  have ptd : ∀ p q,p ≠ q → pt p = pt q → y1 p ≠ y1 q ∧ y1 p ≠ y2 q ∧ y2 p ≠ y1 q ∧ y2 p ≠ y2 q:=by
    intro p q hne h
    rw [hpt] at h
    have:=u1 p q hne h
    rw [hy1,hy2]; exact ⟨this _ _,this _ _,this _ _,this _ _⟩
  have ptc : ∀ x,(zA.filter (fun p => pt p = x)).card ≤ zH G:=by rw [hpt]; exact u2
  have Zc : ∀ x y,(∃ x',T x x' ∧ tt x x' = y) ↔ ∃ p,pt p = x ∧ (y = y1 p ∨ y = y2 p):=by
    intro x y
    rw [t5,hpt,hy1,hy2]
    constructor
    · rintro ⟨j,k,k',h1,h2,h3⟩
      refine ⟨(j,k),h2,?_⟩
      rcases (fin3 k k').1 h1 with h | h
      · left; rw [← h3,h]
      · right; rw [← h3,h]
    · rintro ⟨⟨j,k⟩,h2,h | h⟩
      · exact ⟨j,k,k + 1,(fin3 _ _).2 (Or.inl rfl),h2,h.symm⟩
      · exact ⟨j,k,k + 2,(fin3 _ _).2 (Or.inr rfl),h2,h.symm⟩
  have hcnt : ∀ (i : Fin 3) y,zD {p : Fin Q × Fin 3 // τ p.1 (p.2 + i) = y} = b y:=by
    intro i y
    rw [← τ2 y,← zP,← zO]
    refine zY (wS (Equiv.prodCongr (Equiv.refl _) (vU i)) fun p => ?_)
    simp
  have hcount : ∀ y,zD {p // y1 p = y} + zD {p // y2 p = y} = 2 * b y:=by
    intro y; rw [hy1,hy2]; have h1:=hcnt 1 y; have h2:=hcnt 2 y
    change zD {p : Fin Q × Fin 3 // τ p.1 (p.2 + 1) = y} + zD {p : Fin Q × Fin 3 // τ p.1 (p.2 + 2) = y} = _
    omega
  obtain ⟨want,hwant⟩ : ∃ want : Fin Q × Fin 3 → Option Bool,want =
    fun p => if sd (y1 p) = sd (y2 p) then some (!(sd (y1 p))) else none:=⟨_,rfl⟩
  have hw1 : ∀ p,sd (y1 p) = sd (y2 p) → want p = some (!(sd (y1 p))):=by
    intro p h; rw [hwant]; exact if_pos h
  have hw2 : ∀ p,sd (y1 p) ≠ sd (y2 p) → want p = none:=by
    intro p h; rw [hwant]; exact if_neg h
  let Zs : Fin Q × Fin 3 → Finset (Fin m):=fun p =>
    (zA.filter (fun q => pt q = pt p)).biUnion (fun q => {y1 q,y2 q})
  let ε : Fin (Q * 3) ≃ Fin Q × Fin 3:=finProdFinEquiv.symm
  obtain ⟨e0,b1,b2,b3⟩:=balance_stage (fun a b => L a b ∧ sd a = sd b) (fun a b h => ⟨hL _ _ h.1,h.2.symm⟩) sd
    (Q * 3) g (2 * zH G) (zH G) E (fun i => pt (ε i)) (fun i => Zs (ε i)) (fun i => want (ε i)) hg
    (by
      intro p
      refine (qT _ _ 2 fun _ _ => wA).trans ?_
      have:=ptc (pt (ε p)); omega)
    (by
      intro p S hS
      refine le_trans (qK ε (fun q hq => ?_) (ε.injective.injOn)) (ptc (pt (ε p)))
      simpa using hS q hq)
    hE hsize2
  obtain ⟨eb,heb⟩ : ∃ eb : Fin Q × Fin 3 → Option (Fin m × Fin m),eb = fun p => e0 (ε.symm p):=⟨_,rfl⟩
  have e1 : ∀ p,want p = none → eb p = none:=by
    intro p h; rw [heb]; exact b1 _ (by simpa using h)
  have e2' : ∀ p i,want p = some i → ∃ u,eb p = some u ∧ (L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ sd u.1 = i ∧
      u.1 ∉ Zs p ∧ u.2 ∉ Zs p:=by
    intro p i h; rw [heb]
    obtain ⟨u,h1,h2,h3,h4,h5⟩:=b2 (ε.symm p) i (by simpa using h)
    simp only [qW] at h4 h5
    exact ⟨u,h1,h2,h3,h4,h5⟩
  have e3' : ∀ p q u v,q ≠ p → eb p = some u → eb q = some v → u ≠ v ∧ u ≠ (v.2,v.1) ∧
        (pt p = pt q → u.1 ≠ v.1 ∧ u.1 ≠ v.2 ∧ u.2 ≠ v.1 ∧ u.2 ≠ v.2):=by
    intro p q u v h h1 h2
    rw [heb] at h1 h2
    have:=b3 (ε.symm p) (ε.symm q) u v (fun h' => h (ε.symm.injective h')) h1 h2
    simpa only [qW] using this
  have hrem:=rem_count sd L hL hL0 M0 hM _ b hdeg y1 y2 hcount want hw1 hw2 eb e1
    (fun p i h => by obtain ⟨u,h1,h2,h3,_⟩:=e2' p i h; exact ⟨u,h1,h2,h3⟩)
    (fun p q u v h h1 h2 => ⟨(e3' p q u v h h1 h2).1,(e3' p q u v h h1 h2).2.1⟩)
  let R : Bool → Finset (Fin m × Fin m):=fun i => zA.filter (fun u =>
    u.1 < u.2 ∧ (L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ sd u.1 = i ∧ ∀ p,eb p ≠ some u ∧ eb p ≠ some (u.2,u.1))
  have hR : ∀ i u,u ∈ R i ↔ u.1 < u.2 ∧ (L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ sd u.1 = i ∧
      ∀ p,eb p ≠ some u ∧ eb p ≠ some (u.2,u.1):=by
    intro i u; simp only [R,zC,zF,true_and]
  obtain ⟨Q',hQ'⟩ : ∃ Q',Q' = (R false).card:=⟨_,rfl⟩
  have hRc : ∀ i,(R i).card = Q':=by
    intro i; rw [hQ']; cases i
    · rfl
    · simp only [zO,zP] at hrem
      exact hrem.symm
  let en : ∀ i,Fin Q' ≃ R i:=fun i => ((R i).equivFinOfCardEq (hRc i)).symm
  have hen : ∀ i j,(en i j).1 ∈ R i:=fun i j => (en i j).2
  have hQg : Q' ≤ M0 * g:=by
    have h1 : (R false).card ≤ g * ((R false).image Prod.fst).card:=by
      apply Finset.card_le_mul_card_image
      intro a _
      rw [← kJ (f:=Prod.snd)]
      · apply hg a
        intro x hx
        simp only [qG,zC] at hx
        obtain ⟨u,⟨hu,rfl⟩,rfl⟩:=hx
        exact ((hR _ _).1 hu).2.1
      · intro u hu v hv h
        simp only [qC,Set.mem_setOf_eq] at hu hv
        exact Prod.ext (hu.2.trans hv.2.symm) h
    have h2 : ((R false).image Prod.fst).card ≤ M0:=by
      rw [← hM false]; apply zM
      intro a ha
      obtain ⟨u,hu,rfl⟩:=qG.1 ha
      simpa using ((hR _ _).1 hu).2.2.1
    rw [hQ',mul_comm]; exact h1.trans (wD _ h2)
  let S : Fin Q' → Finset (Fin m):=fun j =>
    {(en false j).1.1,(en false j).1.2} ∪ {(en true j).1.1,(en true j).1.2}
  have hS4 : ∀ j,(S j).card ≤ 4:=fun j =>
    (zS _ _).trans (wQ wA wA)
  have hsde : ∀ i j,sd (en i j).1.1 = i ∧ sd (en i j).1.2 = i:=by
    intro i j
    have h:=(hR _ _).1 (hen i j)
    exact ⟨h.2.2.1,h.2.1.2.symm.trans h.2.2.1⟩
  have hSm : ∀ a j,a ∈ S j ↔ (a = (en (sd a) j).1.1 ∨ a = (en (sd a) j).1.2):=by
    intro a j
    have k1:=hsde false j; have k2:=hsde true j
    simp only [S,qJ,zK,zL]
    cases h : sd a
    · constructor
      · rintro ((h' | h') | (h' | h'))
        · exact Or.inl h'
        · exact Or.inr h'
        · rw [h',k2.1] at h; cases h
        · rw [h',k2.2] at h; cases h
      · exact fun h' => Or.inl h'
    · constructor
      · rintro ((h' | h') | (h' | h'))
        · rw [h',k1.1] at h; cases h
        · rw [h',k1.2] at h; cases h
        · exact Or.inl h'
        · exact Or.inr h'
      · exact fun h' => Or.inr h'
  obtain ⟨cw,cw1,cw2⟩:=pair_colour (W:=W) Q' g Lw hLw S hS4
    (by
      intro a
      let oth : Fin Q' → Fin m:=fun j => if (en (sd a) j).1.1 = a then (en (sd a) j).1.2 else (en (sd a) j).1.1
      rw [← kJ (f:=oth)]
      · apply hg a
        intro x hx
        simp only [qG,zC,zF,true_and] at hx
        obtain ⟨j,hj,rfl⟩:=hx
        have h:=(hR _ _).1 (hen (sd a) j)
        rcases (hSm a j).1 hj with h' | h'
        · simp only [oth]; rw [if_pos h'.symm]
          have:=h.2.1; rw [← h'] at this; exact this
        · have hlt:=h.1
          simp only [oth]; rw [if_neg (by intro h''; rw [← h',h''] at hlt; exact lt_irrefl _ hlt)]
          have:=h.2.1; rw [← h'] at this; exact ⟨hL _ _ this.1,this.2.symm⟩
      · intro i hi j hj hij
        simp only [qC,zF,true_and,Set.mem_setOf_eq] at hi hj
        have ci:=(hSm a i).1 hi
        have cj:=(hSm a j).1 hj
        have li:=((hR _ _).1 (hen (sd a) i)).1
        have lj:=((hR _ _).1 (hen (sd a) j)).1
        simp only [oth] at hij
        apply (en (sd a)).injective
        apply Subtype.ext
        rcases ci with ci | ci <;> rcases cj with cj | cj
        · rw [if_pos ci.symm,if_pos cj.symm] at hij; exact Prod.ext (ci.symm.trans cj) hij
        · rw [if_pos ci.symm,if_neg (by intro h; rw [← cj,h] at lj; exact lt_irrefl _ lj)] at hij
          rw [← ci] at li; rw [← cj] at lj; rw [hij] at li; exact absurd li (not_lt.2 lj.le)
        · rw [if_neg (by intro h; rw [← ci,h] at li; exact lt_irrefl _ li),if_pos cj.symm] at hij
          rw [← ci] at li; rw [← cj] at lj; rw [hij] at li; exact absurd li (not_lt.2 lj.le)
        · rw [if_neg (by intro h; rw [← ci,h] at li; exact lt_irrefl _ li),
            if_neg (by intro h; rw [← cj,h] at lj; exact lt_irrefl _ lj)] at hij
          exact Prod.ext hij (ci.symm.trans cj))
    hW
  let cu : (Fin Q × Fin 3) ⊕ Fin Q' → G ⊕ W:=Sum.map pt cw
  let De : (Fin Q × Fin 3) → Finset (Fin m):=fun p => match eb p with
    | none => ∅
    | some u => {u.1,u.2}
  let Du : (Fin Q × Fin 3) ⊕ Fin Q' → Finset (Fin m):=Sum.elim (fun p => {y1 p,y2 p} ∪ De p) S
  let ac : ((Fin Q × Fin 3) ⊕ Fin Q') × Bool → Prop:=fun j => match j with
    | (Sum.inl p,false) => ∃ u,eb p = some u
    | (Sum.inl _,true) => False
    | (Sum.inr _,_) => True
  let ed : ((Fin Q × Fin 3) ⊕ Fin Q') × Bool → Fin m × Fin m:=fun j => match j with
    | (Sum.inl p,_) => (eb p).getD (y1 p,y1 p)
    | (Sum.inr i,bb) => (en bb i).1
  have edp : ∀ p u,eb p = some u → ed (Sum.inl p,false) = u:=by
    intro p u h; simp only [ed,h,Option.getD_some]
  have Dep : ∀ p u,eb p = some u → De p = {u.1,u.2}:=by
    intro p u h; simp only [De,h]
  have Den : ∀ p,eb p = none → De p = ∅:=by
    intro p h; simp only [De,h]
  have ebw : ∀ p u,eb p = some u → (L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ want p = some (sd u.1) ∧ u.1 ∉ Zs p ∧ u.2 ∉ Zs p:=by
    intro p u h
    cases hh : want p with
    | none => rw [e1 p hh] at h; cases h
    | some i =>
      obtain ⟨u',h1,h2,h3,h4⟩:=e2' p i hh
      rw [h1] at h; obtain rfl:=Option.some.inj h
      exact ⟨h2,by rw [h3],h4⟩
  have edI : ∀ j,ac j → L (ed j).1 (ed j).2 ∧ sd (ed j).1 = sd (ed j).2:=by
    rintro ⟨p | i,bb⟩ hj
    · cases bb
      · obtain ⟨u,hu⟩:=hj; rw [edp p u hu]; exact (ebw p u hu).1
      · exact hj.elim
    · exact ((hR _ _).1 (hen bb i)).2.1
  have edne : ∀ j,ac j → (ed j).1 ≠ (ed j).2:=by
    intro j hj h; have:=(edI j hj).1; rw [h] at this; exact hL0 _ this
  have edD : ∀ j,ac j → (ed j).1 ∈ Du j.1 ∧ (ed j).2 ∈ Du j.1:=by
    rintro ⟨p | i,bb⟩ hj
    · cases bb
      · obtain ⟨u,hu⟩:=hj; rw [edp p u hu]; simp [Du,Dep p u hu]
      · exact hj.elim
    · cases bb <;> simp [Du,S,ed]
  have hZs : ∀ p q y,pt q = pt p → (y = y1 q ∨ y = y2 q) → y ∈ Zs p:=by
    intro p q y h h'
    simp only [Zs,zV,zC,zF,true_and,zK,zL]
    exact ⟨q,h,h'⟩
  have DeZ : ∀ p y,y ∈ De p → y ∉ Zs p:=by
    intro p y hy
    cases h : eb p with
    | none => rw [Den p h] at hy; simp at hy
    | some u =>
      rw [Dep p u h] at hy
      have:=(ebw p u h).2.2
      simp only [zK,zL] at hy
      rcases hy with hy | hy <;> rw [hy]
      · exact this.1
      · exact this.2
  have hDd : ∀ u v,u ≠ v → cu u = cu v → Disjoint (Du u) (Du v):=by
    rintro (p | i) (p' | i') hne h
    · have hne' : p ≠ p':=fun h => hne (by rw [h])
      have hp : pt p = pt p':=Sum.inl.inj h
      rw [qH]
      intro y hy hy'
      simp only [Du,Sum.elim_inl,qJ,zK,zL] at hy hy'
      obtain ⟨d1,d2,d3,d4⟩:=ptd p p' hne' hp
      rcases hy with hy | hy <;> rcases hy' with hy' | hy'
      · rcases hy with hy | hy <;> rcases hy' with hy' | hy' <;> rw [hy] at hy'
        · exact d1 hy'
        · exact d2 hy'
        · exact d3 hy'
        · exact d4 hy'
      · exact DeZ p' y hy' (hZs p' p y hp hy)
      · exact DeZ p y hy (hZs p p' y hp.symm hy')
      · cases h1 : eb p with
        | none => rw [Den p h1] at hy; simp at hy
        | some u =>
          cases h2 : eb p' with
          | none => rw [Den p' h2] at hy'; simp at hy'
          | some v =>
            rw [Dep p u h1] at hy; rw [Dep p' v h2] at hy'
            obtain ⟨g1,g2,g3,g4⟩:=(e3' p p' u v hne'.symm h1 h2).2.2 hp
            simp only [zK,zL] at hy hy'
            rcases hy with hy | hy <;> rcases hy' with hy' | hy' <;> rw [hy] at hy'
            · exact g1 hy'
            · exact g2 hy'
            · exact g3 hy'
            · exact g4 hy'
    · cases h
    · cases h
    · exact cw1 i i' (fun h => hne (by rw [h])) (Sum.inr.inj h)
  obtain ⟨C,c1,c2,c3⟩:=swap_family cu ac ed Du edne edD
    (by
      rintro (p | i) h1 h2
      · exact h2.elim
      · have k1:=hsde false i; have k2:=hsde true i
        have : ∀ a b,sd a = false → sd b = true → a ≠ b:=by
          intro a b h h' h''; rw [h'',h'] at h; cases h
        exact ⟨this _ _ k1.1 k2.1,this _ _ k1.1 k2.2,this _ _ k1.2 k2.1,this _ _ k1.2 k2.2⟩) hDd
  have cx : ∀ x y,C x y ≠ y → ∃ j,ac j ∧ cu j.1 = x ∧ (ed j = (y,C x y) ∨ ed j = (C x y,y)):=by
    intro x y h
    obtain ⟨j,h1,h2,h3⟩:=c3 x y h
    refine ⟨j,h1,h2,?_⟩
    have h4:=c2 j h1
    rw [h2] at h4
    rcases h3 with h3 | h3
    · left; rw [h3,h4.1]
    · right; rw [h3,h4.2]
  have uq : ∀ j j',ac j → ac j' → (ed j = ed j' ∨ ed j = ((ed j').2,(ed j').1)) → j = j':=by
    rintro ⟨p | i,bb⟩ ⟨p' | i',bb'⟩ hj hj' h
    · cases bb <;> cases bb'
      · obtain ⟨u,hu⟩:=hj; obtain ⟨v,hv⟩:=hj'
        rw [edp p u hu,edp p' v hv] at h
        by_contra hne
        have:=e3' p p' u v (fun h => hne (by rw [h])) hu hv
        rcases h with h | h
        · exact this.1 h
        · exact this.2.1 h
      · exact hj'.elim
      · exact hj.elim
      · exact hj.elim
    · cases bb
      · obtain ⟨u,hu⟩:=hj
        rw [edp p u hu] at h
        have:=((hR _ _).1 (hen bb' i')).2.2.2 p
        rcases h with h | h
        · exact absurd (hu.trans (congrArg some h)) this.1
        · exact absurd (hu.trans (congrArg some h)) this.2
      · exact hj.elim
    · cases bb'
      · obtain ⟨u,hu⟩:=hj'
        rw [edp p' u hu] at h
        have:=((hR _ _).1 (hen bb i)).2.2.2 p'
        have hh : ed (Sum.inr i,bb) = (en bb i).1:=rfl
        rw [hh] at h
        rcases h with h | h
        · exact absurd (hu.trans (congrArg some h.symm)) this.1
        · exact absurd (by rw [hu,h]) this.2
      · exact hj'.elim
    · have hh : ed (Sum.inr i,bb) = (en bb i).1:=rfl
      have hh' : ed (Sum.inr i',bb') = (en bb' i').1:=rfl
      rw [hh,hh'] at h
      have s1:=hsde bb i; have s2:=hsde bb' i'
      have l1:=((hR _ _).1 (hen bb i)).1
      have l2:=((hR _ _).1 (hen bb' i')).1
      rcases h with h | h
      · have : bb = bb':=by rw [← s1.1,← s2.1,h]
        subst this
        have:=(en bb).injective (Subtype.ext h)
        rw [this]
      · rw [h] at l1; exact absurd l1 (not_lt.2 l2.le)
  let Zz : G ⊕ W → Fin m → Prop:=fun x y => ∃ p,x = Sum.inl (pt p) ∧ (y = y1 p ∨ y = y2 p)
  have C5 : ∀ x y,Zz x y → C x y = y:=by
    rintro x y ⟨p,rfl,hy⟩
    by_contra h
    obtain ⟨⟨j,bb⟩,h1,h2,h3⟩:=c3 _ y h
    rcases j with p' | i
    · cases bb
      · obtain ⟨u,hu⟩:=h1
        rw [edp p' u hu] at h3
        have hp : pt p' = pt p:=Sum.inl.inj h2
        have hyD : y ∈ De p':=by
          rw [Dep p' u hu]; simpa using h3
        exact DeZ p' y hyD (hZs p' p y hp.symm hy)
      · exact h1.elim
    · cases h2
  have hP : ∀ x y,(Zz x y ∨ C x y ≠ y) ↔ ∃ u,cu u = x ∧ y ∈ Du u:=by
    intro x y
    constructor
    · rintro (⟨p,rfl,hy⟩ | h)
      · refine ⟨Sum.inl p,rfl,?_⟩
        simp only [Du,Sum.elim_inl,qJ,zK,zL]
        exact Or.inl hy
      · obtain ⟨j,h1,h2,h3⟩:=c3 x y h
        refine ⟨j.1,h2,?_⟩
        rcases h3 with h3 | h3 <;> rw [h3]
        · exact (edD j h1).1
        · exact (edD j h1).2
    · rintro ⟨u,rfl,hy⟩
      have mvd : ∀ j,ac j → j.1 = u → (y = (ed j).1 ∨ y = (ed j).2) → C (cu u) y ≠ y:=by
        rintro j hj rfl h h'
        have:=c2 j hj
        rcases h with h | h
        · rw [h,this.1] at h'; exact edne j hj h'.symm
        · rw [h,this.2] at h'; exact edne j hj h'
      rcases u with p | i
      · simp only [Du,Sum.elim_inl,qJ,zK,zL] at hy
        rcases hy with hy | hy
        · left; exact ⟨p,rfl,hy⟩
        · right
          cases h : eb p with
          | none => rw [Den p h] at hy; simp at hy
          | some v =>
            rw [Dep p v h] at hy
            refine mvd (Sum.inl p,false) ⟨v,h⟩ rfl ?_
            rw [edp p v h]; simpa using hy
      · right
        have:=(hSm y i).1 hy
        exact mvd (Sum.inr i,sd y) trivial rfl this
  have hbal : ∀ u,((Du u).filter (fun y => sd y = false)).card = ((Du u).filter (fun y => sd y = true)).card:=by
    rintro (p | i)
    · simp only [Du,Sum.elim_inl]
      by_cases h : sd (y1 p) = sd (y2 p)
      · obtain ⟨u,hu,h1,h2,_⟩:=e2' p _ (hw1 p h)
        rw [Dep p u hu]
        refine four_bal sd _ _ _ _ (y12 p) (fun h' => ?_) h h1.2 (by rw [h2]; cases sd (y1 p) <;> simp)
        have:=h1.1; rw [h'] at this; exact hL0 _ this
      · rw [Den p (e1 p (hw2 p h)),kE]
        revert h
        simp only [Finset.filter_insert,Finset.filter_singleton]
        cases sd (y1 p) <;> cases sd (y2 p) <;> simp
    · have h1:=hsde false i; have h2:=hsde true i
      have n1:=((hR _ _).1 (hen false i)).1.ne
      have n2:=((hR _ _).1 (hen true i)).1.ne
      exact four_bal sd _ _ _ _ n1 n2 (h1.1.trans h1.2.symm) (h2.1.trans h2.2.symm) (by rw [h1.1,h2.1]; simp)
  have hD4 : ∀ u,(Du u).card ≤ 4:=by
    rintro (p | i)
    · refine (zS _ _).trans (le_trans (wQ wA (?_ : (De p).card ≤ 2)) (by norm_num))
      cases h : eb p with
      | none => rw [Den p h]; simp
      | some u => rw [Dep p u h]; exact wA
    · exact hS4 i
  have hucount : ∀ x,(zA.filter (fun u => cu u = x)).card * 4 ≤ c:=by
    rintro (x | w)
    · refine le_trans (zT 4 ?_) hc1
      have hh : (zA.filter (fun u => cu u = Sum.inl x)) =
          (zA.filter (fun p => pt p = x)).map Function.Embedding.inl:=by
        ext u; rcases u with p | i <;> simp [cu]
      rw [hh,qM]; exact ptc x
    · refine le_trans (zT 4 ?_) hc2
      have hh : (zA.filter (fun u => cu u = Sum.inr w)) =
          (zA.filter (fun i => cw i = w)).map Function.Embedding.inr:=by
        ext u; rcases u with p | i <;> simp [cu]
      rw [hh,qM]
      exact (cw2 w).trans (jU (jZ hQg) 1)
  have hbc:=fun x => bal_count sd cu Du hDd hbal hD4 x c (hucount x) (fun y => Zz x y ∨ C x y ≠ y) (hP x)
  obtain ⟨M,m1,m2,m3,m4,m5,m6⟩:=cross_finish (XX:=G ⊕ W) sd L hL hL0 M0 hM z Bad hB s D l d c k q hd hs hD hl hk hk1
    (by rw [kP]; exact hds) C c1
    (by
      intro x y h
      obtain ⟨j,h1,_,h3⟩:=cx x y h
      have:=edI j h1
      rcases h3 with h3 | h3 <;> rw [h3] at this
      · exact this
      · exact ⟨hL _ _ this.1,this.2.symm⟩)
    (by
      have half : ∀ a b,L a b → sd a = sd b → a < b → ∃ x,C x a = b ∧ C x b = a:=by
        intro a b h h' hlt
        by_cases hp : ∃ p,eb p = some (a,b) ∨ eb p = some (b,a)
        · obtain ⟨p,hp | hp⟩:=hp
          · have:=c2 (Sum.inl p,false) ⟨_,hp⟩
            rw [edp p _ hp] at this; exact ⟨_,this⟩
          · have:=c2 (Sum.inl p,false) ⟨_,hp⟩
            rw [edp p _ hp] at this; exact ⟨_,this.2,this.1⟩
        · have hm : (a,b) ∈ R (sd a):=(hR _ _).2 ⟨hlt,⟨h,h'⟩,rfl,fun p => ⟨fun h => hp ⟨p,Or.inl h⟩,fun h => hp ⟨p,Or.inr h⟩⟩⟩
          have:=c2 (Sum.inr ((en (sd a)).symm ⟨(a,b),hm⟩),sd a) trivial
          have hh : ed (Sum.inr ((en (sd a)).symm ⟨(a,b),hm⟩),sd a) = (a,b):=by
            change (en (sd a) ((en (sd a)).symm ⟨(a,b),hm⟩)).1 = (a,b)
            rw [qW]
          rw [hh] at this; exact ⟨_,this⟩
      intro a b h h'
      rcases lt_trichotomy a b with hlt | heq | hlt
      · obtain ⟨x,hx⟩:=half a b h h' hlt; exact ⟨x,hx.1⟩
      · rw [heq] at h; exact absurd h (hL0 _)
      · obtain ⟨x,hx⟩:=half b a (hL _ _ h) h'.symm hlt; exact ⟨x,hx.2⟩)
    (by
      intro x x' y h hne
      obtain ⟨j,h1,h2,h3⟩:=cx x y hne
      obtain ⟨j',h1',h2',h3'⟩:=cx x' y (by rw [← h]; exact hne)
      rw [← h] at h3'
      have : j = j':=by
        apply uq j j' h1 h1'
        rcases h3 with h3 | h3 <;> rcases h3' with h3' | h3' <;> rw [h3,h3'] <;> simp
      rw [← h2,← h2',this])
    Zz C5
    (by
      intro x
      simp only [zO,zP]
      convert (hbc x).1)
    (by
      intro x i
      simp only [zO,zP]
      convert (hbc x).2 i)
    (by
      intro y
      rw [kP,← hdeg y,← hcount y]
      congr 1
      rw [← card_split (fun p => y1 p = y ∨ y2 p = y) _ _ (fun _ => Iff.rfl)
        (fun p h h' => y12 p (h.trans h'.symm))]
      symm
      refine zY (wH (fun p : {p // y1 p = y ∨ y2 p = y} =>
        (⟨Sum.inl (pt p.1),p.1,rfl,p.2.imp Eq.symm Eq.symm⟩ : {x // Zz x y})) ⟨?_,?_⟩)
      · rintro ⟨p,hp⟩ ⟨p',hp'⟩ h
        have h' : pt p = pt p':=Sum.inl.inj (congrArg Subtype.val h)
        by_contra hne
        obtain ⟨d1,d2,d3,d4⟩:=ptd p p' (fun h => hne (Subtype.ext h)) h'
        rcases hp with hp | hp <;> rcases hp' with hp' | hp'
        · exact d1 (hp.trans hp'.symm)
        · exact d2 (hp.trans hp'.symm)
        · exact d3 (hp.trans hp'.symm)
        · exact d4 (hp.trans hp'.symm)
      · rintro ⟨x,p,rfl,hp⟩
        exact ⟨⟨p,hp.imp Eq.symm Eq.symm⟩,rfl⟩)
  refine ⟨T,tt,M,t1,t2,t3,t4,t6,m1,m2,m3,m4,?_,?_,m6⟩
  · intro x y
    rw [m5,Zc]
    constructor
    · rintro ⟨p,h,hy⟩; exact ⟨p,(Sum.inl.inj h).symm,hy⟩
    · rintro ⟨p,h,hy⟩; exact ⟨p,by rw [h],hy⟩
  · intro x y h
    obtain ⟨p,h,_⟩:=(m5 _ _).1 h
    cases h
set_option maxHeartbeats 1000000 in
lemma extend {m : ℕ} (k w q w2 : ℕ) (hr : 3^k + w + q + w2 = 81 * 3^k) (A : Finset (Finset (Fin m))) (hA3 : ∀ B ∈ A,B.card = 3)
    (hA : ∀ B ∈ A,∀ D ∈ A,∀ a b,a ≠ b → a ∈ B → b ∈ B → a ∈ D → b ∈ D → B = D)
    (L : Fin m → Fin m → Prop) (hL : ∀ a b,L a b → L b a) (hL0 : ∀ a,¬ L a a)
    (P : Fin w2 → Fin m → Fin m) (P1 : ∀ x y,P x (P x y) = y) (P2 : ∀ x y,P x y ≠ y)
    (P3' : ∀ x x' y,P x y = P x' y → x = x')
    (hLP : ∀ a b,a ≠ b → ((¬ ∃ B ∈ A,a ∈ B ∧ b ∈ B) ↔ (L a b ∨ ∃ x,P x a = b)))
    (hLP2 : ∀ a x,¬ L a (P x a)) (sd : Fin m → Bool) (M0 : ℕ)
    (hM : ∀ i,(zA.filter (fun y => sd y = i)).card = M0) (b : Fin m → ℕ) (Q Bm : ℕ)
    (hQ : ∑ y,b y = 3 * Q) (hb : ∀ y,b y ≤ Q) (hb' : ∀ y,b y ≤ Bm)
    (hdeg : ∀ y,zD {b' // L y b'} + 2 * b y = 3^k + w + q)
    (hsize : 81 * Q + 27 * Bm * 3^k < 3^k * 3^k - 3^k) (g E : ℕ)
    (hg : ∀ a,∀ T : Finset (Fin m),(∀ b ∈ T,L a b ∧ sd a = sd b) → T.card ≤ g)
    (hE : ∀ i,∃ T : Finset (Fin m × Fin m),(∀ u ∈ T,(L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ sd u.1 = i) ∧ E ≤ T.card)
    (hsize2 : 2 * ((2 * 3^k) * g) + 2 * (Q * 3) + 4 * (3^k * g) < E) (Lw : ℕ) (hLw : 0 < Lw)
    (hW : 4 * g + Lw < w) (c : ℕ) (hc1 : 3^k * 4 ≤ c) (hc2 : (M0 * g / Lw + 1) * 4 ≤ c)
    (z : ℕ) (Bad : Fin m → Fin m → Prop) (hB : ∀ a,∀ T : Finset (Fin m),(∀ x ∈ T,Bad a x) → T.card ≤ z)
    (s D l d kk : ℕ) (hd : 0 < d)
    (hs : ∀ a,s ≤ zD {b // L a b ∧ sd a ≠ sd b}) (hD : ∀ a,zD {b // L a b ∧ sd a ≠ sd b} ≤ D)
    (hl : ∀ a a',a ≠ a' → sd a = sd a' → ¬ Bad a a' →
      zD {b // (L a b ∧ sd a ≠ sd b) ∧ (L a' b ∧ sd a' ≠ sd b)} ≤ l)
    (hk : D + z * D + kk * l ≤ d^2) (hk1 : M0 + 1 ≤ 2 * kk) (hds : d + c + (3^k + w) ≤ s) :
    ∃ F : Finset (Finset (Fin m ⊕ ((Fin 4 → ZMod 3) × (Fin k → ZMod 3)))),(∀ B ∈ F,B.card = 3) ∧
      (∀ a b,a ≠ b → ∃ B ∈ F,a ∈ B ∧ b ∈ B ∧ ∀ D ∈ F,a ∈ D → b ∈ D → D = B) ∧
      (∀ B : Finset (Fin m),B.map Function.Embedding.inl ∈ F ↔ B ∈ A):=by
  classical
  obtain ⟨op,o1,o2,o3,_⟩:=op3k k
  obtain ⟨oJ,j1,j2,j3,_⟩:=op3k 4
  have cG : zH (Fin k → ZMod 3) = 3^k:=by simp [ZMod.card]
  have cJ : zH (Fin 4 → ZMod 3) = 81:=by simp [ZMod.card]
  have cW : zH (Fin w) = w:=zX w
  have oJ0 : oJ 0 0 = 0:=by
    by_contra h; exact j3 0 (oJ 0 0) (Ne.symm h) (j2 0 0)
  obtain ⟨T,tt,M,t1,t2,t3,t4,t5,m1,m2,m3,m4,m5,m6,m7⟩ :=
    inner_stage (W:=Fin w) op o1 o2 o3 sd L hL hL0 M0 hM b Q Bm q hQ hb hb' (by rw [cG,cW]; exact hdeg)
      (by rw [cG]; exact hsize) g E hg hE (by rw [cG]; exact hsize2) Lw hLw (by rw [cW]; exact hW) c
      (by rw [cG]; exact hc1) hc2 z Bad hB s D l d kk hd hs hD hl hk hk1 (by rw [cG,cW]; exact hds)
  obtain ⟨θ,hθ,hθ0⟩ : ∃ θ : (Fin 4 → ZMod 3) × (Fin k → ZMod 3) → (((Fin k → ZMod 3) ⊕ Fin w) ⊕ Fin q) ⊕ Fin w2,
      Function.Bijective θ ∧ ∀ x,x.1 = 0 → θ x = Sum.inl (Sum.inl (Sum.inl x.2)):=by
    obtain ⟨e,he⟩:=Finset.exists_equiv_extend_of_card_eq
      (α:=(Fin 4 → ZMod 3) × (Fin k → ZMod 3)) (β:=(((Fin k → ZMod 3) ⊕ Fin w) ⊕ Fin q) ⊕ Fin w2) (t:=zA)
      (by simp only [kQ,zR,kP,zX,cG,cJ]; omega)
      (s:=zA.filter (fun x => x.1 = 0)) (f:=fun x => Sum.inl (Sum.inl (Sum.inl x.2)))
      (kV _) (by
        rintro ⟨x1,x2⟩ hx ⟨y1,y2⟩ hy h
        simp only [qC,zF,true_and,Set.mem_setOf_eq] at hx hy
        simp only [Sum.inl.injEq] at h
        rw [hx,hy,h])
    refine ⟨fun x => (e x).1,⟨fun x y h => e.injective (Subtype.ext h),fun y => ?_⟩,fun x hx => he x (by simpa using hx)⟩
    exact ⟨e.symm ⟨y,zF _⟩,by simp⟩
  have hθ1 : ∀ x g,θ x = Sum.inl (Sum.inl (Sum.inl g)) → x = (0,g):=by
    intro x g h; exact hθ.1 (h.trans (hθ0 (0,g) rfl).symm)
  refine embed A hA3 hA (fun x y => (oJ x.1 y.1,op x.2 y.2)) (fun x y => by simp only [j1 x.1,o1 x.2])
    (fun x y => by simp only [j2,o2]) ?_ (fun x y => x.1 = 0 ∧ y.1 = 0 ∧ T x.2 y.2) (fun x y h => ⟨h.2.1,h.1,t1 _ _ h.2.2⟩)
    (fun x y h => ⟨h.1,by simp only [h.1,h.2.1,oJ0],t2 _ _ h.2.2⟩)
    (fun x y h h' => t3 _ _ h.2.2 (by rw [h'])) (fun x y => tt x.2 y.2) (fun x y => t4 _ _)
    (fun x y => Sum.elim M P (θ x) y) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y hne h
    have h1:=congrArg Prod.fst h
    have h2:=congrArg Prod.snd h
    simp only at h1 h2
    by_cases hx : x.1 = y.1
    · exact o3 _ _ (fun h' => hne (Prod.ext hx h')) h2
    · exact j3 _ _ hx h1
  · intro x y
    rcases θ x with u | u
    · exact m1 u y
    · exact P1 u y
  · intro y y' hne
    rw [hLP y y' hne]
    constructor
    · rintro (h | ⟨x,hx⟩)
      · obtain ⟨u,hu⟩:=m3 _ _ h
        obtain ⟨x,hx⟩:=hθ.2 (Sum.inl u)
        exact ⟨x,by rw [hx]; exact hu⟩
      · obtain ⟨x',hx'⟩:=hθ.2 (Sum.inr x)
        exact ⟨x',by rw [hx']; exact hx⟩
    · rintro ⟨x,hx⟩
      rcases hu : θ x with u | u <;> rw [hu] at hx
      · left
        have hx' : M u y = y':=hx
        have:=m2 u y (by rw [hx']; exact hne.symm)
        rw [hx'] at this; exact this
      · right; exact ⟨u,hx⟩
  · intro x x' y h hne
    apply hθ.1
    rcases hu : θ x with u | u <;> rcases hv : θ x' with v | v <;> simp only [hu,hv,Sum.elim_inl,Sum.elim_inr] at h hne
    · rw [m4 u v y h hne]
    · have:=m2 u y hne; rw [h] at this; exact absurd this (hLP2 _ _)
    · have:=m2 v y (by rw [← h]; exact hne); rw [← h] at this; exact absurd this (hLP2 _ _)
    · rw [P3' u v y h]
  · intro x y h
    rcases hu : θ x with ((u | u) | u) | u <;> simp only [hu,Sum.elim_inl,Sum.elim_inr] at h
    · obtain ⟨x',h1,h2⟩:=(m5 _ _).1 h
      have:=hθ1 x u hu
      exact ⟨(0,x'),by rw [this]; exact ⟨rfl,rfl,h1⟩,by rw [this]; exact h2⟩
    · exact absurd h (m6 _ _)
    · exact absurd h (m7 _ _)
    · exact absurd h (P2 _ _)
  · intro x x' h
    simp only [hθ0 x h.1,Sum.elim_inl]
    exact (m5 _ _).2 ⟨x'.2,h.2.2,rfl⟩
  · intro x x' x'' h h' he
    exact Prod.ext (h.2.1.trans h'.2.1.symm) (t5 _ _ _ h.2.2 h'.2.2 he)
def Hr {M : ℕ} (S2 : Finset (ZMod M)) (u v : Bool × ZMod M) : Prop :=
  (u.1 = false ∧ v.1 = true ∧ v.2 - u.2 ∈ S2) ∨ (u.1 = true ∧ v.1 = false ∧ u.2 - v.2 ∈ S2)
lemma steiner_deg {m : ℕ} (A : Finset (Finset (Fin m))) (hA3 : ∀ B ∈ A,B.card = 3)
    (hA : ∀ B ∈ A,∀ D ∈ A,∀ a b,a ≠ b → a ∈ B → b ∈ B → a ∈ D → b ∈ D → B = D) :
    (∀ y,zD {b // y ≠ b ∧ ¬ ∃ B ∈ A,y ∈ B ∧ b ∈ B} + 2 * (A.filter (fun B => y ∈ B)).card + 1 = m) ∧
      ∑ y,(A.filter (fun B => y ∈ B)).card = 3 * A.card:=by
  classical
  constructor
  · intro y
    have h1 : zD {b : Fin m // y ≠ b ∧ ∃ B ∈ A,y ∈ B ∧ b ∈ B} = 2 * (A.filter (fun B => y ∈ B)).card:=by
      rw [zO,zP]
      have : (zA.filter (fun b => y ≠ b ∧ ∃ B ∈ A,y ∈ B ∧ b ∈ B)) =
          (A.filter (fun B => y ∈ B)).biUnion (fun B => B.erase y):=by
        ext b
        simp only [zC,zF,true_and,zV,qB]
        constructor
        · rintro ⟨h,B,h1,h2,h3⟩; exact ⟨B,⟨h1,h2⟩,h.symm,h3⟩
        · rintro ⟨B,⟨h1,h2⟩,h,h3⟩; exact ⟨h.symm,B,h1,h2,h3⟩
      rw [this,wU]
      · rw [zJ rfl (g:=fun _ => 2)]
        · simp [mul_comm]
        · intro B hB
          have hB':=zC.1 hB
          rw [qY hB'.2,hA3 B hB'.1]
      · intro B hB D hD hne
        have hB':=zC.1 hB
        have hD':=zC.1 hD
        rw [Function.onFun,qH]
        intro x hx hx'
        have hx1:=qB.1 hx
        have hx2:=qB.1 hx'
        exact hne (hA B hB'.1 D hD'.1 x y hx1.1 hx1.2 hB'.2 hx2.2 hD'.2)
    have h2:=card_split (fun b : Fin m => y ≠ b) (fun b => y ≠ b ∧ ¬ ∃ B ∈ A,y ∈ B ∧ b ∈ B)
      (fun b => y ≠ b ∧ ∃ B ∈ A,y ∈ B ∧ b ∈ B) (fun b => by tauto) (fun b h h' => h.2 h'.2)
    have h3:=card_split (fun b : Fin m => True) (fun b => y ≠ b) (fun b => y = b) (fun b => by tauto) (fun b h h' => h h')
    have h4 : zD {b : Fin m // y = b} = 1:=by simp
    have h5 : zD {b : Fin m // True} = m:=by simp
    omega
  · have:=jO (s:=(zA : Finset (Fin m))) (t:=A)
      (fun y B => y ∈ B)
    simp only [jP,jQ] at this
    rw [this,zJ rfl (g:=fun _ => 3)]
    · simp [mul_comm]
    · intro B hB
      rw [← hA3 B hB]; congr 1; ext x; simp
lemma Hdeg {M : ℕ} [NeZero M] (S2 : Finset (ZMod M)) (u : Bool × ZMod M) : zD {v // Hr S2 u v} = S2.card:=by
  classical
  obtain ⟨i,a⟩:=u
  have hcS : S2.card = zD {x // x ∈ S2}:=(zO.trans (jW S2)).symm
  rw [hcS]
  cases i
  · refine zY (wH (fun v => ⟨v.1.2 - a,by
      rcases v.2 with h | h
      · exact h.2.2
      · exact absurd h.1 (by simp)⟩) ⟨?_,?_⟩)
    · rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩ h
      simp only [Subtype.mk.injEq,sub_left_inj] at h
      simp only [Hr] at hx hy
      have h1 : i = true:=by rcases hx with h | h; exact h.2.1; exact absurd h.1 (by simp)
      have h2 : j = true:=by rcases hy with h | h; exact h.2.1; exact absurd h.1 (by simp)
      subst h1 h2 h; rfl
    · rintro ⟨d,hd⟩
      exact ⟨⟨(true,a + d),Or.inl ⟨rfl,rfl,by simpa using hd⟩⟩,by simp⟩
  · refine zY (wH (fun v => ⟨a - v.1.2,by
      rcases v.2 with h | h
      · exact absurd h.1 (by simp)
      · exact h.2.2⟩) ⟨?_,?_⟩)
    · rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩ h
      simp only [Subtype.mk.injEq,sub_right_inj] at h
      simp only [Hr] at hx hy
      have h1 : i = false:=by rcases hx with h | h; exact absurd h.1 (by simp); exact h.2.1
      have h2 : j = false:=by rcases hy with h | h; exact absurd h.1 (by simp); exact h.2.1
      subst h1 h2 h; rfl
    · rintro ⟨d,hd⟩
      exact ⟨⟨(false,a - d),Or.inr ⟨rfl,rfl,by simpa using hd⟩⟩,by simp⟩
lemma Hbad {M : ℕ} [NeZero M] (S2 : Finset (ZMod M)) (l0 z : ℕ)
    (hz : (((zA : Finset (ZMod M)).erase 0).filter (fun d => l0 < (zA.filter (fun x => x ∈ S2 ∧ x + d ∈ S2)).card)).card ≤ z)
    (u : Bool × ZMod M) (T : Finset (Bool × ZMod M))
    (hT : ∀ v ∈ T,u ≠ v ∧ u.1 = v.1 ∧ l0 < zD {x // Hr S2 u x ∧ Hr S2 v x}) : T.card ≤ z:=by
  classical
  obtain ⟨i,a⟩:=u
  refine le_trans (qK (fun v => if i = false then a - v.2 else v.2 - a) ?_ ?_) hz
  · intro v hv
    obtain ⟨h1,h2,h3⟩:=hT v hv
    obtain ⟨j,a'⟩:=v
    simp only at h2; subst h2
    have hne : a ≠ a':=fun h => h1 (by rw [h])
    simp only [qC,qB,zF,and_true,Set.mem_setOf_eq]
    refine ⟨?_,lt_of_lt_of_le h3 ?_⟩
    · cases i <;> simp [sub_eq_zero,hne,Ne.symm hne]
    · rw [← zP,← zO]
      cases i
      · refine kR (fun x => ⟨x.1.2 - a,?_⟩) ?_
        · obtain ⟨⟨j,x⟩,h,h'⟩:=x
          simp only [Hr] at h h'
          simp only [if_true]
          have e : x - a + (a - a') = x - a':=by ring
          rw [e]
          refine ⟨?_,?_⟩
          · rcases h with h | h; exact h.2.2; exact absurd h.1 (by simp)
          · rcases h' with h | h; exact h.2.2; exact absurd h.1 (by simp)
        · rintro ⟨⟨j,x⟩,h,h'⟩ ⟨⟨j',y⟩,h2,h2'⟩ he
          simp only [Subtype.mk.injEq,sub_left_inj] at he
          simp only [Hr] at h h2
          have h1 : j = true:=by rcases h with h | h; exact h.2.1; exact absurd h.1 (by simp)
          have h2 : j' = true:=by rcases h2 with h | h; exact h.2.1; exact absurd h.1 (by simp)
          subst h1 h2 he; rfl
      · refine kR (fun x => ⟨a - x.1.2,?_⟩) ?_
        · obtain ⟨⟨j,x⟩,h,h'⟩:=x
          simp only [Hr] at h h'
          simp only [Bool.true_eq_false,if_false]
          have e : a - x + (a' - a) = a' - x:=by ring
          rw [e]
          refine ⟨?_,?_⟩
          · rcases h with h | h; exact absurd h.1 (by simp); exact h.2.2
          · rcases h' with h | h; exact absurd h.1 (by simp); exact h.2.2
        · rintro ⟨⟨j,x⟩,h,h'⟩ ⟨⟨j',y⟩,h2,h2'⟩ he
          simp only [Subtype.mk.injEq,sub_right_inj] at he
          simp only [Hr] at h h2
          have h1 : j = false:=by rcases h with h | h; exact absurd h.1 (by simp); exact h.2.1
          have h2 : j' = false:=by rcases h2 with h | h; exact absurd h.1 (by simp); exact h.2.1
          subst h1 h2 he; rfl
  · intro v hv w hw h
    obtain ⟨_,h2,_⟩:=hT v hv
    obtain ⟨_,h2',_⟩:=hT w hw
    refine Prod.ext (h2.symm.trans h2') ?_
    cases i <;> simpa using h
lemma coreP_Hr {M : ℕ} (S2 : Finset (ZMod M)) (h0 : (0 : ZMod M) ∉ S2) (c : ZMod M) (u : Bool × ZMod M) :
    ¬ Hr S2 u (coreP c u):=by
  obtain ⟨i,a⟩:=u
  unfold coreP Hr
  by_cases h : c - a = a
  · simp [h,h0]
  · simp only [h,if_false]; cases i <;> simp
set_option maxHeartbeats 1000000 in
lemma extend_all {m M k : ℕ} [NeZero M] (φ : Bool × ZMod M ≃ Fin m) (A : Finset (Finset (Fin m))) (hA3 : ∀ B ∈ A,B.card = 3)
    (hA : ∀ B ∈ A,∀ D ∈ A,∀ a b,a ≠ b → a ∈ B → b ∈ B → a ∈ D → b ∈ D → B = D)
    (S1 S2 : Finset (ZMod M)) (h0 : (0 : ZMod M) ∉ S2)
    (hc1 : ∀ c ∈ S1,∀ u,¬ ∃ B ∈ A,φ u ∈ B ∧ φ (coreP c u) ∈ B)
    (hc2 : ∀ u v,Hr S2 u v → ¬ ∃ B ∈ A,φ u ∈ B ∧ φ v ∈ B) (g0 : ℕ)
    (hrest : ∀ u,∀ T : Finset (Bool × ZMod M),(∀ v ∈ T,u ≠ v ∧ (¬ ∃ B ∈ A,φ u ∈ B ∧ φ v ∈ B) ∧
      (∀ c ∈ S1,coreP c u ≠ v) ∧ ¬ Hr S2 u v) → T.card ≤ g0) (l0 t : ℕ) (ht : t = 3^k)
    (hz : (((zA : Finset (ZMod M)).erase 0).filter (fun d => l0 < (zA.filter (fun x => x ∈ S2 ∧ x + d ∈ S2)).card)).card ≤ g0)
    (hM3 : M % 3 ≠ 1) (n1 : S1.card + S2.card + 3 * g0 ≤ 81 * t) (n2 : 81 * t ≤ S1.card + S2.card + 6 * g0)
    (n3 : 1 ≤ g0) (n4 : 1000 * (M * g0) ≤ t * t) (n5 : 1000 * g0 ≤ t) (n6 : 100 * t ≤ M)
    (n7 : 40 * t ≤ S2.card) (n8 : S2.card ≤ 41 * t) (n9 : M * l0 ≤ 1900 * (t * t)) :
    ∃ F : Finset (Finset (Fin m ⊕ ((Fin 4 → ZMod 3) × (Fin k → ZMod 3)))),(∀ B ∈ F,B.card = 3) ∧
      (∀ a b,a ≠ b → ∃ B ∈ F,a ∈ B ∧ b ∈ B ∧ ∀ D ∈ F,a ∈ D → b ∈ D → D = B) ∧
      (∀ B : Finset (Fin m),B.map Function.Embedding.inl ∈ F ↔ B ∈ A):=by
  classical
  have hm : m = 2 * M:=by
    have:=Fintype.card_congr φ
    simp only [kQ,Fintype.card_bool,ZMod.card,zX] at this
    exact this.symm
  obtain ⟨Sd,hSd,hSdc⟩:=jV (s:=S1) (n:=100 * g0) (by omega)
  obtain ⟨w2,hw2⟩ : ∃ w2,w2 = (S1 \ Sd).card:=⟨_,rfl⟩
  have hw2' : w2 + 100 * g0 = S1.card:=by
    rw [hw2,← hSdc]; exact vG hSd
  let cc : Fin w2 ≃ (S1 \ Sd : Finset (ZMod M)):=((S1 \ Sd).equivFinOfCardEq hw2.symm).symm
  let P : Fin w2 → Fin m → Fin m:=fun x a => φ (coreP (cc x).1 (φ.symm a))
  have ccS : ∀ x,(cc x).1 ∈ S1 ∧ (cc x).1 ∉ Sd:=fun x => qE.1 (cc x).2
  let sd : Fin m → Bool:=fun a => (φ.symm a).1
  let unc : Fin m → Fin m → Prop:=fun a b => ¬ ∃ B ∈ A,a ∈ B ∧ b ∈ B
  let L : Fin m → Fin m → Prop:=fun a b => a ≠ b ∧ unc a b ∧ ∀ x,P x a ≠ b
  have uncs : ∀ a b,unc a b → unc b a:=fun a b h ⟨B,h1,h2,h3⟩ => h ⟨B,h1,h3,h2⟩
  have P1 : ∀ x y,P x (P x y) = y:=by
    intro x y; simp only [P,wI,(coreP_spec _ _).1,qW]
  have P2 : ∀ x y,P x y ≠ y:=by
    intro x y h
    have h':=congrArg φ.symm h
    simp only [P,wI] at h'
    exact (coreP_spec _ _).2.1 h'
  have P3 : ∀ x x' y,P x y = P x' y → x = x':=by
    intro x x' y h
    exact cc.injective (Subtype.ext ((coreP_spec _ _).2.2 _ (φ.injective h)))
  have Punc : ∀ x a,unc a (P x a):=by
    intro x a
    have:=hc1 _ (ccS x).1 (φ.symm a)
    rw [qW] at this; exact this
  have hL : ∀ a b,L a b → L b a:=by
    rintro a b ⟨h1,h2,h3⟩
    exact ⟨h1.symm,uncs _ _ h2,fun x h => h3 x (by rw [← h,P1])⟩
  have LH : ∀ u v,Hr S2 u v → L (φ u) (φ v):=by
    intro u v h
    refine ⟨fun h' => ?_,hc2 u v h,fun x h' => ?_⟩
    · rw [φ.injective h'] at h
      unfold Hr at h; rcases h with h | h <;> rw [h.1] at h <;> simp at h
    · simp only [P,wI] at h'
      rw [← φ.injective h'] at h; exact coreP_Hr S2 h0 _ _ h
  have LC : ∀ c ∈ Sd,∀ u,L (φ u) (φ (coreP c u)):=by
    intro c hc u
    refine ⟨fun h' => (coreP_spec c u).2.1 (φ.injective h').symm,hc1 c (hSd hc) u,fun x h' => ?_⟩
    simp only [P,wI] at h'
    have:=(coreP_spec _ _).2.2 _ (φ.injective h')
    exact (ccS x).2 (by rw [this]; exact hc)
  have hnH : ∀ a,∀ T : Finset (Fin m),(∀ b ∈ T,L a b ∧ ¬ Hr S2 (φ.symm a) (φ.symm b)) → T.card ≤ 101 * g0:=by
    intro a T hT
    have h1 : T.map φ.symm.toEmbedding ⊆ Sd.image (fun c => coreP c (φ.symm a)) ∪
        (T.map φ.symm.toEmbedding).filter (fun v => ∀ c ∈ S1,coreP c (φ.symm a) ≠ v):=by
      intro v hv
      by_cases h : ∀ c ∈ S1,coreP c (φ.symm a) ≠ v
      · exact qF _ (zC.2 ⟨hv,h⟩)
      · push Not at h
        obtain ⟨c,hc,rfl⟩:=h
        obtain ⟨b,hb,hbv⟩:=qI.1 hv
        have hbv' : φ.symm b = coreP c (φ.symm a):=hbv
        by_cases hcd : c ∈ Sd
        · exact zU _ (Finset.mem_image_of_mem _ hcd)
        · exfalso
          apply (hT b hb).1.2.2 (cc.symm ⟨c,qE.2 ⟨hc,hcd⟩⟩)
          simp only [P,qW]
          rw [← hbv',qW]
    have h2:=zM h1
    rw [qM] at h2
    have h3:=zS (Sd.image (fun c => coreP c (φ.symm a)))
      ((T.map φ.symm.toEmbedding).filter (fun v => ∀ c ∈ S1,coreP c (φ.symm a) ≠ v))
    have h4 : (Sd.image (fun c => coreP c (φ.symm a))).card ≤ 100 * g0:=hSdc ▸ wR
    have h5:=hrest (φ.symm a) ((T.map φ.symm.toEmbedding).filter (fun v => ∀ c ∈ S1,coreP c (φ.symm a) ≠ v)) (by
      intro v hv
      obtain ⟨hv1,hv2⟩:=zC.1 hv
      obtain ⟨b,hb,rfl⟩:=qI.1 hv1
      obtain ⟨⟨k1,k2,_⟩,k4⟩:=hT b hb
      refine ⟨fun h => k1 (φ.symm.injective h),?_,hv2,k4⟩
      have e1 : φ (φ.symm a) = a:=φ.apply_symm_apply a
      have e2 : φ (φ.symm.toEmbedding b) = b:=φ.apply_symm_apply b
      rw [e1,e2]; exact k2)
    omega
  have Hd : ∀ a,zD {b // Hr S2 (φ.symm a) (φ.symm b)} = S2.card:=by
    intro a; rw [← Hdeg S2 (φ.symm a)]
    exact zY (wS φ.symm fun b => Iff.rfl)
  have Hsd : ∀ a b,Hr S2 (φ.symm a) (φ.symm b) → sd a ≠ sd b:=by
    intro a b h
    unfold Hr at h
    simp only [sd]
    rcases h with h | h <;> rw [h.1,h.2.1] <;> simp
  have LH' : ∀ a b,Hr S2 (φ.symm a) (φ.symm b) → L a b:=by
    intro a b h; have:=LH _ _ h; simpa using this
  have cardle : ∀ (p : Fin m → Prop) (n : ℕ),(∀ T : Finset (Fin m),(∀ b ∈ T,p b) → T.card ≤ n) → zD {b // p b} ≤ n:=by
    intro p n h
    rw [zO,zP]
    exact h _ (fun b hb => (zC.1 hb).2)
  have mono : ∀ (p q : Fin m → Prop),(∀ b,p b → q b) → zD {b // p b} ≤ zD {b // q b}:=by
    intro p q h
    exact kR (fun x => ⟨x.1,h _ x.2⟩) (by
      intro x y h
      have:=congrArg Subtype.val h
      exact Subtype.ext this)
  have splitle : ∀ (p q r : Fin m → Prop),(∀ b,p b → q b ∨ r b) → zD {b // p b} ≤ zD {b // q b} + zD {b // r b}:=by
    intro p q r h
    simp only [zO,zP]
    refine (zM (t:=zA.filter q ∪ zA.filter r) ?_).trans (zS _ _)
    intro b hb; simpa using h b (by simpa using hb)
  have nH' : ∀ a,zD {b // L a b ∧ ¬ Hr S2 (φ.symm a) (φ.symm b)} ≤ 101 * g0:=fun a => cardle _ _ (hnH a)
  have dL1 : ∀ a,zD {b // L a b} ≤ S2.card + 101 * g0:=by
    intro a
    have:=splitle (L a) (fun b => Hr S2 (φ.symm a) (φ.symm b)) (fun b => L a b ∧ ¬ Hr S2 (φ.symm a) (φ.symm b)) (fun b h => by tauto)
    rw [Hd] at this; exact this.trans (vB (nH' a) _)
  have dL2 : ∀ a,S2.card + 100 * g0 ≤ zD {b // L a b}:=by
    intro a
    have e1:=mono (fun b => Hr S2 (φ.symm a) (φ.symm b) ∨ ∃ c ∈ Sd,coreP c (φ.symm a) = φ.symm b) (L a) (by
      rintro b (h | ⟨c,hc,h⟩)
      · exact LH' a b h
      · have:=LC c hc (φ.symm a); rw [h] at this; simpa using this)
    have e2:=card_split (fun b => Hr S2 (φ.symm a) (φ.symm b) ∨ ∃ c ∈ Sd,coreP c (φ.symm a) = φ.symm b) _ _ (fun _ => Iff.rfl)
      (by rintro b h ⟨c,hc,h'⟩; rw [← h'] at h; exact coreP_Hr S2 h0 _ _ h)
    have e3 : zD {b // ∃ c ∈ Sd,coreP c (φ.symm a) = φ.symm b} = 100 * g0:=by
      rw [← hSdc,zO,zP]
      rw [← vS Sd (f:=fun c => φ (coreP c (φ.symm a))) (fun c c' h => (coreP_spec _ _).2.2 _ (φ.injective h))]
      congr 1; ext b
      simp only [zC,zF,true_and,qG,Equiv.apply_eq_iff_eq_symm_apply]
    rw [Hd] at e2; omega
  obtain ⟨sg1,sg2⟩:=steiner_deg A hA3 hA
  have du : ∀ y,zD {b // y ≠ b ∧ unc y b} = zD {b // L y b} + w2:=by
    intro y
    have e1:=card_split (fun b => y ≠ b ∧ unc y b) (L y) (fun b => ∃ x,P x y = b)
      (by
        intro b
        constructor
        · rintro ⟨h1,h2⟩
          by_cases h : ∃ x,P x y = b
          · exact Or.inr h
          · exact Or.inl ⟨h1,h2,fun x hx => h ⟨x,hx⟩⟩
        · rintro (h | ⟨x,rfl⟩)
          · exact ⟨h.1,h.2.1⟩
          · exact ⟨(P2 x y).symm,Punc x y⟩)
      (by rintro b h ⟨x,hx⟩; exact h.2.2 x hx)
    have e2 : zD {b // ∃ x,P x y = b} = w2:=by
      have:=zY (Equiv.ofInjective (fun x => P x y) (fun x x' h => P3 x x' y h))
      rw [zO,zX] at this
      exact this.symm
    omega
  have hodd : t % 2 = 1:=by rw [ht,Nat.pow_mod]; simp
  obtain ⟨b,hbd⟩ : ∃ b : Fin m → ℕ,b = fun y => (81 * t - (zD {b // L y b} + w2)) / 2:=⟨_,rfl⟩
  have hb2 : ∀ y,zD {b // L y b} + w2 + 2 * b y = 81 * t:=by
    intro y
    have e1:=sg1 y
    have e2:=du y
    simp only [unc] at e2
    have e3:=dL1 y
    rw [hbd]; dsimp only
    omega
  have hblo : ∀ y,g0 ≤ b y:=by intro y; have:=hb2 y; have:=dL1 y; omega
  have hbhi : ∀ y,b y ≤ 3 * g0:=by intro y; have:=hb2 y; have:=dL2 y; omega
  have hsum : ∃ Q,∑ y,b y = 3 * Q:=by
    have e1 : ∀ y,2 * b y + m = 81 * t + 1 + 2 * (A.filter (fun B => y ∈ B)).card:=by
      intro y
      have e1:=sg1 y
      have e2:=du y
      simp only [unc] at e2
      have e3:=hb2 y
      omega
    have e2 : 2 * ∑ y,b y + m * m = m * (81 * t + 1) + 2 * (3 * A.card):=by
      rw [← sg2,zQ,zQ]
      have:=zJ (rfl : (zA : Finset (Fin m)) = zA) (fun y _ => e1 y)
      simp only [zW,zN,zR,zX,smul_eq_mul] at this
      rw [kM]; omega
    have e3 : 3 ∣ ∑ y,b y:=by
      have e4 : (∑ y,b y) + 2 * (M * M) = M * (81 * t + 1) + 3 * A.card:=by
        have e2 : 2 * ∑ y,b y + 2 * M * (2 * M) = 2 * M * (81 * t + 1) + 2 * (3 * A.card):=by
          rw [← hm]; exact e2
        have a1 : 2 * M * (2 * M) = 4 * (M * M):=by ring
        have a2 : 2 * M * (81 * t + 1) = 2 * (M * (81 * t + 1)):=by ring
        rw [a1,a2] at e2; omega
      have e5 : M * (81 * t + 1) = 3 * (27 * (M * t)) + M:=by ring
      rw [e5] at e4
      have e6 : (M * M) % 3 = ((M % 3) * (M % 3)) % 3:=Nat.mul_mod _ _ _
      have e7 : M % 3 = 0 ∨ M % 3 = 2:=by omega
      rcases e7 with e7 | e7 <;> rw [e7] at e6 <;> omega
    exact e3
  obtain ⟨Q,hQ⟩:=hsum
  have hQ1 : Q ≤ 2 * (M * g0):=by
    have : ∑ y,b y ≤ ∑ y : Fin m,3 * g0:=zG fun y _ => hbhi y
    rw [hQ] at this
    simp only [zN,zR,zX,smul_eq_mul] at this
    rw [hm] at this
    have a1 : 2 * M * (3 * g0) = 3 * (2 * (M * g0)):=by ring
    omega
  have hQ2 : 3 * g0 ≤ Q:=by
    have : ∑ y : Fin m,g0 ≤ ∑ y,b y:=zG fun y _ => hblo y
    rw [hQ] at this
    simp only [zN,zR,zX,smul_eq_mul] at this
    rw [hm] at this
    have a1 : 9 * g0 ≤ 2 * M * g0:=zT _ (by omega)
    omega
  have hM0 : ∀ i,(zA.filter (fun y => sd y = i)).card = M:=by
    intro i
    have h1 : (zA.filter (fun y => sd y = i)).card = (zA : Finset (ZMod M)).card:=by
      refine Finset.card_bij' (fun y _ => (φ.symm y).2) (fun a _ => φ (i,a)) (fun _ _ => zF _)
        (fun a _ => by simp [sd]) (fun y hy => ?_) (fun a _ => by simp)
      have h2 : (φ.symm y).1 = i:=(zC.1 hy).2
      rw [← h2]; simp
    rw [h1,zR,ZMod.card]
  have hEE : ∀ i,∃ T : Finset (Fin m × Fin m),(∀ u ∈ T,(L u.1 u.2 ∧ sd u.1 = sd u.2) ∧ sd u.1 = i) ∧ 100 * g0 * M - M ≤ T.card:=by
    intro i
    let W:=(Sd ×ˢ (zA : Finset (ZMod M))).filter (fun p => ¬ (p.1 - p.2 = p.2))
    refine ⟨W.image (fun p => (φ (i,p.2),φ (i,p.1 - p.2))),?_,?_⟩
    · intro u hu
      obtain ⟨⟨c,a⟩,hp,rfl⟩:=qG.1 hu
      obtain ⟨hp1,hp2⟩:=zC.1 hp
      have hc:=(Finset.mem_product.1 hp1).1
      have:=LC c hc (i,a)
      have e : coreP c (i,a) = (i,c - a):=by unfold coreP; exact if_neg hp2
      rw [e] at this
      exact ⟨⟨this,by simp [sd]⟩,by simp [sd]⟩
    · rw [vS _ (by
        rintro ⟨c,a⟩ ⟨c',a'⟩ h
        simp only [Prod.mk.injEq,EmbeddingLike.apply_eq_iff_eq,true_and] at h
        obtain ⟨h1,h2⟩:=h
        subst h1
        rw [sub_left_inj] at h2; rw [h2])]
      have e1:=vO (s:=Sd ×ˢ (zA : Finset (ZMod M))) (fun p => p.1 - p.2 = p.2)
      rw [kS,hSdc,zR,ZMod.card] at e1
      have e2 : ((Sd ×ˢ (zA : Finset (ZMod M))).filter (fun p => p.1 - p.2 = p.2)).card ≤ M:=by
        refine le_trans (qK (t:=(zA : Finset (ZMod M))) Prod.snd (fun _ _ => by simp) ?_)
          (by rw [zR,ZMod.card])
        rintro ⟨c,a⟩ h ⟨c',a'⟩ h' he
        have h1:=(zC.1 h).2
        have h2:=(zC.1 h').2
        simp only at he h1 h2
        subst he
        rw [sub_eq_iff_eq_add] at h1 h2; rw [h1,h2]
      simp only [W]; omega
  have ht1 : 1000 ≤ t:=by omega
  have p1 : 1000 * t ≤ t * t:=zT _ ht1
  have p2 : 1000 * (g0 * t) ≤ t * t:=by rw [← mul_assoc]; exact zT _ n5
  have p3 : 100 * (t * g0) ≤ M * g0:=by rw [← mul_assoc]; exact zT _ n6
  have p4 : M ≤ M * g0:=Nat.le_mul_of_pos_right _ n3
  have p5 : 1000 * (g0 * g0) ≤ t * g0:=by rw [← mul_assoc]; exact zT _ n5
  have p6 : 100 * (t * l0) ≤ M * l0:=by rw [← mul_assoc]; exact zT _ n6
  have p7 : 1000 * l0 ≤ t * l0:=zT _ ht1
  have hq : t + t + (79 * t - w2) + w2 = 81 * t:=by omega
  refine extend k t (79 * t - w2) w2 (by rw [← ht]; exact hq) A hA3 hA L hL (fun a h => h.1 rfl) P P1 P2 P3
    ?_ (fun a x h => h.2.2 x rfl) sd M hM0 b Q (3 * g0) hQ (fun y => (hbhi y).trans hQ2) hbhi
    (by intro y; rw [← ht]; have:=hb2 y; omega)
    (by
      rw [← ht]
      have : 27 * (3 * g0) * t = 81 * (g0 * t):=by ring
      omega) (101 * g0) (100 * g0 * M - M)
    (by
      intro a T hT
      exact hnH a T fun b hb => ⟨(hT b hb).1,fun h => Hsd a b h (hT b hb).2⟩)
    hEE
    (by
      rw [← ht]
      have a1 : 2 * t * (101 * g0) = 202 * (t * g0):=by ring
      have a2 : t * (101 * g0) = 101 * (t * g0):=by ring
      have a3 : 100 * g0 * M = 100 * (M * g0):=by ring
      rw [a1,a2,a3]; omega) (t / 2) (by omega) (by omega) (4 * t) (by rw [← ht]; omega)
    (by
      have : M * (101 * g0) / (t / 2) < t - 1:=by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have a1 : M * (101 * g0) = 101 * (M * g0):=by ring
        have a2 : (t - 1) * (t / 2) = t * (t / 2) - t / 2:=by rw [Nat.sub_mul,one_mul]
        have a3 : t * t ≤ 2 * (t * (t / 2)) + t:=by
          have : t * t = t * (2 * (t / 2) + 1):=by congr 1; omega
          rw [this]; apply le_of_eq; ring
        rw [a1,a2]; omega
      omega) g0
    (fun a a' => a ≠ a' ∧ sd a = sd a' ∧ l0 < zD {b // Hr S2 (φ.symm a) (φ.symm b) ∧ Hr S2 (φ.symm a') (φ.symm b)})
    (by
      intro a T hT
      rw [← qM φ.symm.toEmbedding]
      apply Hbad S2 l0 g0 hz (φ.symm a)
      intro v hv
      obtain ⟨b,hb,rfl⟩:=qI.1 hv
      obtain ⟨h1,h2,h3⟩:=hT b hb
      refine ⟨fun h => h1 (φ.symm.injective h),h2,lt_of_lt_of_eq h3 ?_⟩
      exact zY (wS φ.symm fun b => Iff.rfl))
    S2.card (S2.card + 101 * g0) (l0 + 202 * g0) (34 * t) (M / 2 + 1) (by omega)
    (by
      intro a; rw [← Hd a]; exact mono _ _ fun b h => ⟨LH' a b h,Hsd a b h⟩)
    (by intro a; exact (mono _ _ fun b h => h.1).trans (dL1 a))
    (by
      intro a a' h1 h2 h3
      have h4 : zD {b // Hr S2 (φ.symm a) (φ.symm b) ∧ Hr S2 (φ.symm a') (φ.symm b)} ≤ l0:=by
        by_contra h; exact h3 ⟨h1,h2,not_le.1 h⟩
      have e1:=splitle (fun b => (L a b ∧ sd a ≠ sd b) ∧ L a' b ∧ sd a' ≠ sd b)
        (fun b => Hr S2 (φ.symm a) (φ.symm b) ∧ Hr S2 (φ.symm a') (φ.symm b))
        (fun b => (L a b ∧ ¬ Hr S2 (φ.symm a) (φ.symm b)) ∨ (L a' b ∧ ¬ Hr S2 (φ.symm a') (φ.symm b))) (fun b h => by tauto)
      have e2:=splitle (fun b => (L a b ∧ ¬ Hr S2 (φ.symm a) (φ.symm b)) ∨ (L a' b ∧ ¬ Hr S2 (φ.symm a') (φ.symm b))) _ _ (fun b h => h)
      have e3:=nH' a
      have e4:=nH' a'
      omega)
    (by
      have a1 : (34 * t)^2 = 1156 * (t * t):=by ring
      have a2 : g0 * (S2.card + 101 * g0) ≤ g0 * (41 * t + 101 * g0):=wD _ (by omega)
      have a3 : g0 * (41 * t + 101 * g0) = 41 * (g0 * t) + 101 * (g0 * g0):=by ring
      have a4 : 2 * ((M / 2 + 1) * (l0 + 202 * g0)) ≤ (M + 2) * (l0 + 202 * g0):=by
        rw [← mul_assoc]; exact zT _ (by omega)
      have a5 : (M + 2) * (l0 + 202 * g0) = M * l0 + 202 * (M * g0) + 2 * l0 + 404 * g0:=by ring
      have a6 : t * g0 = g0 * t:=mul_comm _ _
      rw [a1]; omega)
    (by omega) (by rw [← ht]; omega)
  intro a b' hab
  constructor
  · intro h
    by_cases hx : ∃ x,P x a = b'
    · exact Or.inr hx
    · exact Or.inl ⟨hab,h,fun x h => hx ⟨x,h⟩⟩
  · rintro (h | ⟨x,rfl⟩)
    · exact h.2.1
    · exact Punc x a
lemma coreP_ideal {M : ℕ} (S1 : Finset (ZMod M)) (u w : Bool × ZMod M) (h : u.2 ≠ w.2) :
    (∃ c ∈ S1,coreP c u = w) ↔ (u.1 = w.1 ∧ u.2 + w.2 ∈ S1):=by
  obtain ⟨i,a⟩:=u
  obtain ⟨j,x⟩:=w
  simp only at h
  constructor
  · rintro ⟨c,hc,h1⟩
    unfold coreP at h1
    by_cases h2 : c - a = a
    · simp only [h2,if_true,Prod.mk.injEq] at h1; exact absurd h1.2 h
    · simp only [h2,if_false,Prod.mk.injEq] at h1
      refine ⟨h1.1,?_⟩
      have : a + x = c:=by rw [← h1.2]; ring
      simp only [this]; exact hc
  · rintro ⟨h1,h2⟩
    simp only at h1 h2
    refine ⟨a + x,h2,?_⟩
    unfold coreP
    have e : a + x - a = x:=by ring
    simp only [e,if_neg (Ne.symm h),h1]
set_option maxHeartbeats 2000000 in
lemma ideal_codeg {M : ℕ} [NeZero M] (S1 S2 Bs : Finset (ZMod M)) (hBs : ∀ d ∈ Bs,-d ∈ Bs) (μ θ : ℝ)
    (q1 : ∀ d,d ≠ 0 → d ∉ Bs → |((zA.filter (fun x => x ∈ S1 ∧ x + d ∈ S1)).card : ℝ) - μ| ≤ θ)
    (q2 : ∀ d,d ≠ 0 → d ∉ Bs → |((zA.filter (fun x => x ∈ S2 ∧ x + d ∈ S2)).card : ℝ) - μ| ≤ θ)
    (q3 : ∀ d,d ∉ Bs → |((zA.filter (fun x => x ∈ S1 ∧ d - x ∈ S2)).card : ℝ) - μ| ≤ θ)
    (q4 : ∀ d,d ∉ Bs → |((zA.filter (fun x => x ∈ S1 ∧ x + d ∈ S2)).card : ℝ) - μ| ≤ θ)
    (u v : Bool × ZMod M) (huv : u ≠ v) (hn : ¬ ((u.1 = v.1 ∧ u.2 - v.2 ∈ Bs) ∨ (u.1 ≠ v.1 ∧ u.2 + v.2 ∈ Bs))) :
    |(zD {w : Bool × ZMod M // ((u.1 = w.1 ∧ u.2 + w.2 ∈ S1) ∨ Hr S2 u w) ∧ ((v.1 = w.1 ∧ v.2 + w.2 ∈ S1) ∨ Hr S2 v w)} : ℝ) - 2 * μ| ≤ 2 * θ:=by
  classical
  have key : ∀ (i : Bool) (p : Bool × ZMod M → Prop) (q : ZMod M → Prop) [DecidablePred q] (e : ZMod M ≃ ZMod M),
      (∀ x,p (i,x) ↔ q (e x)) → zD {w : Bool × ZMod M // w.1 = i ∧ p w} = (zA.filter q).card:=by
    intro i p q _ e h
    rw [← zP,← zO]
    refine zY (wH (fun w => ⟨e w.1.2,by
      obtain ⟨⟨j,x⟩,h1,h2⟩:=w
      simp only at h1; subst h1; exact (h x).1 h2⟩) ⟨?_,?_⟩)
    · rintro ⟨⟨j,x⟩,h1,h2⟩ ⟨⟨j',x'⟩,h1',h2'⟩ h3
      simp only at h1 h1'
      simp only [Subtype.mk.injEq,EmbeddingLike.apply_eq_iff_eq] at h3
      subst h1 h1' h3; rfl
    · rintro ⟨y,hy⟩
      exact ⟨⟨(i,e.symm y),rfl,(h _).2 (by simpa using hy)⟩,by simp⟩
  have two : ∀ (p : Bool × ZMod M → Prop),(zD {w // p w} : ℝ) =
      zD {w : Bool × ZMod M // w.1 = false ∧ p w} + zD {w : Bool × ZMod M // w.1 = true ∧ p w}:=by
    intro p
    rw [card_split p (fun w => w.1 = false ∧ p w) (fun w => w.1 = true ∧ p w)
      (fun w => by cases w.1 <;> simp) (fun w h h' => by rw [h.1] at h'; exact absurd h'.1 (by simp))]
    push_cast; rfl
  have fin : ∀ x y : ℝ,|x - μ| ≤ θ → |y - μ| ≤ θ → |x + y - 2 * μ| ≤ 2 * θ:=by
    intro x y hx hy
    rw [abs_le] at *; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  rw [two]
  have neg : ∀ d,d ∉ Bs → -d ∉ Bs:=fun d h h' => h (by simpa using hBs _ h')
  obtain ⟨i,a⟩:=u
  obtain ⟨j,b⟩:=v
  simp only [ne_eq,Prod.mk.injEq,not_and] at huv
  simp only [not_or,not_and] at hn
  cases i <;> cases j
  · have hab:=huv rfl
    have hd:=hn.1 rfl
    rw [key false _ (fun x => x ∈ S1 ∧ x + (b - a) ∈ S1) (wT a) (fun x => by
        have e : a + x + (b - a) = b + x:=by ring
        simp [Hr,e]),
      key true _ (fun x => x ∈ S2 ∧ x + (a - b) ∈ S2) (Equiv.subRight a) (fun x => by
        have e : x - a + (a - b) = x - b:=by ring
        simp [Hr,e])]
    have h1 : b - a ∉ Bs:=by have:=neg _ hd; rwa [neg_sub] at this
    have r1:=q1 (b - a) (sub_ne_zero.2 (Ne.symm hab)) h1
    have r2:=q2 (a - b) (sub_ne_zero.2 hab) hd
    exact fin _ _ r1 r2
  · have hd:=hn.2 (by simp)
    rw [key false _ (fun x => x ∈ S1 ∧ (a + b) - x ∈ S2) (wT a) (fun x => by
        have e : a + b - (a + x) = b - x:=by ring
        simp [Hr,e]),
      key true _ (fun x => x ∈ S1 ∧ x + -(a + b) ∈ S2) (wT b) (fun x => by
        have e : b + x + -(a + b) = x - a:=by ring
        simp only [kT,e]
        simp [Hr,and_comm])]
    have r1:=q3 (a + b) hd
    have r2:=q4 (-(a + b)) (neg _ hd)
    exact fin _ _ r1 r2
  · have hd:=hn.2 (by simp)
    rw [key false _ (fun x => x ∈ S1 ∧ (a + b) - x ∈ S2) (wT b) (fun x => by
        have e : a + b - (b + x) = a - x:=by ring
        simp only [kT,e]
        simp [Hr,and_comm]),
      key true _ (fun x => x ∈ S1 ∧ x + -(a + b) ∈ S2) (wT a) (fun x => by
        have e : a + x + -(a + b) = x - b:=by ring
        simp only [kT,e]
        simp [Hr])]
    have r1:=q3 (a + b) hd
    have r2:=q4 (-(a + b)) (neg _ hd)
    exact fin _ _ r1 r2
  · have hab:=huv rfl
    have hd:=hn.1 rfl
    rw [key false _ (fun x => x ∈ S2 ∧ x + (b - a) ∈ S2) (Equiv.subLeft a) (fun x => by
        have e : a - x + (b - a) = b - x:=by ring
        simp [Hr,e]),
      key true _ (fun x => x ∈ S1 ∧ x + (b - a) ∈ S1) (wT a) (fun x => by
        have e : a + x + (b - a) = b + x:=by ring
        simp [Hr,e])]
    have h1:=neg _ hd
    rw [neg_sub] at h1
    have r1:=q2 (b - a) (sub_ne_zero.2 (Ne.symm hab)) h1
    have r2:=q1 (b - a) (sub_ne_zero.2 (Ne.symm hab)) h1
    exact fin _ _ r1 r2
set_option maxHeartbeats 1000000 in
lemma typ_A0 {m M : ℕ} [NeZero M] (φ : Bool × ZMod M ≃ Fin m) (S1 S2 Bs : Finset (ZMod M)) (h0 : (0 : ZMod M) ∉ S2)
    (hBs : ∀ d ∈ Bs,-d ∈ Bs) (μ θ : ℝ)
    (q1 : ∀ d,d ≠ 0 → d ∉ Bs → |((zA.filter (fun x => x ∈ S1 ∧ x + d ∈ S1)).card : ℝ) - μ| ≤ θ)
    (q2 : ∀ d,d ≠ 0 → d ∉ Bs → |((zA.filter (fun x => x ∈ S2 ∧ x + d ∈ S2)).card : ℝ) - μ| ≤ θ)
    (q3 : ∀ d,d ∉ Bs → |((zA.filter (fun x => x ∈ S1 ∧ d - x ∈ S2)).card : ℝ) - μ| ≤ θ)
    (q4 : ∀ d,d ∉ Bs → |((zA.filter (fun x => x ∈ S1 ∧ x + d ∈ S2)).card : ℝ) - μ| ≤ θ) :
    ∃ A0 : System m,(∀ B ∈ A0,B.card = 2) ∧
      (∀ c ∈ S1,∀ u,{φ u,φ (coreP c u)} ∈ A0) ∧ (∀ u v,Hr S2 u v → {φ u,φ v} ∈ A0) ∧
      (∀ u,∀ T : Finset (Bool × ZMod M),(∀ v ∈ T,u ≠ v ∧ {φ u,φ v} ∈ A0 ∧ (∀ c ∈ S1,coreP c u ≠ v) ∧ ¬ Hr S2 u v) →
        T.card ≤ 2 * Bs.card) ∧
      (∀ v,|((cn A0 {v}).card : ℝ) - (m - 1 - (S1.card + S2.card))| ≤ 2 * Bs.card) ∧
      (∀ v w,v ≠ w → (∀ B ∈ A0,¬ (v ∈ B ∧ w ∈ B)) →
        |((cn A0 {v,w}).card : ℝ) - (m - 2 - 2 * (S1.card + S2.card) + 2 * μ)| ≤ 2 * θ + 4 + 8 * Bs.card):=by
  classical
  let G1 : Bool × ZMod M → Bool × ZMod M → Prop:=fun u v => (∃ c ∈ S1,coreP c u = v) ∨ Hr S2 u v
  let Bd : Bool × ZMod M → Bool × ZMod M → Prop:=fun u v => (u.1 = v.1 ∧ u.2 - v.2 ∈ Bs) ∨ (u.1 ≠ v.1 ∧ u.2 + v.2 ∈ Bs)
  let G0 : Bool × ZMod M → Bool × ZMod M → Prop:=fun u v => u ≠ v ∧ (G1 u v ∨ Bd u v)
  have Hs : ∀ u v,Hr S2 u v → Hr S2 v u:=by
    rintro u v (h | h)
    · exact Or.inr ⟨h.2.1,h.1,h.2.2⟩
    · exact Or.inl ⟨h.2.1,h.1,h.2.2⟩
  have G1s : ∀ u v,G1 u v → G1 v u:=by
    rintro u v (⟨c,hc,rfl⟩ | h)
    · exact Or.inl ⟨c,hc,(coreP_spec c u).1⟩
    · exact Or.inr (Hs _ _ h)
  have G1n : ∀ u v,G1 u v → u ≠ v:=by
    rintro u v (⟨c,hc,rfl⟩ | h) h'
    · exact (coreP_spec c u).2.1 h'.symm
    · rw [h'] at h; unfold Hr at h; rcases h with h | h <;> rw [h.1] at h <;> simp at h
  have G0s : ∀ u v,G0 u v → G0 v u:=by
    rintro u v ⟨h,h1 | h1 | h1⟩
    · exact ⟨h.symm,Or.inl (G1s _ _ h1)⟩
    · refine ⟨h.symm,Or.inr (Or.inl ⟨h1.1.symm,?_⟩)⟩
      have:=hBs _ h1.2; rwa [neg_sub] at this
    · exact ⟨h.symm,Or.inr (Or.inr ⟨h1.1.symm,by rw [add_comm]; exact h1.2⟩)⟩
  let A0 : System m:=(zA.filter (fun p : (Bool × ZMod M) × (Bool × ZMod M) => G0 p.1 p.2)).image (fun p => {φ p.1,φ p.2})
  have mA : ∀ B,B ∈ A0 ↔ ∃ u v,G0 u v ∧ {φ u,φ v} = B:=by
    intro B; simp only [A0,qG,zC,zF,true_and,Prod.exists]
  have cov : ∀ u v,u ≠ v → ((∃ B ∈ A0,φ u ∈ B ∧ φ v ∈ B) ↔ G0 u v):=by
    intro u v huv
    constructor
    · rintro ⟨B,hB,h1,h2⟩
      obtain ⟨x,y,hxy,rfl⟩:=(mA B).1 hB
      simp only [zK,zL,EmbeddingLike.apply_eq_iff_eq] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl huv
      · exact hxy
      · exact G0s _ _ hxy
      · exact absurd rfl huv
    · intro h; exact ⟨{φ u,φ v},(mA _).2 ⟨u,v,h,rfl⟩,by simp,by simp⟩
  have cov' : ∀ u v,{φ u,φ v} ∈ A0 → u ≠ v → G0 u v:=fun u v h h' => (cov u v h').1 ⟨_,h,by simp,by simp⟩
  have BdT : ∀ u,∀ T : Finset (Bool × ZMod M),(∀ v ∈ T,Bd u v) → T.card ≤ 2 * Bs.card:=by
    intro u T hT
    have : (2 * Bs.card) = ((zA : Finset Bool) ×ˢ Bs).card:=by simp [kS]
    rw [this]
    refine qK (fun v => (v.1,if u.1 = v.1 then u.2 - v.2 else u.2 + v.2)) ?_ ?_
    · intro v hv
      rcases hT v hv with h | h
      · simp only [if_pos h.1]; simpa using h.2
      · simp only [if_neg h.1]; simpa using h.2
    · rintro ⟨i,x⟩ hv ⟨j,y⟩ hw h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1,h2⟩:=h
      subst h1
      split_ifs at h2
      · rw [sub_right_inj.1 h2]
      · rw [add_left_cancel h2]
  let N : Bool × ZMod M → Finset (Bool × ZMod M):=fun u => zA.filter (G0 u)
  let N1 : Bool × ZMod M → Finset (Bool × ZMod M):=fun u => zA.filter (G1 u)
  have N1c : ∀ u,(N1 u).card = S1.card + S2.card:=by
    intro u
    have e1:=card_split (G1 u) _ _ (fun _ => Iff.rfl) (by
      rintro v ⟨c,hc,rfl⟩ h
      obtain ⟨i,a⟩:=u
      unfold coreP Hr at h
      by_cases h' : c - a = a
      · simp [h',h0] at h
      · simp only [h',if_false] at h; cases i <;> simp at h)
    rw [Hdeg] at e1
    have e2 : zD {v // ∃ c ∈ S1,coreP c u = v} = S1.card:=by
      rw [zO,zP,
        ← vS S1 (f:=fun c => coreP c u) (fun c c' h => (coreP_spec _ _).2.2 _ h)]
      congr 1; ext b; simp
    rw [e2,zO,zP] at e1
    exact e1
  have N1N : ∀ u,N1 u ⊆ N u:=by
    intro u v h
    have:=(zC.1 h).2
    exact zC.2 ⟨zF _,G1n _ _ this,Or.inl this⟩
  have NN1 : ∀ u,(N u \ N1 u).card ≤ 2 * Bs.card:=by
    intro u; apply BdT u
    intro v hv
    simp only [N,N1,qE,zC,zF,true_and] at hv
    rcases hv.1.2 with h | h
    · exact absurd h hv.2
    · exact h
  have Nc : ∀ u,S1.card + S2.card ≤ (N u).card ∧ (N u).card ≤ S1.card + S2.card + 2 * Bs.card:=by
    intro u
    have:=vG (N1N u)
    have h2:=NN1 u; have h3:=N1c u; omega
  have hmc : zH (Bool × ZMod M) = m:=by
    rw [Fintype.card_congr φ,zX]
  have cnv : ∀ v w,v ∈ cn A0 {w} ↔ ¬ (φ.symm v ∈ insert (φ.symm w) (N (φ.symm w))):=by
    intro v w
    simp only [cn,zC,zF,true_and,zL,forall_eq,zK,N,not_or]
    constructor
    · rintro ⟨h1,h2⟩
      have hne : φ.symm w ≠ φ.symm v:=fun h => h1 (φ.symm.injective h).symm
      refine ⟨hne.symm,fun h => ?_⟩
      obtain ⟨B,hB,h3,h4⟩:=(cov _ _ hne).2 h
      exact h2 B hB ⟨by simpa using h3,by simpa using h4⟩
    · rintro ⟨h1,h2⟩
      refine ⟨fun h => h1 (by rw [h]),fun B hB h3 => h2 ((cov _ _ (Ne.symm h1)).1 ⟨B,hB,by simpa using h3.1,by simpa using h3.2⟩)⟩
  have cntc : ∀ (S : Finset (Fin m)) (U : Finset (Bool × ZMod M)),(∀ v,v ∈ S ↔ φ.symm v ∉ U) → S.card + U.card = m:=by
    intro S U h
    have : S.map φ.symm.toEmbedding = Uᶜ:=by
      ext u
      simp only [qI,kU]
      constructor
      · rintro ⟨v,hv,rfl⟩; exact (h v).1 hv
      · intro hu; exact ⟨φ u,(h _).2 (by simpa using hu),φ.symm_apply_apply u⟩
    have h1:=congrArg Finset.card this
    rw [qM] at h1
    rw [h1,← hmc]; have:=Finset.card_compl_add_card U; exact this
  have NNs : ∀ u,u ∉ N u:=by intro u h; exact (zC.1 h).2.1 rfl
  refine ⟨A0,?_,?_,?_,?_,?_,?_⟩
  · intro B hB
    obtain ⟨u,v,h,rfl⟩:=(mA B).1 hB
    exact qS (fun h' => h.1 (φ.injective h'))
  · intro c hc u
    have : G1 u (coreP c u):=Or.inl ⟨c,hc,rfl⟩
    exact (mA _).2 ⟨_,_,⟨G1n _ _ this,Or.inl this⟩,rfl⟩
  · intro u v h
    have : G1 u v:=Or.inr h
    exact (mA _).2 ⟨_,_,⟨G1n _ _ this,Or.inl this⟩,rfl⟩
  · intro u T hT
    apply BdT u T
    intro v hv
    obtain ⟨h1,h2,h3,h4⟩:=hT v hv
    rcases (cov' u v h2 h1).2 with (⟨c,hc,h⟩ | h) | h
    · exact absurd h (h3 c hc)
    · exact absurd h h4
    · exact h
  · intro v
    have e1:=cntc (cn A0 {v}) _ (fun x => cnv x v)
    rw [wK (NNs _)] at e1
    obtain ⟨e2,e3⟩:=Nc (φ.symm v)
    have e1' : ((cn A0 {v}).card : ℝ) + ((N (φ.symm v)).card + 1) = m:=by exact_mod_cast e1
    have e2' : (S1.card : ℝ) + S2.card ≤ (N (φ.symm v)).card:=by exact_mod_cast e2
    have e3' : ((N (φ.symm v)).card : ℝ) ≤ S1.card + S2.card + 2 * Bs.card:=by exact_mod_cast e3
    rw [abs_le]; constructor <;> linarith
  · intro v w hvw hc
    obtain ⟨a,ha⟩ : ∃ a,a = φ.symm v:=⟨_,rfl⟩
    obtain ⟨b,hb⟩ : ∃ b,b = φ.symm w:=⟨_,rfl⟩
    have hab : a ≠ b:=by rw [ha,hb]; exact fun h => hvw (φ.symm.injective h)
    have hG : ¬ G0 a b:=by
      intro h
      obtain ⟨B,hB,h1,h2⟩:=(cov _ _ hab).2 h
      rw [ha,hb] at *
      exact hc B hB ⟨by simpa using h1,by simpa using h2⟩
    have hG' : ¬ G0 b a:=fun h => hG (G0s _ _ h)
    have e1:=cntc (cn A0 {v,w}) (insert a (N a) ∪ insert b (N b)) (by
      intro x
      have h1:=cnv x v
      have h2:=cnv x w
      rw [← ha] at h1; rw [← hb] at h2
      rw [qJ,not_or,← h1,← h2]
      simp only [cn,zC,zF,true_and,zL,forall_eq,zK,forall_eq_or_imp])
    have e2:=Finset.card_union_add_card_inter (insert a (N a)) (insert b (N b))
    have e3 : insert a (N a) ∩ insert b (N b) = N a ∩ N b:=by
      ext x
      simp only [qA,zK]
      constructor
      · rintro ⟨h1 | h1,h2 | h2⟩
        · exact absurd (h1.symm.trans h2) hab
        · rw [h1] at h2; exact absurd (zC.1 h2).2 hG'
        · rw [h2] at h1; exact absurd (zC.1 h1).2 hG
        · exact ⟨h1,h2⟩
      · exact fun h => ⟨Or.inr h.1,Or.inr h.2⟩
    rw [e3,wK (NNs _),wK (NNs _)] at e2
    have e4 : (N1 a ∩ N1 b).card ≤ (N a ∩ N b).card:=zM (Finset.inter_subset_inter (N1N a) (N1N b))
    have e5 : (N a ∩ N b).card ≤ (N1 a ∩ N1 b).card + 4 * Bs.card:=by
      have : N a ∩ N b ⊆ (N1 a ∩ N1 b) ∪ ((N a \ N1 a) ∪ (N b \ N1 b)):=by
        intro x hx
        simp only [qA,qJ,qE] at hx ⊢
        tauto
      have h1:=zM this
      have h2:=zS (N1 a ∩ N1 b) ((N a \ N1 a) ∪ (N b \ N1 b))
      have h3:=zS (N a \ N1 a) (N b \ N1 b)
      have h4:=NN1 a; have h5:=NN1 b
      omega
    let I : Finset (Bool × ZMod M):=zA.filter (fun w => ((a.1 = w.1 ∧ a.2 + w.2 ∈ S1) ∨ Hr S2 a w) ∧ ((b.1 = w.1 ∧ b.2 + w.2 ∈ S1) ∨ Hr S2 b w))
    have hI:=ideal_codeg S1 S2 Bs hBs μ θ q1 q2 q3 q4 a b hab (fun h => hG ⟨hab,Or.inr h⟩)
    rw [zO,zP] at hI
    let X : Finset (Bool × ZMod M):=(zA : Finset Bool) ×ˢ {a.2,b.2}
    have hX : X.card ≤ 4:=by
      simp only [X,kS,zR,Fintype.card_bool]
      have : ({a.2,b.2} : Finset (ZMod M)).card ≤ 2:=wA
      omega
    have same : ∀ x,x ∉ X → (x ∈ I ↔ x ∈ N1 a ∩ N1 b):=by
      intro x hx
      simp only [X,Finset.mem_product,zF,true_and,zK,zL,not_or] at hx
      simp only [I,N1,G1,qA,zC,zF,true_and,
        coreP_ideal S1 a x (Ne.symm hx.1),coreP_ideal S1 b x (Ne.symm hx.2)]
    have c1 : I.card ≤ (N1 a ∩ N1 b).card + 4:=by
      have : I ⊆ (N1 a ∩ N1 b) ∪ X:=by
        intro x hx
        by_cases h : x ∈ X
        · exact qF _ h
        · exact zU _ ((same x h).1 hx)
      have:=(zM this).trans (zS _ _); omega
    have c2 : (N1 a ∩ N1 b).card ≤ I.card + 4:=by
      have : (N1 a ∩ N1 b) ⊆ I ∪ X:=by
        intro x hx
        by_cases h : x ∈ X
        · exact qF _ h
        · exact zU _ ((same x h).2 hx)
      have:=(zM this).trans (zS _ _); omega
    have hI' : |(I.card : ℝ) - 2 * μ| ≤ 2 * θ:=hI
    obtain ⟨n1,n2⟩:=Nc a
    obtain ⟨n3,n4⟩:=Nc b
    rify at e1 e2 e4 e5 c1 c2 n1 n2 n3 n4
    rw [abs_le] at hI' ⊢
    constructor <;> linarith [hI'.1,hI'.2]
lemma apply_ext {m M k : ℕ} [NeZero M] (φ : Bool × ZMod M ≃ Fin m) (A0 A : System m)
    (hlin : Linear A) (hav : ∀ T ∈ A,T ∈ avail A0)
    (S1 S2 : Finset (ZMod M)) (h0 : (0 : ZMod M) ∉ S2) (a1 : ∀ B ∈ A0,B.card = 2)
    (a2 : ∀ c ∈ S1,∀ u,{φ u,φ (coreP c u)} ∈ A0) (a3 : ∀ u v,Hr S2 u v → {φ u,φ v} ∈ A0) (β g1 : ℕ)
    (a4 : ∀ u,∀ T : Finset (Bool × ZMod M),(∀ v ∈ T,u ≠ v ∧ {φ u,φ v} ∈ A0 ∧ (∀ c ∈ S1,coreP c u ≠ v) ∧ ¬ Hr S2 u v) →
        T.card ≤ β) (hcn : ∀ v,(cn (A0 ∪ A) {v}).card ≤ g1) (g0 : ℕ) (hg : β + g1 ≤ g0) (l0 t : ℕ) (ht : t = 3^k)
    (hz : (((zA : Finset (ZMod M)).erase 0).filter (fun d => l0 < (zA.filter (fun x => x ∈ S2 ∧ x + d ∈ S2)).card)).card ≤ g0)
    (hM3 : M % 3 ≠ 1) (n1 : S1.card + S2.card + 3 * g0 ≤ 81 * t) (n2 : 81 * t ≤ S1.card + S2.card + 6 * g0)
    (n3 : 1 ≤ g0) (n4 : 1000 * (M * g0) ≤ t * t) (n5 : 1000 * g0 ≤ t) (n6 : 100 * t ≤ M)
    (n7 : 40 * t ≤ S2.card) (n8 : S2.card ≤ 41 * t) (n9 : M * l0 ≤ 1900 * (t * t)) :
    ∃ F : Finset (Finset (Fin m ⊕ ((Fin 4 → ZMod 3) × (Fin k → ZMod 3)))),(∀ B ∈ F,B.card = 3) ∧
      (∀ a b,a ≠ b → ∃ B ∈ F,a ∈ B ∧ b ∈ B ∧ ∀ D ∈ F,a ∈ D → b ∈ D → D = B) ∧
      (∀ B : Finset (Fin m),B.map Function.Embedding.inl ∈ F ↔ B ∈ A):=by
  classical
  have two : ∀ (B D : Finset (Fin m)) (a b : Fin m),a ≠ b → a ∈ B → b ∈ B → a ∈ D → b ∈ D → ¬ (B ∩ D).card ≤ 1:=by
    intro B D a b hab h1 h2 h3 h4 h
    have : ({a,b} : Finset (Fin m)) ⊆ B ∩ D:=by
      intro x hx
      simp only [zK,zL] at hx
      rcases hx with rfl | rfl <;> simp [*]
    have:=zM this
    rw [qS hab] at this; omega
  have nop : ∀ a b,a ≠ b → {a,b} ∈ A0 → ¬ ∃ B ∈ A,a ∈ B ∧ b ∈ B:=by
    rintro a b hab h ⟨B,hB,h1,h2⟩
    have:=(zC.1 (hav B hB)).2 _ h
    exact two B {a,b} a b hab h1 h2 (by simp) (by simp) this
  refine extend_all φ A hlin.1 (fun B hB D hD a b hab h1 h2 h3 h4 => ?_) S1 S2 h0 ?_ ?_ g0 ?_ l0 t ht hz hM3 n1 n2 n3 n4 n5 n6 n7 n8 n9
  · by_contra hne
    exact two B D a b hab h1 h2 h3 h4 (hlin.2 B hB D hD hne)
  · intro c hc u
    exact nop _ _ (fun h => (coreP_spec c u).2.1 (φ.injective h).symm) (a2 c hc u)
  · intro u v h
    refine nop _ _ (fun h' => ?_) (a3 u v h)
    rw [φ.injective h'] at h
    unfold Hr at h; rcases h with h | h <;> rw [h.1] at h <;> simp at h
  · intro u T hT
    have e1:=vO (s:=T) (fun v => ({φ u,φ v} : Finset (Fin m)) ∈ A0)
    have e2:=a4 u (T.filter (fun v => ({φ u,φ v} : Finset (Fin m)) ∈ A0)) (by
      intro v hv
      obtain ⟨h1,h2⟩:=zC.1 hv
      obtain ⟨h3,_,h4,h5⟩:=hT v h1
      exact ⟨h3,h2,h4,h5⟩)
    have e3 : (T.filter (fun v => ¬ ({φ u,φ v} : Finset (Fin m)) ∈ A0)).card ≤ g1:=by
      refine le_trans (qK φ ?_ φ.injective.injOn) (hcn (φ u))
      intro v hv
      obtain ⟨h1,h2⟩:=zC.1 hv
      obtain ⟨h3,h4,_⟩:=hT v h1
      simp only [cn,qC,zF,true_and,Set.mem_setOf_eq,zL,forall_eq]
      refine ⟨fun h => h3 (φ.injective h).symm,fun B hB h5 => ?_⟩
      rcases qJ.1 hB with hB | hB
      · apply h2
        have : ({φ u,φ v} : Finset (Fin m)) = B:=by
          apply vM
          · intro x hx
            simp only [zK,zL] at hx
            rcases hx with rfl | rfl
            · exact h5.1
            · exact h5.2
          · rw [a1 B hB,qS (fun h => h3 (φ.injective h))]
        rw [this]; exact hB
      · exact h4 ⟨B,hB,h5⟩
    omega
lemma bad_set (M s : ℕ) [NeZero M] (hs : s ≤ M) (θ : ℝ) (hθ : 0 < θ) :
    ∃ S1 S2 Bs : Finset (ZMod M),(0 : ZMod M) ∉ S2 ∧ (∀ d ∈ Bs,-d ∈ Bs) ∧
      ((S1.card : ℝ) - s)^2 ≤ 20 * M ∧ (∃ x : ℝ,(x - s)^2 ≤ 20 * M ∧ (S2.card : ℝ) ≤ x ∧ x ≤ S2.card + 1) ∧
      ((Bs.card : ℝ) ≤ 160 * (M:ℝ)^2 / θ^2) ∧
      (∀ d,d ≠ 0 → d ∉ Bs → |((zA.filter (fun x => x ∈ S1 ∧ x + d ∈ S1)).card : ℝ) - (s:ℝ)^2 / M| ≤ θ + 2) ∧
      (∀ d,d ≠ 0 → d ∉ Bs → |((zA.filter (fun x => x ∈ S2 ∧ x + d ∈ S2)).card : ℝ) - (s:ℝ)^2 / M| ≤ θ + 2) ∧
      (∀ d,d ∉ Bs → |((zA.filter (fun x => x ∈ S1 ∧ d - x ∈ S2)).card : ℝ) - (s:ℝ)^2 / M| ≤ θ + 2) ∧
      (∀ d,d ∉ Bs → |((zA.filter (fun x => x ∈ S1 ∧ x + d ∈ S2)).card : ℝ) - (s:ℝ)^2 / M| ≤ θ + 2):=by
  classical
  obtain ⟨S1,S2,h1,h2,h3,h4,h5,h6⟩:=quasi_sets M s hs
  let bad : (ZMod M → ℝ) → Finset (ZMod M) → Finset (ZMod M):=fun x S => S.filter (fun d => θ < |x d|)
  have hb : ∀ (x : ZMod M → ℝ) (S : Finset (ZMod M)),∑ d ∈ S,(x d)^2 ≤ 20 * (M:ℝ)^2 → ((bad x S).card : ℝ) ≤ 20 * (M:ℝ)^2 / θ^2 :=
    fun x S h => few_bad S x _ θ hθ h _ (vI _ _) (fun d hd => (zC.1 hd).2)
  let x1 : ZMod M → ℝ:=fun d => ((zA.filter (fun x => x ∈ S1 ∧ x + d ∈ S1)).card : ℝ) - (s:ℝ)^2 / M
  let x2 : ZMod M → ℝ:=fun d => ((zA.filter (fun x => x ∈ S2 ∧ x + d ∈ S2)).card : ℝ) - (s:ℝ)^2 / M
  let x3 : ZMod M → ℝ:=fun d => ((zA.filter (fun x => x ∈ S1 ∧ d - x ∈ S2)).card : ℝ) - (s:ℝ)^2 / M
  let x4 : ZMod M → ℝ:=fun d => ((zA.filter (fun x => x ∈ S1 ∧ x + d ∈ S2)).card : ℝ) - (s:ℝ)^2 / M
  let B:=(bad x1 (zA.erase 0) ∪ bad x2 (zA.erase 0)) ∪ (bad x3 zA ∪ bad x4 zA)
  have hBc : (B.card : ℝ) ≤ 80 * (M:ℝ)^2 / θ^2:=by
    have k1:=hb x1 _ h3; have k2:=hb x2 _ h4; have k3:=hb x3 _ h5; have k4:=hb x4 _ h6
    have c1:=zS (bad x1 (zA.erase 0) ∪ bad x2 (zA.erase 0)) (bad x3 zA ∪ bad x4 zA)
    have c2:=zS (bad x1 (zA.erase 0)) (bad x2 (zA.erase 0))
    have c3:=zS (bad x3 zA) (bad x4 zA)
    have c4 : (B.card : ℝ) ≤ (bad x1 (zA.erase 0)).card + (bad x2 (zA.erase 0)).card +
      ((bad x3 zA).card + (bad x4 zA).card):=by
      exact_mod_cast c1.trans (wQ c2 c3)
    have e : 80 * (M:ℝ)^2 / θ^2 = 20 * (M:ℝ)^2 / θ^2 + 20 * (M:ℝ)^2 / θ^2 + (20 * (M:ℝ)^2 / θ^2 + 20 * (M:ℝ)^2 / θ^2):=by ring
    rw [e]; linarith
  have er : ∀ (p q : ZMod M → Prop) [DecidablePred p] [DecidablePred q] (a b : ZMod M),(∀ x,p x → q x) →
      (∀ x,q x → x = a ∨ x = b ∨ p x) → ∀ μ : ℝ,|((zA.filter q).card : ℝ) - μ| ≤ θ →
      |((zA.filter p).card : ℝ) - μ| ≤ θ + 2:=by
    intro p q _ _ a b hpq hqp μ h
    have c1 : (zA.filter p).card ≤ (zA.filter q).card :=
      zM (fun x hx => by simp only [zC,zF,true_and] at hx ⊢; exact hpq x hx)
    have c2 : (zA.filter q).card ≤ 2 + (zA.filter p).card:=by
      have : zA.filter q ⊆ {a,b} ∪ zA.filter p:=by
        intro x hx
        simp only [zC,zF,true_and,qJ,zK,zL] at hx ⊢
        rcases hqp x hx with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have t1:=zM this
      have t2:=zS ({a,b} : Finset (ZMod M)) (zA.filter p)
      have t3 : ({a,b} : Finset (ZMod M)).card ≤ 2:=wA
      omega
    rify at c1 c2
    rw [abs_le] at h ⊢; constructor <;> linarith [h.1,h.2]
  have gd : ∀ (x : ZMod M → ℝ) (S : Finset (ZMod M)) d,d ∈ S → d ∉ bad x S → |x d| ≤ θ:=by
    intro x S d hd h; by_contra hc; exact h (zC.2 ⟨hd,not_le.1 hc⟩)
  have nB : ∀ d,d ∉ B ∪ B.image Neg.neg → (d ∉ bad x1 (zA.erase 0) ∧ d ∉ bad x2 (zA.erase 0)) ∧
      (d ∉ bad x3 zA ∧ d ∉ bad x4 zA):=by
    intro d h
    have h' : d ∉ B:=fun h'' => h (zU _ h'')
    simp only [B,qJ,not_or] at h'
    exact h'
  refine ⟨S1,S2.erase 0,B ∪ B.image Neg.neg,by simp,?_,h1,⟨S2.card,h2,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro d hd
    rcases qJ.1 hd with h | h
    · exact qF _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨d',h',rfl⟩:=qG.1 h
      exact zU _ (by rw [neg_neg]; exact h')
  · exact_mod_cast Finset.card_erase_le
  · have:=Finset.pred_card_le_card_erase (s:=S2) (a:=0)
    have h' : S2.card ≤ (S2.erase 0).card + 1:=by omega
    exact_mod_cast h'
  · have c1 : (B ∪ B.image Neg.neg).card ≤ B.card + B.card :=
      (zS _ _).trans (vB wR _)
    have c2 : ((B ∪ B.image Neg.neg).card : ℝ) ≤ B.card + B.card:=by exact_mod_cast c1
    have e : 160 * (M:ℝ)^2 / θ^2 = 80 * (M:ℝ)^2 / θ^2 + 80 * (M:ℝ)^2 / θ^2:=by ring
    rw [e]; linarith
  · intro d hd h
    have:=gd x1 _ d (by simp [hd]) (nB d h).1.1
    exact this.trans (by linarith)
  · intro d hd h
    refine er _ (fun x => x ∈ S2 ∧ x + d ∈ S2) 0 (-d) (fun x hx => ⟨vF hx.1,vF hx.2⟩)
      (fun x hx => ?_) _ (gd x2 _ d (by simp [hd]) (nB d h).1.2)
    by_cases e1 : x = 0
    · exact Or.inl e1
    · by_cases e2 : x + d = 0
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left e2))
      · exact Or.inr (Or.inr ⟨qB.2 ⟨e1,hx.1⟩,qB.2 ⟨e2,hx.2⟩⟩)
  · intro d h
    refine er _ (fun x => x ∈ S1 ∧ d - x ∈ S2) d d (fun x hx => ⟨hx.1,vF hx.2⟩)
      (fun x hx => ?_) _ (gd x3 _ d (zF _) (nB d h).2.1)
    by_cases e2 : d - x = 0
    · exact Or.inl (sub_eq_zero.1 e2).symm
    · exact Or.inr (Or.inr ⟨hx.1,qB.2 ⟨e2,hx.2⟩⟩)
  · intro d h
    refine er _ (fun x => x ∈ S1 ∧ x + d ∈ S2) (-d) (-d) (fun x hx => ⟨hx.1,vF hx.2⟩)
      (fun x hx => ?_) _ (gd x4 _ d (zF _) (nB d h).2.2)
    by_cases e2 : x + d = 0
    · exact Or.inl (eq_neg_of_add_eq_zero_left e2)
    · exact Or.inr (Or.inr ⟨hx.1,qB.2 ⟨e2,hx.2⟩⟩)
lemma evp (a b C : ℝ) (h : a < b) : ∀ᶠ n : ℕ in Filter.atTop,C * (n : ℝ)^a ≤ (n : ℝ)^b:=by
  have h1:=((tendsto_rpow_atTop (show 0 < b - a by linarith)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C
  filter_upwards [h1,Filter.eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n:=by exact_mod_cast hn1
  have : (n : ℝ)^b = (n : ℝ)^(b - a) * (n : ℝ)^a:=by rw [← vQ hn0]; congr 1; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hn0.le _)
lemma evl (a b C : ℝ) (h : a < b) (hC : 0 < C) : ∀ᶠ n : ℕ in Filter.atTop,C * ((n : ℝ)^a * (zB n + 1)) ≤ (n : ℝ)^b:=by
  have h0 : 0 < (b - a) / 2:=by linarith
  have h1:=(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ((isLittleO_log_rpow_atTop h0).bound (show (0:ℝ) < 1 by norm_num))
  have h2:=evp (a + (b - a) / 2) b (C * 2) (by linarith)
  filter_upwards [h1,h2,Filter.eventually_ge_atTop 1] with n h1 h2 hn1
  have hn0 : (0 : ℝ) < n:=by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n:=by exact_mod_cast hn1
  have p : 0 < (n : ℝ)^((b - a) / 2):=vR hn0 _
  have p1 : 1 ≤ (n : ℝ)^((b - a) / 2):=kG hn1' h0.le
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos p,one_mul] at h1
  have h3:=(le_abs_self _).trans h1
  refine le_trans ?_ h2
  rw [vQ hn0]
  have q : 0 < (n : ℝ)^a:=vR hn0 _
  calc C * ((n : ℝ)^a * (zB n + 1)) ≤ C * ((n : ℝ)^a * (2 * (n : ℝ)^((b - a) / 2))):=by gcongr; linarith
    _ = _:=by ring
lemma tol (m s i0 : ℕ) (D μ E : ℝ) (hm : 100 ≤ m) (hs : 100 * s ≤ m) (h1 : 3 * i0 ≤ s * m) (h2 : s * m < 3 * i0 + 3)
    (hD : |D - 2 * s| ≤ E) (hμ : μ = 2 * (s:ℝ)^2 / m) (hE : 64 * E + 64 ≤ (m : ℝ)^(3/4 : ℝ)) :
    (∀ c : ℝ,|c - (m - 1 - D)| ≤ E → |c - (1 - i0 / ((m : ℝ)^2 / 6))^1 * m| ≤
        (m : ℝ)^(-(1/4) : ℝ) / 2 * ((1 - i0 / ((m : ℝ)^2 / 6))^1 * m)) ∧
    (∀ c : ℝ,|c - (m - 2 - 2 * D + 2 * μ)| ≤ 4 * E → |c - (1 - i0 / ((m : ℝ)^2 / 6))^2 * m| ≤
        (m : ℝ)^(-(1/4) : ℝ) / 2 * ((1 - i0 / ((m : ℝ)^2 / 6))^2 * m)):=by
  have hm' : (100 : ℝ) ≤ m:=by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m:=by linarith
  have hs' : 100 * (s : ℝ) ≤ m:=by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s:=qL _
  have h1' : 3 * (i0 : ℝ) ≤ s * m:=by exact_mod_cast h1
  have h2' : (s : ℝ) * m ≤ 3 * i0 + 3:=by exact_mod_cast h2.le
  have hi0 : (0 : ℝ) ≤ i0:=qL _
  obtain ⟨q,hq⟩ : ∃ q : ℝ,q = 6 * i0 / m:=⟨_,rfl⟩
  have hqm : q * m = 6 * i0:=by rw [hq]; field_simp
  have q0 : 0 ≤ q:=by rw [hq]; positivity
  have q1 : q ≤ 2 * s:=by
    by_contra h; push Not at h; have:=mul_lt_mul_of_pos_right h hm0; linarith only [this,hqm,h1']
  have q2 : 2 * s - q ≤ 6 / m:=by
    rw [le_div_iff₀ hm0]; linarith only [h2',hqm]
  have q3 : 6 / (m : ℝ) ≤ 1 / 10:=by rw [div_le_iff₀ hm0]; linarith
  have hp : (i0 : ℝ) / ((m : ℝ)^2 / 6) = q / m:=by rw [hq]; field_simp
  have hpm : q / m * m = q:=by field_simp
  have hp0 : 0 ≤ q / m:=by positivity
  have hp1 : q / m ≤ 1 / 4:=by rw [div_le_iff₀ hm0]; linarith
  rw [hp]
  obtain ⟨p,hpp⟩ : ∃ p,p = q / m:=⟨_,rfl⟩
  rw [← hpp] at hpm hp0 hp1 ⊢
  have hZ : (m : ℝ)^(-(1/4) : ℝ) * m = (m : ℝ)^(3/4 : ℝ):=by
    rw [← kH hm0.ne']; norm_num
  obtain ⟨Z,hZd⟩ : ∃ Z,Z = (m : ℝ)^(3/4 : ℝ):=⟨_,rfl⟩
  obtain ⟨z,hzd⟩ : ∃ z,z = (m : ℝ)^(-(1/4) : ℝ):=⟨_,rfl⟩
  rw [← hZd,← hzd] at hZ
  rw [← hZd] at hE
  rw [← hzd]
  have hD':=abs_le.1 hD
  have hE0 : 0 ≤ E:=(abs_nonneg _).trans hD
  have hZ0 : 0 ≤ Z:=by linarith
  constructor
  · intro c hc
    have hc':=abs_le.1 hc
    have e1 : (1 - p)^1 * (m : ℝ) = m - q:=by rw [← hpm]; ring
    have e2 : z / 2 * ((1 - p)^1 * m) = Z / 2 * (1 - p):=by rw [← hZ]; ring
    have e3 : Z / 8 ≤ Z / 2 * (1 - p):=by linarith only [mul_le_mul_of_nonneg_left hp1 hZ0,hZ0]
    rw [e2,e1]
    refine le_trans ?_ e3
    rw [abs_le]; constructor <;> linarith [hc'.1,hc'.2,hD'.1,hD'.2]
  · intro c hc
    have hc':=abs_le.1 hc
    have e1 : (1 - p)^2 * (m : ℝ) = m - 2 * q + p * q:=by rw [← hpm]; ring
    have e2 : z / 2 * ((1 - p)^2 * m) = Z / 2 * (1 - p)^2:=by rw [← hZ]; ring
    have e3 : Z / 8 ≤ Z / 2 * (1 - p)^2:=by
      have : 1 / 4 ≤ (1 - p)^2:=by nlinarith only [hp1,hp0]
      linarith only [mul_le_mul_of_nonneg_left this hZ0]
    have e4 : 2 * μ * m = 4 * (s:ℝ)^2:=by rw [hμ]; field_simp; ring
    have e5 : p * q * m = q^2:=by calc p * q * m = (p * m) * q:=by ring
                                       _ = _:=by rw [hpm]; ring
    have e6 : p * q ≤ 2 * μ:=by
      by_contra h; push Not at h
      have : 2 * μ * m < p * q * m:=by gcongr
      rw [e4,e5] at this; have h3:=mul_self_le_mul_self q0 q1; linarith only [this,h3]
    have e7 : 2 * μ ≤ p * q + 1:=by
      by_contra h; push Not at h
      have : (p * q + 1) * m < 2 * μ * m:=by gcongr
      rw [e4,add_mul,e5] at this
      have h3 : (2 * s - q) * (2 * s + q) ≤ 1 / 10 * (4 * s):=by
        apply mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      linarith only [this,h3,hs',hm0]
    rw [e2,e1]
    refine le_trans ?_ e3
    rw [abs_le]; constructor <;> linarith [hc'.1,hc'.2,hD'.1,hD'.2]
set_option maxHeartbeats 1000000 in
lemma keevash_lower (κ : ℝ) (hκ : 0 < κ) : ∃ N : ℕ,∀ n : ℕ,N ≤ n → (n%6=1 ∨ n%6=3) →
    zE (-κ * (n : ℝ)^2 + (n : ℝ)^2 / 6 * (zB n - 2)) ≤
      (Set.ncard {F : System n | Steiner F} : ℝ):=by
  classical
  obtain ⟨κ',hκ'⟩ : ∃ κ',κ' = κ / 3:=⟨_,rfl⟩
  have hκ0 : 0 < κ':=by rw [hκ']; positivity
  obtain ⟨N0,H0⟩:=greedy_count' κ' hκ0
  have ev:=(evp (399/400) (999/1000) 100000 (by norm_num)).and ((evp (799/400) (999/500) 100000 (by norm_num)).and
    ((evp (999/1000) 1 100000 (by norm_num)).and ((evp (1/2) (399/400) 1000 (by norm_num)).and
    ((evp (3/5) (399/400) 1000 (by norm_num)).and ((evp (17/10) (999/500) 100 (by norm_num)).and
    ((evp (1/2) (3/4) 100000 (by norm_num)).and ((evp (3/5) (3/4) 100000 (by norm_num)).and
    ((evp (7/10) (3/4) 100000 (by norm_num)).and ((evl (999/1000) 1 (1000/κ') (by norm_num) (by positivity)).and
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2))))))))))
  obtain ⟨N1,H1⟩:=Filter.eventually_atTop.1 ev
  refine ⟨2 * N0 + N1 + 1000,fun n hnN hmod => ?_⟩
  obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11⟩:=H1 n (by omega)
  have hn1 : (1000 : ℝ) ≤ n:=by exact_mod_cast (by omega : 1000 ≤ n)
  have hn0 : (0 : ℝ) < n:=by linarith
  have hadd : ∀ x y : ℝ,(n : ℝ)^x * (n : ℝ)^y = (n : ℝ)^(x + y):=fun x y => (vQ hn0 x y).symm
  have hge : ∀ x : ℝ,0 ≤ x → 1 ≤ (n : ℝ)^x:=fun x hx => kG (by linarith only [hn1]) hx
  obtain ⟨T,hT⟩ : ∃ T : ℝ,T = (n : ℝ)^(999/1000 : ℝ):=⟨_,rfl⟩
  obtain ⟨G,hG⟩ : ∃ G : ℝ,G = (n : ℝ)^(399/400 : ℝ):=⟨_,rfl⟩
  obtain ⟨R5,hR5⟩ : ∃ R : ℝ,R = (n : ℝ)^(1/2 : ℝ):=⟨_,rfl⟩
  obtain ⟨R6,hR6⟩ : ∃ R : ℝ,R = (n : ℝ)^(3/5 : ℝ):=⟨_,rfl⟩
  obtain ⟨R7,hR7⟩ : ∃ R : ℝ,R = (n : ℝ)^(7/10 : ℝ):=⟨_,rfl⟩
  obtain ⟨Z,hZ⟩ : ∃ R : ℝ,R = (n : ℝ)^(3/4 : ℝ):=⟨_,rfl⟩
  have w1 : (n : ℝ)^(799/400 : ℝ) = n * G:=by
    rw [hG]; nth_rewrite 2 [← wP (n : ℝ)]; rw [hadd]; norm_num
  have w2 : (n : ℝ)^(999/500 : ℝ) = T * T:=by rw [hT,hadd]; norm_num
  have w3 : (n : ℝ)^(17/10 : ℝ) = n * R7:=by
    rw [hR7]; nth_rewrite 2 [← wP (n : ℝ)]; rw [hadd]; norm_num
  have w4 : R5^2 = n:=by rw [hR5,← vE,← kF hn0.le]; norm_num
  have w5 : R6 * R7^2 = (n:ℝ)^2:=by
    rw [hR6,hR7,← vE,← kF hn0.le,hadd,← vE]; norm_num
  have g5 : 1 ≤ R5:=by rw [hR5]; exact hge _ (by norm_num)
  have g6 : 1 ≤ R6:=by rw [hR6]; exact hge _ (by norm_num)
  have g7 : 1 ≤ R7:=by rw [hR7]; exact hge _ (by norm_num)
  have gG : 1 ≤ G:=by rw [hG]; exact hge _ (by norm_num)
  rw [w1,w2] at v2
  rw [w3,w2] at v6
  rw [wP] at v3 v10
  rw [← hT] at v1 v3 v10
  rw [← hG] at v1 v4 v5
  rw [← hR5] at v4 v7
  rw [← hR6] at v5 v8
  rw [← hR7] at v9
  rw [← hZ] at v7 v8 v9
  have v10' : T * (zB n + 1) ≤ κ' * n / 1000:=by
    have : T * (zB n + 1) = κ' / 1000 * (1000 / κ' * (T * (zB n + 1))):=by field_simp
    rw [this]
    calc κ' / 1000 * (1000 / κ' * (T * (zB n + 1))) ≤ κ' / 1000 * n:=by gcongr
      _ = _:=by ring
  have hlog : (2 : ℝ) ≤ zB n:=v11
  have hT0 : 0 < T:=by rw [hT]; exact vR hn0 _
  obtain ⟨k,hk1,hk2⟩ : ∃ k : ℕ,((3^k : ℕ) : ℝ) ≤ T ∧ T ≤ 3 * ((3^k : ℕ) : ℝ):=by
    have hf : ⌊T⌋₊ ≠ 0:=by
      have : 1 ≤ ⌊T⌋₊:=Nat.le_floor (by rw [hT]; push_cast; exact hge _ (by norm_num))
      omega
    refine ⟨Nat.log 3 ⌊T⌋₊,?_,?_⟩
    · exact (vP.2 (Nat.pow_log_le_self 3 hf)).trans (kI hT0.le)
    · have h1:=Nat.lt_pow_succ_log_self (b:=3) (by norm_num) ⌊T⌋₊
      have h2:=jM T
      have h3 : ((⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ ((3^(Nat.log 3 ⌊T⌋₊ + 1) : ℕ) : ℝ):=vP.2 h1
      rw [pow_succ] at h3; push_cast at h3 ⊢; linarith only [h2,h3]
  obtain ⟨t,ht⟩ : ∃ t,t = 3^k:=⟨_,rfl⟩
  rw [← ht] at hk1 hk2
  have todd : t % 2 = 1:=by rw [ht,Nat.pow_mod]; simp
  obtain ⟨g0,hg0⟩ : ∃ g0,g0 = ⌈3 * G⌉₊:=⟨_,rfl⟩
  have hg1 : 3 * G ≤ g0:=by rw [hg0]; exact Nat.le_ceil _
  have hg2 : (g0 : ℝ) ≤ 3 * G + 1:=by rw [hg0]; exact (Nat.ceil_lt_add_one (by linarith only [gG])).le
  have hg3 : (g0 : ℝ) ≤ 4 * G:=by linarith only [hg2,gG]
  have g0' : (0:ℝ) ≤ g0:=qL _
  have htn : 162 * t ≤ n:=by
    have : ((162 * t : ℕ) : ℝ) ≤ n:=by push_cast; linarith only [hk1,v3,hT0]
    exact_mod_cast this
  obtain ⟨M,hM⟩ : ∃ M,n = 2 * M + 81 * t:=⟨(n - 81 * t) / 2,by omega⟩
  have hMr : (n : ℝ) = 2 * M + 81 * t:=by exact_mod_cast hM
  have hM0 : 0 < M:=by omega
  haveI : NeZero M:=⟨hM0.ne'⟩
  have hMr0 : (0 : ℝ) < M:=by exact_mod_cast hM0
  have hM3 : M % 3 ≠ 1:=by omega
  have ht0 : (0 : ℝ) ≤ t:=qL _
  have hM1 : (M : ℝ) ≤ n / 2:=by linarith only [hMr,ht0]
  have hM2 : (n : ℝ) / 4 ≤ M:=by linarith only [hMr,hk1,v3,hn0]
  let φ : Bool × ZMod M ≃ Fin (2 * M):=Fintype.equivFinOfCardEq (by simp [ZMod.card])
  have h4g : 4 * g0 ≤ 81 * t:=by
    have : ((4 * g0 : ℕ) : ℝ) ≤ ((81 * t : ℕ) : ℝ):=by push_cast; linarith only [hg3,v1,hk2,gG]
    exact_mod_cast this
  obtain ⟨s,hs1,hs2⟩ : ∃ s,2 * s + 4 * g0 ≤ 81 * t ∧ 81 * t ≤ 2 * s + 4 * g0 + 1:=⟨(81 * t - 4 * g0) / 2,by omega,by omega⟩
  have hs1' : 2 * (s:ℝ) + 4 * g0 ≤ 81 * t:=by exact_mod_cast hs1
  have hs2' : 81 * (t:ℝ) ≤ 2 * s + 4 * g0 + 1:=by exact_mod_cast hs2
  have hs0 : (0:ℝ) ≤ s:=qL _
  have hsM : 100 * s ≤ 2 * M:=by
    have : ((100 * s : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ):=by push_cast; linarith only [hs1',g0',hk1,v3,hM2,hn0]
    exact_mod_cast this
  obtain ⟨S1,S2,Bs,h0,hBs,c1,⟨x,c2,c3,c4⟩,c5,q1,q2,q3,q4⟩:=bad_set M s (by omega) R7 (by linarith only [g7])
  have sq : ∀ y : ℝ,y^2 ≤ 20 * M → |y| ≤ 4 * R5:=by
    intro y hy
    apply abs_le_of_sq_le_sq _ (by linarith only [g5])
    rw [mul_pow,w4]; linarith only [hy,hM1,hn0]
  have c1':=abs_le.1 (sq _ c1)
  have c2':=abs_le.1 (sq _ c2)
  have hB1 : (Bs.card : ℝ) ≤ 40 * R6:=by
    refine c5.trans ?_
    rw [div_le_iff₀ (by positivity),mul_assoc,w5]
    have : (M:ℝ)^2 ≤ (n / 2)^2:=by gcongr
    linarith only [this]
  obtain ⟨A0,a1,a2,a3,a4,a5,a6⟩:=typ_A0 φ S1 S2 Bs h0 hBs ((s:ℝ)^2 / M) (R7 + 2) q1 q2 q3 q4
  obtain ⟨g1,hg1d⟩ : ∃ g1,g1 = ⌊2 * (((2 * M : ℕ) : ℝ)^(-(1/400) : ℝ) * ((2 * M : ℕ) : ℝ))⌋₊:=⟨_,rfl⟩
  have h2M0 : (0 : ℝ) < ((2 * M : ℕ) : ℝ):=by push_cast; linarith only [hMr0]
  have hpowG : ((2 * M : ℕ) : ℝ)^(-(1/400) : ℝ) * ((2 * M : ℕ) : ℝ) ≤ G:=by
    rw [← kH h2M0.ne',hG]
    have : (-(1/400) + 1 : ℝ) = 399/400:=by norm_num
    rw [this]
    exact Real.rpow_le_rpow h2M0.le (by push_cast; linarith only [hMr,ht0]) (by norm_num)
  have hgg : 2 * Bs.card + g1 ≤ g0:=by
    have h1 : (g1 : ℝ) ≤ 2 * G:=by
      rw [hg1d]; exact (kI (by positivity)).trans (by linarith only [hpowG])
    have : ((2 * Bs.card + g1 : ℕ) : ℝ) ≤ g0:=by push_cast; linarith only [hB1,h1,v5,hg1,g6]
    exact_mod_cast this
  obtain ⟨l0,hl0⟩ : ∃ l0,l0 = ⌈(s:ℝ)^2 / M + (R7 + 2)⌉₊:=⟨_,rfl⟩
  have hl1 : (s:ℝ)^2 / M + (R7 + 2) ≤ l0:=by rw [hl0]; exact Nat.le_ceil _
  have hl2 : (l0 : ℝ) ≤ (s:ℝ)^2 / M + (R7 + 2) + 1:=by rw [hl0]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hTT : T * T ≤ 9 * (t * t):=by
    calc T * T ≤ (3 * t) * (3 * t):=by gcongr
      _ = _:=by ring
  have hext : ∀ A : System (2 * M),Linear A → (∀ T ∈ A,T ∈ avail A0) → (∀ v,(cn (A0 ∪ A) {v}).card ≤ g1) →
      ∃ F : Finset (Finset (Fin (2 * M) ⊕ ((Fin 4 → ZMod 3) × (Fin k → ZMod 3)))),(∀ B ∈ F,B.card = 3) ∧
      (∀ a b,a ≠ b → ∃ B ∈ F,a ∈ B ∧ b ∈ B ∧ ∀ D ∈ F,a ∈ D → b ∈ D → D = B) ∧
      (∀ B : Finset (Fin (2 * M)),B.map Function.Embedding.inl ∈ F ↔ B ∈ A):=by
    intro A hA1 hA2 hA3
    refine apply_ext φ A0 A hA1 hA2 S1 S2 h0 a1 a2 a3 (2 * Bs.card) g1 a4 hA3 g0 hgg l0 t ht ?_ hM3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · refine (zM (t:=Bs) ?_).trans (by omega)
      intro d hd
      obtain ⟨h1,h2⟩:=zC.1 hd
      by_contra h
      have h3:=(abs_le.1 (q2 d (qB.1 h1).1 h)).2
      have h4 : (l0 : ℝ) < ((zA.filter (fun x => x ∈ S2 ∧ x + d ∈ S2)).card : ℝ):=by exact_mod_cast h2
      linarith only [h3,h4,hl1]
    · have : ((S1.card + S2.card + 3 * g0 : ℕ) : ℝ) ≤ ((81 * t : ℕ) : ℝ):=by push_cast; linarith only [c1'.2,c2'.2,c3,hs1',hg1,v4,g5]
      exact_mod_cast this
    · have : ((81 * t : ℕ) : ℝ) ≤ ((S1.card + S2.card + 6 * g0 : ℕ) : ℝ):=by push_cast; linarith only [c1'.1,c2'.1,c4,hs2',hg1,v4,g5]
      exact_mod_cast this
    · have : ((1 : ℕ) : ℝ) ≤ g0:=by push_cast; linarith only [hg1,gG]
      exact_mod_cast this
    · have : ((1000 * (M * g0) : ℕ) : ℝ) ≤ ((t * t : ℕ) : ℝ):=by
        push_cast
        have : (M : ℝ) * g0 ≤ (n / 2) * (4 * G):=by gcongr
        linarith only [this,v2,hTT,mul_nonneg ht0 ht0]
      exact_mod_cast this
    · have : ((1000 * g0 : ℕ) : ℝ) ≤ ((t : ℕ) : ℝ):=by push_cast; linarith only [hg3,v1,hk2,gG]
      exact_mod_cast this
    · have : ((100 * t : ℕ) : ℝ) ≤ ((M : ℕ) : ℝ):=by push_cast; linarith only [hk1,v3,hM2,hn0]
      exact_mod_cast this
    · have : ((40 * t : ℕ) : ℝ) ≤ ((S2.card : ℕ) : ℝ):=by push_cast; linarith only [c2'.1,c4,hs2',hg3,v1,hk2,v4,g5,gG]
      exact_mod_cast this
    · have : ((S2.card : ℕ) : ℝ) ≤ ((41 * t : ℕ) : ℝ):=by push_cast; linarith only [c2'.2,c3,hs1',hg1,v4,g5,gG,ht0]
      exact_mod_cast this
    · have : ((M * l0 : ℕ) : ℝ) ≤ ((1900 * (t * t) : ℕ) : ℝ):=by
        push_cast
        have e1 : (M : ℝ) * l0 ≤ M * ((s:ℝ)^2 / M + (R7 + 2) + 1):=by gcongr
        have e2 : (M : ℝ) * ((s:ℝ)^2 / M + (R7 + 2) + 1) = (s:ℝ)^2 + M * (R7 + 3):=by field_simp; ring
        have e3 : (M : ℝ) * (R7 + 3) ≤ (n / 2) * (4 * R7):=by gcongr; linarith only [g7]
        have e4 : (s:ℝ)^2 ≤ (81 / 2 * t)^2:=by
          have : (s:ℝ) ≤ 81 / 2 * t:=by linarith only [hs1',g0']
          gcongr
        linarith only [e1,e2,e3,e4,v6,hTT,mul_nonneg ht0 ht0]
      exact_mod_cast this
  obtain ⟨i0,hi0⟩ : ∃ i0,i0 = s * (2 * M) / 3:=⟨_,rfl⟩
  have hi1 : 3 * i0 ≤ s * (2 * M):=by omega
  have hi2 : s * (2 * M) < 3 * i0 + 3:=by omega
  have hi1' : 3 * (i0:ℝ) ≤ s * ((2 * M : ℕ) : ℝ):=by exact_mod_cast hi1
  have hsM' : 100 * (s:ℝ) ≤ ((2 * M : ℕ) : ℝ):=by exact_mod_cast hsM
  have hm100 : 100 ≤ 2 * M:=by
    have : ((100 : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ):=by push_cast; linarith only [hM2,hn1]
    exact_mod_cast this
  have hZm : Z / 2 ≤ ((2 * M : ℕ) : ℝ)^(3/4 : ℝ):=by
    calc Z / 2 = (1/2 : ℝ)^(1:ℝ) * Z:=by rw [wP]; ring
      _ ≤ (1/2 : ℝ)^(3/4:ℝ) * Z:=by
          have : (1/2 : ℝ)^(1:ℝ) ≤ (1/2 : ℝ)^(3/4:ℝ):=Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          have : 0 ≤ Z:=by linarith only [v7,g5]
          gcongr
      _ = (1/2 * (n:ℝ))^(3/4:ℝ):=by rw [hZ,Real.mul_rpow (by norm_num) hn0.le]
      _ ≤ _:=Real.rpow_le_rpow (by positivity) (by push_cast; linarith only [hM2]) (by norm_num)
  obtain ⟨to1,to2⟩:=tol (2 * M) s i0 (S1.card + S2.card) ((s:ℝ)^2 / M) (100 * R6 + 4 * R7 + 10 * R5) hm100 hsM hi1 hi2
    (by rw [abs_le]; constructor <;> linarith only [c1'.1,c1'.2,c2'.1,c2'.2,c3,c4,g5,g6,g7])
    (by push_cast; field_simp) (by linarith only [hZm,v7,v8,v9,g5])
  have hgr := H0 (2 * M) (by omega) (zA.filter (fun S => S.card ≤ 2 ∧
      |((cn A0 S).card : ℝ) - (1 - i0 / (((2 * M : ℕ) : ℝ)^2 / 6))^S.card * ((2 * M : ℕ) : ℝ)| ≤
        ((2 * M : ℕ) : ℝ)^(-(1/4) : ℝ) / 2 * ((1 - i0 / (((2 * M : ℕ) : ℝ)^2 / 6))^S.card * ((2 * M : ℕ) : ℝ)))) A0 i0
    (fun S hS => (zC.1 hS).2.1)
    (by
      intro v
      refine zC.2 ⟨zF _,by simp,?_⟩
      rw [jE]
      exact to1 _ ((a5 v).trans (by linarith only [hB1,g5,g6,g7])))
    (by
      intro v w hvw hB
      refine zC.2 ⟨zF _,by rw [qS hvw],?_⟩
      rw [qS hvw]
      exact to2 _ ((a6 v w hvw hB).trans (by linarith only [hB1,g5,g6,g7])))
    (by
      have : (s:ℝ) * ((2 * M : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) / 100 * ((2 * M : ℕ) : ℝ):=by gcongr; linarith only [hsM']
      have h3 : 0 ≤ ((2 * M : ℕ) : ℝ)^2:=by positivity
      linarith only [hi1',this,h3])
    (by
      have hl : zB ((2 * M : ℕ) : ℝ) ≤ zB n:=vA h2M0 (by push_cast; linarith only [hMr,ht0])
      have hl' : 0 ≤ zB ((2 * M : ℕ) : ℝ):=vC (by exact_mod_cast (by omega : 1 ≤ 2 * M))
      have e1 : (s:ℝ) ≤ 41 * T:=by linarith only [hs1',g0',hk1,hT0]
      have e2 : (s:ℝ) * zB ((2 * M : ℕ) : ℝ) ≤ κ' * ((2 * M : ℕ) : ℝ):=by
        calc (s:ℝ) * zB ((2 * M : ℕ) : ℝ) ≤ 41 * T * (zB n + 1) :=
              mul_le_mul e1 (by linarith only [hl]) hl' (by linarith only [hT0])
          _ = 41 * (T * (zB n + 1)):=by ring
          _ ≤ 41 * (κ' * n / 1000):=by gcongr
          _ ≤ κ' * (n / 2):=by linarith only [mul_pos hκ0 hn0]
          _ ≤ _:=by gcongr; push_cast; linarith only [hM2]
      calc 3 * (i0:ℝ) * zB ((2 * M : ℕ) : ℝ) ≤ s * ((2 * M : ℕ) : ℝ) * zB ((2 * M : ℕ) : ℝ):=by gcongr
        _ = (s * zB ((2 * M : ℕ) : ℝ)) * ((2 * M : ℕ) : ℝ):=by ring
        _ ≤ (κ' * ((2 * M : ℕ) : ℝ)) * ((2 * M : ℕ) : ℝ):=by gcongr
        _ = _:=by ring)
    (fun S hS => (zC.1 hS).2.2)
  have htr:=transport (m:=2 * M) (n:=n) (X:=(Fin 4 → ZMod 3) × (Fin k → ZMod 3))
    (by simp only [kQ,Fintype.card_fun,ZMod.card,zX]; rw [← ht]; omega)
    {A : System (2 * M) | (Linear A ∧ ∀ T ∈ A,T ∈ avail A0) ∧
          ∀ v,((cn (A0 ∪ A) {v}).card : ℝ) ≤ 2 * (((2 * M : ℕ) : ℝ)^(-(1/400) : ℝ) * ((2 * M : ℕ) : ℝ))}
    (by
      rintro A ⟨⟨h1,h2⟩,h3⟩
      exact hext A h1 h2 (fun v => by rw [hg1d]; exact Nat.le_floor (h3 v)))
  have hlo:=loss n (2 * M) (81 * t) κ' hκ0 (by omega) (by omega) (by omega) hlog
    (by
      push_cast
      calc 81 * (t:ℝ) * (zB n + 1) ≤ 81 * T * (zB n + 1) :=
            mul_le_mul_of_nonneg_right (by linarith only [hk1]) (by linarith only [hlog])
        _ = 81 * (T * (zB n + 1)):=by ring
        _ ≤ 81 * (κ' * n / 1000):=by gcongr
        _ ≤ _:=by linarith only [mul_pos hκ0 hn0])
  have hκ3 : -κ = -3 * κ':=by rw [hκ']; ring
  rw [hκ3]
  calc _ ≤ _:=qR.2 hlo
    _ ≤ _:=hgr
    _ ≤ _:=by exact vP.2 htr
lemma ev_EE (ρ : ℝ) (hρ : 0 < ρ) (η : ℝ) (hη : 0 < η) : ∀ᶠ n : ℕ in Filter.atTop,
    |EE (1 / √(ρ * n) + 1 / ((n : ℝ) * (n - 1) / 6))| < η:=by
  have hc : Continuous EE:=by
    unfold EE
    exact (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).sub
      Real.continuous_mul_log
  have hn : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun n : ℕ => 1 / √(ρ * n)) Filter.atTop (nhds 0):=by
    apply Filter.Tendsto.div_atTop tendsto_const_nhds
    exact Real.tendsto_sqrt_atTop.comp (hn.const_mul_atTop hρ)
  have h2 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) * (n - 1) / 6)) Filter.atTop (nhds 0):=by
    apply Filter.Tendsto.div_atTop tendsto_const_nhds
    apply Filter.Tendsto.atTop_div_const (by norm_num)
    exact hn.atTop_mul_atTop₀ (Filter.tendsto_atTop_add_const_right _ (-1) hn)
  have h3:=h1.add h2
  have h4:=(hc.tendsto (0 + 0)).comp h3
  have h0 : EE (0 + 0) = 0:=by simp [EE]
  rw [h0] at h4
  have h5:=h4.abs
  rw [abs_zero] at h5
  exact h5.eventually (gt_mem_nhds hη)
lemma ae_dens_aux (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) : ∃ a : ℝ,0 < a ∧
    ∀ ε : ℝ,0 < ε → ∃ N : ℕ,∀ n : ℕ,N ≤ n →
    (n%6=1 ∨ n%6=3) → 0 < Set.ncard {F : System n | Steiner F} ∧
      (Set.ncard {F : System n | Steiner F ∧ ¬ Dens F u a} : ℝ) ≤
        ε * Set.ncard {F : System n | Steiner F}:=by
  classical
  obtain ⟨v,hv⟩ : ∃ v,v = u^3:=⟨_,rfl⟩
  have hv0 : 0 < v:=by rw [hv]; positivity
  have hv1 : v ≤ 1:=by rw [hv]; exact pow_le_one₀ hu.le hu1
  have hρ : 0 < 1 - v/4:=by linarith
  refine ⟨v / 100,by positivity,fun ε hε => ?_⟩
  obtain ⟨N1,hN1⟩:=keevash_lower (v/100) (by positivity)
  have hn : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have e1:=ev_EE (1 - v/4) hρ (v/100) (by positivity)
  have e2:=hn.eventually_ge_atTop (6 / u)
  have e3:=hn.eventually_ge_atTop (200 / v)
  have e4:=hn.eventually_ge_atTop (-zB ε)
  have e5:=(Real.tendsto_log_atTop.comp (hn.const_mul_atTop hρ)).eventually_ge_atTop 4
  obtain ⟨N2,hN2⟩:=Filter.eventually_atTop.1
    (e1.and (e2.and (e3.and (e4.and e5))))
  refine ⟨max N1 N2,fun n hnN hmod => ?_⟩
  have hK:=hN1 n (le_trans (le_max_left _ _) hnN) hmod
  obtain ⟨g1,g2,g3,g4,g5⟩:=hN2 n (le_trans (le_max_right _ _) hnN)
  simp only [Function.comp] at g5
  rw [div_le_iff₀ hu] at g2
  rw [div_le_iff₀ hv0] at g3
  have hKpos : (0 : ℝ) < Set.ncard {F : System n | Steiner F}:=(qV _).trans_le hK
  refine ⟨by exact_mod_cast hKpos,?_⟩
  have hn6 : (6 : ℝ) ≤ n:=by nlinarith [(qL n : (0 : ℝ) ≤ n)]
  have hn0 : (0 : ℝ) < n:=by linarith
  let bad : Finset (Fin n) → Finset (System n):=fun U => zA.filter
    (fun F => Steiner F ∧ ((F.filter (fun B => B ⊆ U)).card : ℝ) < v / 100 * (n : ℝ)^2)
  let 𝓤 : Finset (Finset (Fin n)):=zA.filter (fun U => u * n ≤ (U.card : ℝ))
  have hsub : {F : System n | Steiner F ∧ ¬ Dens F u (v/100)} ⊆ ((𝓤.biUnion bad : Finset _) : Set (System n)):=by
    rintro F ⟨hF,hD⟩
    unfold Dens at hD
    push Not at hD
    obtain ⟨U,hU,hlt⟩:=hD
    rw [wJ,zV]
    exact ⟨U,zC.2 ⟨zF _,hU⟩,
      zC.2 ⟨zF _,hF,hlt⟩⟩
  have h1:=Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at h1
  obtain ⟨X,hX⟩ : ∃ X : ℝ,X = v / 100 * (n : ℝ)^2 * zB 2 +
      ((n : ℝ) * (n - 1) / 6) * (zB ((1 - v/4) * n) - 2 +
        2 * EE (1 / √((1 - v/4) * n) + 1 / ((n : ℝ) * (n - 1) / 6))):=⟨_,rfl⟩
  have h2 : ∀ U ∈ 𝓤,((bad U).card : ℝ) ≤ zE X:=by
    intro U hU
    have:=bad_bound u hu hu1 (v/100) n (by linarith) U (zC.1 hU).2 (bad U)
      (fun F hF => (zC.1 hF).2)
    rw [← hv] at this
    rw [hX]; exact this
  have h3 : ((𝓤.biUnion bad).card : ℝ) ≤ 2^n * zE X:=by
    calc ((𝓤.biUnion bad).card : ℝ) ≤ ∑ U ∈ 𝓤,((bad U).card : ℝ):=by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ U ∈ 𝓤,zE X:=zG h2
      _ = 𝓤.card * zE X:=by simp
      _ ≤ 2^n * zE X:=by
          gcongr
          have : 𝓤.card ≤ 2^n:=by
            have:=vV 𝓤
            simpa using this
          exact_mod_cast this
  have h4 : (2 : ℝ)^n * zE X = zE (n * zB 2 + X):=by
    rw [qZ,vD,wF (by norm_num)]
  have h5 : n * zB 2 + X ≤ zB ε +
      (-(v/100) * (n : ℝ)^2 + (n : ℝ)^2 / 6 * (zB n - 2)):=by
    have l2 : zB 2 ≤ 1:=by have:=Real.log_two_lt_d9; linarith
    have l3 : zB (1 - v/4) ≤ -(v/4):=by
      have:=vJ hρ; linarith
    have g1':=abs_lt.1 g1
    set E:=EE (1 / √((1 - v/4) * n) + 1 / ((n : ℝ) * (n - 1) / 6))
    have b1 : ((n : ℝ) * (n - 1) / 6) * (zB ((1 - v/4) * n) - 2 + 2 * E) ≤
        ((n : ℝ)^2 / 6) * (zB ((1 - v/4) * n) - 2 + 2 * E):=by
      apply mul_le_mul_of_nonneg_right
      · nlinarith
      · linarith [g1'.1]
    have b2 : ((n : ℝ)^2 / 6) * (zB ((1 - v/4) * n) - 2 + 2 * E) ≤
        ((n : ℝ)^2 / 6) * (zB n - 2 + (-(v/4) + v/50)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [qQ hρ.ne' hn0.ne']
      linarith [g1'.2]
    have b3 : v / 100 * (n : ℝ)^2 * zB 2 ≤ v / 100 * (n : ℝ)^2 * 1:=by gcongr
    have b4 : n * zB 2 ≤ n * 1:=by gcongr
    have b5 : 200 * (n : ℝ) ≤ v * (n : ℝ)^2:=by nlinarith
    rw [hX]
    nlinarith
  calc (Set.ncard {F : System n | Steiner F ∧ ¬ Dens F u (v/100)} : ℝ)
      ≤ ((𝓤.biUnion bad).card : ℝ):=by exact_mod_cast h1
    _ ≤ zE (n * zB 2 + X):=h3.trans h4.le
    _ ≤ _:=qR.2 h5
    _ = ε * zE (-(v/100) * (n : ℝ)^2 + (n : ℝ)^2 / 6 * (zB n - 2)):=by
        rw [qZ,wF hε]
    _ ≤ _:=by gcongr
lemma ae_dens (u : ℝ) (hu : 0 < u) : ∃ a : ℝ,0 < a ∧ ∀ ε : ℝ,0 < ε → ∃ N : ℕ,∀ n : ℕ,N ≤ n →
    (n%6=1 ∨ n%6=3) → 0 < Set.ncard {F : System n | Steiner F} ∧
      (Set.ncard {F : System n | Steiner F ∧ ¬ Dens F u a} : ℝ) ≤
        ε * Set.ncard {F : System n | Steiner F}:=by
  obtain ⟨a,ha,h⟩:=ae_dens_aux (min u 1) (lt_min hu one_pos) (min_le_right _ _)
  refine ⟨a,ha,fun ε hε => ?_⟩
  obtain ⟨N,hN⟩:=h ε hε
  refine ⟨N,fun n hn hmod => ⟨(hN n hn hmod).1,le_trans ?_ (hN n hn hmod).2⟩⟩
  have : {F : System n | Steiner F ∧ ¬ Dens F u a} ⊆
      {F : System n | Steiner F ∧ ¬ Dens F (min u 1) a}:=by
    rintro F ⟨hF,hD⟩
    refine ⟨hF,fun h => hD fun U hU => h U (le_trans ?_ hU)⟩
    gcongr
    exact min_le_left _ _
  exact_mod_cast Set.ncard_le_ncard this (Set.toFinite _)

end Prove2MeMulticolorSteinerSails.Proof_random_steiner_density

open Prove2MeMulticolorSteinerSails.Proof_random_steiner_density

theorem Prove2MeMulticolorSteinerSails.random_steiner_density (t : ℕ) (ht : 1 ≤ t) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n%6=1 ∨ n%6=3) → 1-ε ≤ goodFraction n t δ c := by
  classical
  choose! a ha hN using ae_dens
  obtain ⟨c,hc,S,hS,hdet⟩:=det t ht a ha δ hδ
  refine ⟨c,hc,fun ε hε => ?_⟩
  choose! N hN using hN
  let ε':=ε / (S.card + 1)
  have hε' : 0 < ε':=by positivity
  refine ⟨(S.sup fun u => N u ε') + N 1 ε' + 1,fun n hn hmod => ?_⟩
  have hpos:=(hN 1 one_pos ε' hε' n (by omega) hmod).1
  have hbad : ∀ u ∈ S,(Set.ncard {F : System n | Steiner F ∧ ¬ Dens F u (a u)} : ℝ) ≤
        ε' * Set.ncard {F : System n | Steiner F}:=fun u hu =>
    (hN u (hS u hu) ε' hε' n (by
      have : N u ε' ≤ S.sup fun u => N u ε':=Finset.le_sup (f:=fun u => N u ε') hu
      omega) hmod).2
  have hsub : {F : System n | Steiner F} ⊆
      {F : System n | Steiner F ∧ HasDensity (t:=t) F δ c} ∪
        ⋃ u ∈ S,{F : System n | Steiner F ∧ ¬ Dens F u (a u)}:=by
    intro F hF
    by_cases h : ∀ u ∈ S,Dens F u (a u)
    · exact Or.inl ⟨hF,hdet n (by omega) F hF.1 h⟩
    · push Not at h
      obtain ⟨u,hu,h⟩:=h
      right
      simp only [Set.mem_iUnion]
      exact ⟨u,hu,hF,h⟩
  have h1:=(Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have h2:=Finset.set_ncard_biUnion_le S
    (fun u => {F : System n | Steiner F ∧ ¬ Dens F u (a u)})
  have h3 : (∑ u ∈ S,(Set.ncard {F : System n | Steiner F ∧ ¬ Dens F u (a u)} : ℝ)) ≤
      S.card * (ε' * Set.ncard {F : System n | Steiner F}):=by
    simpa using Finset.sum_le_sum hbad
  have hpos' : (0 : ℝ) < Set.ncard {F : System n | Steiner F}:=by exact_mod_cast hpos
  unfold goodFraction
  rw [le_div_iff₀ hpos']
  have h4 : (Set.ncard {F : System n | Steiner F} : ℝ) ≤
      Set.ncard {F : System n | Steiner F ∧ HasDensity (t:=t) F δ c} +
      ∑ u ∈ S,(Set.ncard {F : System n | Steiner F ∧ ¬ Dens F u (a u)} : ℝ):=by
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  have h5 : S.card * ε' ≤ ε:=by
    simp only [ε']
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith
