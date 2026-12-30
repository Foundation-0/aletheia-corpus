module

public import AbcConjecture.Foundations.HadamardValuedLattices.ChainGraded.BlockSums

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace ChainGraded
open PP PP.Sub FiniteLengthSystem
variable {R : Type} [CommRing R] {M N : FiniteLengthSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section Degen
variable (d : Degen M N)
theorem gr_map_of_inv [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
    d.gr κ (A.map t) = (d.gr ι A).map t := by
  refine (eq_of_le_of_length_le₂ (d.map_le t A) (le_of_eq ?_)).symm
  rw [d.lengthGr, length_map_of_ker (ker_eq_bot h), length_map_of_ker (ker_eq_bot h), d.lengthGr]

theorem gr_pi {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.gr (ι × J) (Sub.pi A) = Sub.pi fun j => d.gr ι (A j) := by
  refine eq_of_le_of_length_le₂ (fun x hx => Sub.mem_pi.2 fun j => ?_) (le_of_eq ?_)
  · have le : Sub.pi A ≤ (A j).comap (sel R fun i => (i, j)) := fun y hy => mem_comap_selection_iff.2 (Sub.mem_pi.1 hy j)
    exact mem_comap_selection_iff.1 (d.le_comap _ _ ((d.gr _).mono le hx))
  · simp only [d.lengthGr, length_pi₂]

end Degen

section Subq
variable {b a : M.Sub Unit} {h : b ≤ a}
def above (X : (M.subquotientSystem b a h).Sub ι) : M.Sub ι := down (Len.lift X)

theorem above_inf (X Y : (M.subquotientSystem b a h).Sub ι) : above (X ⊓ Y) = above X ⊓ above Y :=
  (congrArg down (Len.lift_inf X Y)).trans (down_inf _ _)

theorem above_sup (X Y : (M.subquotientSystem b a h).Sub ι) : above (X ⊔ Y) = above X ⊔ above Y :=
  (congrArg down (Len.lift_sup X Y)).trans (down_sup _ _)

theorem above_top : above (⊤ : (M.subquotientSystem b a h).Sub ι) = a.pow ι := (congrArg down Len.lift_top).trans (down_rows a)

theorem above_bot : above (⊥ : (M.subquotientSystem b a h).Sub ι) = b.pow ι := (congrArg down Len.lift_bot).trans (down_rows b)

theorem above_map (t : Matrix κ ι R) (X : (M.subquotientSystem b a h).Sub ι) :
    above (X.map t : (M.subquotientSystem b a h).Sub κ) = (above X).map t ⊔ b.pow κ :=
  (congrArg down (lift_map t X)).trans (by rw [down_sup, down_map, down_rows, above])

theorem above_comap (t : Matrix κ ι R) (X : (M.subquotientSystem b a h).Sub κ) :
    above (X.comap t : (M.subquotientSystem b a h).Sub ι) = (above X).comap t ⊓ a.pow ι :=
  (congrArg down (lift_comap t X)).trans (by rw [down_inf, down_comap, down_rows, above])

theorem pow_le_above (X : (M.subquotientSystem b a h).Sub ι) : b.pow ι ≤ above X :=
  (down_rows b).symm.trans_le (down_mono (rows_le_lift X))

theorem above_le_pow (X : (M.subquotientSystem b a h).Sub ι) : above X ≤ a.pow ι :=
  (down_mono (lift_le_rows X)).trans_eq (down_rows a)

theorem length_eq_length_above_sub (X : (M.subquotientSystem b a h).Sub ι) : lg X = lg (above X) - lg (M := M) (b.pow ι) := by
  rw [above, length_down₂, ← down_rows, length_down₂]
  exact length_subquotient_eq X

theorem above_subquotientRestrict (S : M.Sub ι) : above (subquotientRestrict h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (congrArg down (Len.lift_res _)).trans (by rw [down_sup, down_inf, down_comap_sel_unit, down_rows, down_rows])
end Subq

variable (C : M.FChain)
theorem step_le (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ

def piece (S : M.Sub ι) (j : Fin C.n) : M.Sub ι := S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι

def lift (X : C.gr.Sub ι) : M.Sub (ι × Unit × Fin C.n) := Len.lift X

variable {C} in
theorem lift_le {X Y : C.gr.Sub ι} : lift C X ≤ lift C Y ↔ X ≤ Y := Len.lift_le

variable {C} in
theorem lift_ext {X Y : C.gr.Sub ι} (h : lift C X = lift C Y) : X = Y := Len.lift_injective h

theorem lift_inf (X Y : C.gr.Sub ι) : lift C (X ⊓ Y) = lift C X ⊓ lift C Y := Len.lift_inf X Y

theorem lift_sup (X Y : C.gr.Sub ι) : lift C (X ⊔ Y) = lift C X ⊔ lift C Y := Len.lift_sup X Y

theorem lift_top : lift C (⊤ : C.gr.Sub ι) = blk fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  Len.lift_top.trans (rows_pi _)

theorem lift_bot : lift C (⊥ : C.gr.Sub ι) = blk fun j : Fin C.n => (C.c j.succ).pow ι :=
  Len.lift_bot.trans (rows_pi _)

theorem lift_grMap (S : M.Sub ι) : lift C (C.grMap ι S) = blk (piece C S) :=
  ext_mem fun x => (C.mem_grMap S x).trans mem_blk.symm

theorem length_of_lift_eq_blockSum {X : C.gr.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = blk Y) :
    lg X = ∑ j, (lg (Y j) - lg (M := M) ((C.c j.succ).pow ι)) := by
  rw [Finset.sum_sub_distrib, ← length_blockSum₂, ← length_blockSum₂, ← h, ← rows_pi]
  exact length_subquotient_eq X

theorem length_grMap_inf_eq_sum_piece (S T : M.Sub ι) : lg (C.grMap ι S ⊓ C.grMap ι T) =
    ∑ j, (lg (piece C S j ⊓ piece C T j) - lg (M := M) ((C.c j.succ).pow ι)) :=
  length_of_lift_eq_blockSum C (by rw [lift_inf, lift_grMap, lift_grMap, blk_inf])

theorem length_grMap_inf₃ (S T : M.Sub ι) : lg (C.grMap ι S ⊓ C.grMap ι T) =
    ∑ j, lg (subquotientRestrict (step_le C j) ι S ⊓ subquotientRestrict (step_le C j) ι T) := by
  rw [length_grMap_inf_eq_sum_piece]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [length_eq_length_above_sub, above_inf, above_subquotientRestrict, above_subquotientRestrict, piece, piece]

theorem exists_act {G : Type} [Group G] (a : FiniteLengthSystem.Act G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : FiniteLengthSystem.Act G C.gr, C.degen.DegenerationEquivariant a b ∧
      ∀ g ι [Fintype ι] S, Len.lift ((b.hom g).app ι S) = (a.hom g).app _ (Len.lift S) := by
  obtain ⟨b, hb⟩ := a.toAct.exists_sq C.pi_le (fun g => by simp only [Hom.app_pi, h])
    (fun g => by simp only [Hom.app_pi, h])
  refine ⟨⟨b, fun g => keepsLg_of_rel fun ι _ S T =>
    (congrArg₂ M.rel (hb g ι S) (hb g ι T)).trans ((a.keepsLg g).rel _ _)⟩, fun g ι _ S => ?_, hb⟩
  refine lift_ext ((lift_grMap C _).trans (Eq.trans ?_ (hb g ι (C.grMap ι S)).symm))
  change _ = (a.hom g).app _ (lift C (C.grMap ι S))
  rw [lift_grMap, app_blk]
  simp only [piece, Hom.app_sup, Hom.app_inf, Hom.app_pow, h]
  rfl

theorem length_grMap₂ (S : M.Sub ι) : lg (C.grMap ι S) = lg S := C.degen.lengthGr ι S

theorem isCompl_grMap {X Y : M.Sub Unit} (h : IsCompl X Y) (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.grMap Unit X) (C.grMap Unit Y) := by
  have sup : C.grMap Unit X ⊔ C.grMap Unit Y = ⊤ := by
    refine top_unique (lift_le.1 ?_)
    rw [lift_top, lift_sup, lift_grMap, lift_grMap, ← blk_sup]
    refine blk_mono fun j => ?_
    simp only [piece, pow_unit]
    exact (hc _).le.trans (sup_le_sup ((inf_comm _ _).le.trans le_sup_left) ((inf_comm _ _).le.trans le_sup_left))
  refine ⟨disjoint_iff.2 (RkLat.eq_bot_of_val ?_), codisjoint_iff.2 sup⟩
  have h₁ := length_modular₂ (C.grMap Unit X) (C.grMap Unit Y)
  have h₂ := length_modular₂ X Y
  have h₃ : lg (⊤ : C.gr.Sub Unit) = lg (⊤ : M.Sub Unit) :=
    (congrArg lg (C.degen.gr_top _)).symm.trans (length_grMap₂ C ⊤)
  rw [sup, length_grMap₂, length_grMap₂] at h₁
  rw [h.sup_eq_top, h.inf_eq_bot, length_bot₂] at h₂
  rw [val_eq_length]
  linarith

theorem opp_grFil {n n' : M.F} (h : Fil.Opp n n') (hc : ∀ j, Fil.KeepsSub n n' (C.c j)) :
    Fil.Opp (C.grFil n) (C.grFil n') := by
  have atoms : {a : ℝ | 0 < n.law {a}}.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ := n.law) measurable_id
  refine Fil.opp_of_isCompl (atoms.dense_compl ℝ) fun a ha => ?_
  have ha : n.law {a} = 0 := by simpa using ha
  exact isCompl_grMap C (h.isCompl ha) fun j => (h.keepsSub_iff _).1 (hc j) a ha
end ChainGraded

end AbcFoundations
