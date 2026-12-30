module

public import AbcConjecture.Foundations.Places.JoinSpan.Join

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.Degeneration
open HCone JoinSpan PP.Sub FiniteLengthSystem
universe u

variable {K : Type} [Field K] {M M' : FiniteLengthSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem col_inf_le (w : ρ → K) (Z U : M.Sub Unit) : col w (Z ⊓ U) ≤ Z.pow ρ ⊓ col w U := by
  refine le_inf ?_ (col_mono w inf_le_right)
  have h := map_pow_le (Matrix.of fun j (_ : Unit) => w j) Z
  rw [pow_unit] at h
  exact (col_mono w inf_le_left).trans h

theorem mean_powFiltration (z : M.F) : (powFiltration ρ z).mean = Fintype.card ρ * z.mean := by
  rw [Fil.mean_eq_integral_val, Fil.mean_eq_integral_val, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [powFiltration_step, val_eq_length, length_pow₃, FiniteLengthSystem.mass_sub, Fintype.card_unit, Nat.cast_one, one_mul]
  split_ifs <;> ring

theorem joinFil_box_le [DecidableEq ρ] (hv : HasUnits v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (joinFil hv (fun i => z ⊞₂ y i) β).step b ≤ (powFiltration ρ z ⊞₂ joinFil hv y β).step b := by
  rw [Fil.box_step]
  refine le_iInf₂ fun c hc => (joinFil_step_le hv).2 fun i => ?_
  have split : (z ⊞₂ y i).step (b - β i) ≤ ⨆ a, z.step a ⊓ (y i).step (c - β i - a) := by
    rw [Fil.box_step]
    exact iInf₂_le (c - β i) (sub_lt_sub_right (Set.mem_Iio.1 hc) (β i))
  refine (col_mono _ split).trans ((FiniteLengthSystem.map_iSup _ _).trans_le (iSup_mono fun a => ?_))
  refine (col_inf_le _ _ _).trans (inf_le_inf_left _ ?_)
  rw [sub_right_comm]
  exact (joinFil_step_le hv).1 le_rfl i

omit [Fintype κ] in
theorem colSpan_gr_le (d : Degen M M') (U : κ → M.Sub Unit) :
    colSpan v (fun i => d.gr Unit (U i)) ≤ d.gr ρ (colSpan v U) :=
  colSpan_le fun i => (d.map_le _ (U i)).trans ((d.gr ρ).mono (col_le_colSpan v U i))

omit [Fintype κ] in
theorem length_colSpan_gr_le (d : Degen M M') (U : κ → M.Sub Unit) :
    lg (colSpan v fun i => d.gr Unit (U i)) ≤ lg (colSpan v U) :=
  (length_mono₃ (colSpan_gr_le d U)).trans_eq (d.lengthGr ρ _)

theorem grMap_map_le {ι : Type} [Fintype ι] (C : M.FChain) {t : Matrix ρ ι K}
    (onto : ∀ N : FiniteLengthSystem.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) : C.grMap ρ (S.map t) ≤ (C.grMap ι S).map t := by
  obtain ⟨φ, -, hφ⟩ := C.exists_piecesHom
  rw [← hφ, ← hφ]
  refine (φ.mono ((PP.piSub_le.2 fun j => ?_).trans_eq (PP.piSub_map t _))).trans_eq (φ.app_map t _)
  rcases h j.castSucc with hj | hj
  · have top : subquotientRestrict (C.step_le j) ι S = ⊤ := by
      rw [← top_le_iff, ← subquotientRestrict_top (C.step_le j) ι, subquotientRestrict_le_iff, top_inf_eq]
      exact le_sup_of_le_left (le_inf hj le_rfl)
    exact le_top.trans_eq ((onto _).symm.trans (by rw [top]))
  · exact (subquotientRestrict_map _ t hj).le

theorem length_colSpan_grMap [DecidableEq ρ] (hv : HasUnits v) (C : M.FChain) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    lg (colSpan v fun i => C.grMap Unit (U i)) = lg (colSpan v U) := by
  refine le_antisymm (length_colSpan_gr_le C.degen U) ((C.degen.lengthGr ρ _).ge.trans (length_mono₃ ?_))
  have image : ∀ {N : FiniteLengthSystem.{u} K} (V : κ → N.Sub Unit),
      colSpan v V = (PP.Sub.pi V).map (Matrix.of fun j (p : Unit × κ) => (v j p.2 : K)) :=
    fun V => iSup_col (intCastMatrix₂ K v) V
  have pow : ∀ c : M.Sub Unit, c.pow (Unit × κ) = PP.Sub.pi fun _ => c := fun c =>
    PP.Sub.ext fun x => by
      rw [mem_pow, mem_pi]
      exact ⟨fun hx i => hx ((), i), fun hx p => hx p.2⟩
  rw [image, image]
  refine (grMap_map_le C (fun N => ?_) fun j => ?_).trans_eq (congrArg _ (C.degen.gr_pi U))
  · rw [← pi_top, ← image]
    exact colSpan_top hv
  · rw [pow]
    exact (h j).imp pi_mono pi_mono

theorem length_colSpan_sub_grMap_le [DecidableEq ρ] (hv : HasUnits v) (C : M.FChain) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    lg (colSpan v U) - lg (colSpan v fun i => C.grMap Unit (U i)) ≤ Fintype.card κ * (lg A - lg B) := by
  have up : lg (colSpan v U) - lg (colSpan v fun _ => B) ≤ Fintype.card κ * (lg A - lg B) := by
    refine (length_colSpan_sub_le v U _ hB).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => sub_le_sub_right (length_mono₃ (hA i)) _
  have keep := length_colSpan_grMap hv C (U := fun _ => B) fun j => (h j).imp (fun l _ => l) fun l _ => l
  have low : lg (colSpan v fun _ => C.grMap Unit B) ≤ lg (colSpan v fun i => C.grMap Unit (U i)) :=
    length_mono₃ (colSpan_mono v fun i => (C.grMap Unit).mono (hB i))
  linarith

end AbcFoundations.Degeneration
