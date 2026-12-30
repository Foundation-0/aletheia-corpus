module

public import AbcConjecture.Foundations.HadamardValuedLattices.ChainGraded.Degenerations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace ChainGraded
open PP PP.Sub FiniteLengthSystem HCone
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (C : M.FChain)

def graded (Y : Fin C.n → M.Sub ι) : C.gr.Sub ι := Len.res C.pi_le (rel_ne_top _ _) (blk Y)

theorem lift_graded {Y : Fin C.n → M.Sub ι} (hb : ∀ j, (C.c j.succ).pow ι ≤ Y j)
    (ha : ∀ j, Y j ≤ (C.c j.castSucc).pow ι) : lift C (graded C Y) = blk Y :=
  (Len.lift_res _).trans (by
    rw [rows_pi, rows_pi, inf_eq_left.2 (blk_mono ha), sup_eq_left.2 (blk_mono hb)])

theorem lift_gr_map (t : Matrix κ ι R) (X : C.gr.Sub ι) : lift C (X.map t) =
    (lift C X).map (kron _ t) ⊔ blk fun j : Fin C.n => (C.c j.succ).pow κ :=
  (lift_map t X).trans (congrArg _ (rows_pi _))

theorem lift_gr_comap (t : Matrix κ ι R) (X : C.gr.Sub κ) : lift C (X.comap t) =
    (lift C X).comap (kron _ t) ⊓ blk fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  (lift_comap t X).trans (congrArg _ (rows_pi _))

abbrev pc (j : Fin C.n) : FiniteLengthSystem.{u} R := M.subquotientSystem _ _ (step_le C j)

def ofPieces (S : ∀ j, (pc C j).Sub ι) : C.gr.Sub ι := graded C fun j => above (S j)

theorem lift_ofPieces (S : ∀ j, (pc C j).Sub ι) : lift C (ofPieces C S) = blk fun j => above (S j) :=
  lift_graded C (fun j => pow_le_above (S j)) fun j => above_le_pow (S j)

theorem ofPieces_inf (S T : ∀ j, (pc C j).Sub ι) : ofPieces C (S ⊓ T) = ofPieces C S ⊓ ofPieces C T :=
  lift_ext (by simp only [lift_inf, lift_ofPieces, Pi.inf_apply, above_inf, blk_inf])

theorem ofPieces_sup (S T : ∀ j, (pc C j).Sub ι) : ofPieces C (S ⊔ T) = ofPieces C S ⊔ ofPieces C T :=
  lift_ext (by simp only [lift_sup, lift_ofPieces, Pi.sup_apply, above_sup, blk_sup])

theorem ofPieces_top : ofPieces C (⊤ : ∀ j, (pc C j).Sub ι) = ⊤ :=
  lift_ext (by simp only [lift_top, lift_ofPieces, Pi.top_apply, above_top])

theorem ofPieces_bot : ofPieces C (⊥ : ∀ j, (pc C j).Sub ι) = ⊥ :=
  lift_ext (by simp only [lift_bot, lift_ofPieces, Pi.bot_apply, above_bot])

theorem ofPieces_map (t : Matrix κ ι R) (S : ∀ j, (pc C j).Sub ι) :
    ofPieces C (fun j => (S j).map t) = (ofPieces C S).map t :=
  lift_ext (by simp only [lift_gr_map, lift_ofPieces, above_map, blk_sup, blk_map])

theorem ofPieces_comap (t : Matrix κ ι R) (S : ∀ j, (pc C j).Sub κ) :
    ofPieces C (fun j => (S j).comap t) = (ofPieces C S).comap t :=
  lift_ext (by simp only [lift_gr_comap, lift_ofPieces, above_comap, blk_inf, blk_comap])

theorem length_ofPieces (S : ∀ j, (pc C j).Sub ι) : lg (ofPieces C S) = ∑ j, lg (S j) := by
  simp only [length_of_lift_eq_blockSum C (lift_ofPieces C S), length_eq_length_above_sub]

theorem ofPieces_subquotientRestrict (S : M.Sub ι) : ofPieces C (fun j => subquotientRestrict (step_le C j) ι S) = C.grMap ι S :=
  lift_ext (by simp only [lift_ofPieces, above_subquotientRestrict, lift_grMap]; rfl)

theorem exists_hom_pi {J : Type} {P : J → PP.{u} R} {N : PP.{u} R}
    (ψ : ∀ (ι : Type) [Fintype ι], (∀ j, (P j).Sub ι) → N.Sub ι)
    (inf : ∀ ι [Fintype ι] S T, ψ ι (S ⊓ T) = ψ ι S ⊓ ψ ι T) (sup : ∀ ι [Fintype ι] S T, ψ ι (S ⊔ T) = ψ ι S ⊔ ψ ι T)
    (top : ∀ ι [Fintype ι], ψ ι ⊤ = ⊤) (bot : ∀ ι [Fintype ι], ψ ι ⊥ = ⊥)
    (map : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S, ψ κ (fun j => Sub.map t (S j)) = (ψ ι S).map t)
    (comap : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S,
      ψ ι (fun j => Sub.comap t (S j)) = (ψ κ S).comap t) :
    ∃ φ : (PP.pi P).Hom N, ∀ ι [Fintype ι] S, φ.app ι (piSub S) = ψ ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => ψ ι (piComp A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_,
    fun t A => ?_⟩, fun ι _ S => congrArg (ψ ι) (piComp_piSub S)⟩
  · rw [← sup, ← piSub_piComp A, ← piSub_piComp B, ← piSub_sup]; simp only [piComp_piSub]
  · dsimp only
    rw [← inf, ← piSub_piComp A, ← piSub_piComp B, ← piSub_inf]; simp only [piComp_piSub]
  · dsimp only
    rw [← piSub_top, piComp_piSub, top]
  · dsimp only
    rw [← piSub_bot, piComp_piSub, bot]
  · change ψ _ (piComp (A.map t)) = (ψ _ (piComp A)).map t
    rw [← map, ← piSub_piComp A, ← piSub_map]; simp only [piComp_piSub]
  · change ψ _ (piComp (A.comap t)) = (ψ _ (piComp A)).comap t
    rw [← comap, ← piSub_piComp A, ← piSub_comap]; simp only [piComp_piSub]

theorem length_eq_sum_piComp {J : Type} [Fintype J] {P : J → FiniteLengthSystem.{u} R} (A : (FiniteLengthSystem.pi P).Sub ι) :
    lg A = ∑ j, lg (M := P j) (piComp A j) := by
  have bot : piComp (N := fun j => (P j).toPP) (⊥ : (FiniteLengthSystem.pi P).Sub ι) = ⊥ :=
    (congrArg piComp piSub_bot.symm).trans (piComp_piSub _)
  refine (ENNReal.toReal_sum fun j _ => rel_ne_top _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (fun B => ((P j).rel (piComp A j) B).toReal) (congrFun bot j)

theorem exists_piecesHom : ∃ φ : (FiniteLengthSystem.pi fun j => M.subquotientSystem _ _ (step_le C j)).toPP.Hom C.gr.toPP, PreservesLength φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (piSub fun j => subquotientRestrict (step_le C j) ι S) = C.grMap ι S := by
  obtain ⟨φ, hφ⟩ := exists_hom_pi (P := fun j => (pc C j).toPP) (N := C.gr.toPP) (fun ι _ => ofPieces C)
    (fun _ _ => ofPieces_inf C) (fun _ _ => ofPieces_sup C) (fun _ _ => ofPieces_top C) (fun _ _ => ofPieces_bot C)
    (fun _ _ _ _ => ofPieces_map C) fun _ _ _ _ => ofPieces_comap C
  refine ⟨φ, fun ι _ A => ?_, fun ι _ S => (hφ ι _).trans (ofPieces_subquotientRestrict C S)⟩
  have e : φ.app ι A = ofPieces C (piComp A) := (congrArg _ (piSub_piComp A).symm).trans (hφ ι _)
  exact (congrArg lg e).trans ((length_ofPieces C _).trans (length_eq_sum_piComp A).symm)
end ChainGraded

end AbcFoundations
