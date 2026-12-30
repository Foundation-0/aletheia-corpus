module

public import AbcConjecture.Foundations.HadamardValuedLattices.Subquotients
import AbcConjecture.Foundations.HadamardValuedLattices.Subquotients.Powers
import AbcConjecture.Foundations.HadamardValuedLattices.ChainGraded.GradedPieces
import AbcConjecture.Foundations.HadamardValuedLattices.ChainGraded.Degenerations
import AbcConjecture.Foundations.HadamardValuedLattices.ChainGraded.Endomorphisms

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace FiniteLengthSystem
variable {R : Type} [CommRing R] {M N : FiniteLengthSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
open HCone
namespace Degen
variable (d : Degen M N)
@[simp] theorem fil_step (x : M.F) (a : ℝ) : (d.fil x).step a = d.gr Unit (x.step a) := rfl
include d in
theorem mass : N.mass = M.mass := by rw [FiniteLengthSystem.mass, ← d.gr_top, d.lengthGr, FiniteLengthSystem.mass]
theorem gr_bot : d.gr ι ⊥ = ⊥ := Fil.map_bot_of_val _ (d.lengthGr ι)
theorem gr_map_of_inv [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : d.gr κ (A.map t) = (d.gr ι A).map t := ChainGraded.gr_map_of_inv d h' A
theorem gr_pi {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.gr (ι × J) (PP.Sub.pi A) = PP.Sub.pi fun j => d.gr ι (A j) := ChainGraded.gr_pi d A
theorem fil_lip : LipschitzWith 1 d.fil := Fil.mapVal_lip _ (d.lengthGr Unit) (d.gr_top Unit)
theorem inner_le_inner_degeneration₂ (x y : M.F) : ip x y ≤ ip (d.fil x) (d.fil y) := (Fil.inner_le_mapVal _ _ _ x y).1
theorem nrm_fil (x : M.F) : nrm (d.fil x) = nrm x := (Fil.inner_le_mapVal _ _ _ x x).2
theorem law_fil (x : M.F) : (d.fil x).law = x.law := Fil.law_mapVal _ _ _ x
theorem mean_fil (x : M.F) : (d.fil x).mean = x.mean := Fil.mean_mapVal _ _ _ x
theorem fil_smul (t : ℝ≥0) (x : M.F) : d.fil (t • x) = t • d.fil x := Fil.mapVal_smul _ _ _ t x
theorem fil_zero : d.fil 0 = 0 := Fil.mapVal_zero _ _ _
theorem fil_box {x y : M.F} (h : ip (d.fil x) (d.fil y) = ip x y) : d.fil (x ⊞₂ y) = d.fil x ⊞₂ d.fil y :=
  Fil.mapVal_box _ _ _ x y h
theorem fil_opp {x x' : M.F} (h : Fil.Opp x x') (e : dist (d.fil x) (d.fil x') = dist x x') :
    Fil.Opp (d.fil x) (d.fil x') := h.mapVal _ _ _ e
end Degen

namespace FChain
variable (C : M.FChain)
theorem step_le (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ
theorem length_grMap_inf (S T : M.Sub ι) : lg (C.grMap ι S ⊓ C.grMap ι T) =
    ∑ j, lg (subquotientRestrict (C.step_le j) ι S ⊓ subquotientRestrict (C.step_le j) ι T) := ChainGraded.length_grMap_inf₃ C S T
theorem exists_piecesHom : ∃ φ : (FiniteLengthSystem.pi fun j => M.subquotientSystem _ _ (C.step_le j)).toPP.Hom C.gr.toPP, PreservesLength φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (PP.piSub fun j => subquotientRestrict (C.step_le j) ι S) = C.grMap ι S :=
  ChainGraded.exists_piecesHom C
theorem exists_act {G : Type} [Group G] (a : Act G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : Act G C.gr, C.degen.DegenerationEquivariant a b ∧
      ∀ g ι [Fintype ι] S, Len.lift ((b.hom g).app ι S) = (a.hom g).app _ (Len.lift S) :=
  ChainGraded.exists_act C a h
theorem opp_grFil {n n' : M.F} (h : Fil.Opp n n') (hc : ∀ j, Fil.KeepsSub n n' (C.c j)) :
    Fil.Opp (C.grFil n) (C.grFil n') := ChainGraded.opp_grFil C h hc
end FChain

section Subq
variable {b a : M.Sub Unit} (h : b ≤ a)
@[simp] theorem subquotientFiltration_step (x : M.F) (c : ℝ) : (subquotientFiltration h x).step c = subquotientRestrict h Unit (x.step c) := rfl
theorem subquotientRestrict_surjective : Function.Surjective (subquotientRestrict h ι) := fun T => ⟨_, TateTwistSubquotients.subquotientRestrict_above T⟩
theorem subquotientRestrict_le_iff {S T : M.Sub ι} :
    subquotientRestrict h ι S ≤ subquotientRestrict h ι T ↔ S ⊓ a.pow ι ≤ T ⊓ a.pow ι ⊔ b.pow ι := by
  rw [← TateTwistSubquotients.above_le, TateTwistSubquotients.above_subquotientRestrict, TateTwistSubquotients.above_subquotientRestrict, sup_le_iff, and_iff_left le_sup_right]
theorem subquotientRestrict_inf {S T : M.Sub ι} (hT : b.pow ι ≤ T) :
    subquotientRestrict h ι (S ⊓ T) = subquotientRestrict h ι S ⊓ subquotientRestrict h ι T := by
  have hb : b.pow ι ≤ T ⊓ a.pow ι := le_inf hT (PP.Sub.pow_mono h)
  refine TateTwistSubquotients.above_injective ?_
  rw [TateTwistSubquotients.above_inf, TateTwistSubquotients.above_subquotientRestrict, TateTwistSubquotients.above_subquotientRestrict, TateTwistSubquotients.above_subquotientRestrict, sup_eq_left.2 hb, sup_comm (S ⊓ _),
    sup_inf_assoc_of_le _ hb, ← inf_inf_distrib_right, sup_comm]
theorem subquotientRestrict_sup {S T : M.Sub ι} (hT : T ≤ a.pow ι) :
    subquotientRestrict h ι (S ⊔ T) = subquotientRestrict h ι S ⊔ subquotientRestrict h ι T := by
  refine TateTwistSubquotients.above_injective ?_
  rw [TateTwistSubquotients.above_sup, TateTwistSubquotients.above_subquotientRestrict, TateTwistSubquotients.above_subquotientRestrict, TateTwistSubquotients.above_subquotientRestrict, ← sup_sup_distrib_right,
    inf_eq_left.2 hT, sup_comm S, sup_inf_assoc_of_le _ hT, sup_comm T]
theorem subquotientRestrict_map_le (t : Matrix κ ι R) (S : M.Sub ι) : (subquotientRestrict h ι S).map t ≤ subquotientRestrict h κ (S.map t) := by
  rw [← TateTwistSubquotients.above_le, TateTwistSubquotients.above_map, TateTwistSubquotients.above_subquotientRestrict, TateTwistSubquotients.above_subquotientRestrict]
  exact sup_le (TateTwistSubquotients.piece_map_le t S a b) le_sup_right
theorem subquotientRestrict_map (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ≤ a.pow ι) :
    subquotientRestrict h κ (S.map t) = (subquotientRestrict h ι S).map t := by
  refine le_antisymm ?_ (subquotientRestrict_map_le h t S)
  rw [← TateTwistSubquotients.above_le, TateTwistSubquotients.above_map, TateTwistSubquotients.above_subquotientRestrict, TateTwistSubquotients.above_subquotientRestrict, inf_eq_left.2 hS]
  exact sup_le_sup_right (inf_le_left.trans (PP.Sub.map_mono t le_sup_left)) _
theorem law2_subquotientFiltration (x y : M.F) : haveI : Fact (b ≤ a) := ⟨h⟩
    Fil.law2 (subquotientFiltration h x) (subquotientFiltration h y) = Fil.law2 (Fil.res b a x) (Fil.res b a y) := by
  have : Fact (b ≤ a) := ⟨h⟩
  rw [TateTwistSubquotients.subquotientFiltration_eq, TateTwistSubquotients.subquotientFiltration_eq]
  exact Fil.law2_mapVal _ _ _ (TateTwistSubquotients.iccIso h).map_inf _ _
theorem subquotientFiltration_lip : LipschitzWith 1 (subquotientFiltration h) :=
  .mk_one fun x y => (Fil.dist_mapLip_le (subquotientRestrict h Unit) 1 _ _ _ x y).trans_eq (by simp)
end Subq
end FiniteLengthSystem

end AbcFoundations
