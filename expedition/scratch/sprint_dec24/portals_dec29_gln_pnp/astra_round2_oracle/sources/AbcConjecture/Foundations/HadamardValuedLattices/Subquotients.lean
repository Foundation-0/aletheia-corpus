module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationAction
import AbcConjecture.Foundations.HadamardValuedLattices.Subquotients.InducedLengths
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGradings

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace FiniteLengthSystem
variable {R : Type} [CommRing R]
theorem isPreLen_rescale (M : FiniteLengthSystem.{u} R) (c : ℝ≥0) : IsPreLen M.toPP fun A B => c * M.rel A B :=
  TateTwistSubquotients.isPreLen_rescale M.toPreLen c
theorem isFLen_rescale (M : FiniteLengthSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) :
    IsFLen (PreLen.of M.toPP (fun A B => c * M.rel A B) (isPreLen_rescale M c)) :=
  TateTwistSubquotients.isFLen_rescale M c hc _
def rescale (M : FiniteLengthSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) : FiniteLengthSystem.{u} R :=
  FiniteLengthSystem.of (PreLen.of M.toPP (fun A B => c * M.rel A B) (isPreLen_rescale M c)) (isFLen_rescale M c hc)
theorem length_rescale₂ (M : FiniteLengthSystem.{u} R) (c : ℝ≥0) (hc : c ≠ 0) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    lg (M := M.rescale c hc) S = c * lg S := ENNReal.toReal_mul
end FiniteLengthSystem

namespace Len
variable {R : Type} [CommRing R] (M : Len.{u} R) {κ : Type} [Fintype κ] (A B : M.toPP.Sub κ) (hBA : B ≤ A)
theorem isPreLen_sq : IsPreLen (PP.sq A B hBA) fun S T =>
    M.rel (⟨PP.liftSq A B S.1, S.2⟩ : M.toPP.Sub (_ × κ)) ⟨PP.liftSq A B T.1, T.2⟩ :=
  TateTwistSubquotients.isPreLen_sq M.toPreLen A B hBA
theorem isFLen_sq (h : M.rel A B ≠ ∞) : IsFLen (PreLen.of (PP.sq A B hBA) (fun S T =>
    M.rel (⟨PP.liftSq A B S.1, S.2⟩ : M.toPP.Sub (_ × κ)) ⟨PP.liftSq A B T.1, T.2⟩) (isPreLen_sq M A B hBA)) :=
  TateTwistSubquotients.isFLen_sq M A B hBA h _
def sq (h : M.rel A B ≠ ∞) : FiniteLengthSystem.{u} R := FiniteLengthSystem.of (PreLen.of (PP.sq A B hBA) (fun S T =>
    M.rel (⟨PP.liftSq A B S.1, S.2⟩ : M.toPP.Sub (_ × κ)) ⟨PP.liftSq A B T.1, T.2⟩) (isPreLen_sq M A B hBA))
  (isFLen_sq M A B hBA h)
variable {M A B hBA} {h : M.rel A B ≠ ∞} {ι ι' : Type} [Fintype ι] [Fintype ι']
def lift (S : (M.sq A B hBA h).Sub ι) : M.toPP.Sub (ι × κ) := PP.sqLift (hBA := hBA) S
def res (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (X : M.toPP.Sub (ι × κ)) : (M.sq A B hBA h).Sub ι := PP.sqRes hBA X
theorem rel_sq (S T : (M.sq A B hBA h).Sub ι) : (M.sq A B hBA h).rel S T = M.rel (lift S) (lift T) := rfl
theorem lift_le {S T : (M.sq A B hBA h).Sub ι} : lift S ≤ lift T ↔ S ≤ T := PP.sqLift_le
theorem lift_injective : Function.Injective (lift : (M.sq A B hBA h).Sub ι → _) :=
  fun _ _ e => le_antisymm (lift_le.1 e.le) (lift_le.1 e.ge)
theorem lift_inf (S T : (M.sq A B hBA h).Sub ι) : lift (S ⊓ T) = lift S ⊓ lift T := PP.sqLift_inf S T
theorem lift_sup (S T : (M.sq A B hBA h).Sub ι) : lift (S ⊔ T) = lift S ⊔ lift T := PP.sqLift_sup S T
theorem lift_top : lift (⊤ : (M.sq A B hBA h).Sub ι) = A.rows ι := PP.sqLift_top
theorem lift_bot : lift (⊥ : (M.sq A B hBA h).Sub ι) = B.rows ι := PP.sqLift_bot
open Classical in
theorem lift_map (t : Matrix ι' ι R) (S : (M.sq A B hBA h).Sub ι) : lift (S.map t : (M.sq A B hBA h).Sub ι') =
    (lift S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.rows ι' := PP.sqLift_map t S
open Classical in
theorem lift_comap (t : Matrix ι' ι R) (S : (M.sq A B hBA h).Sub ι') : lift (S.comap t : (M.sq A B hBA h).Sub ι) =
    (lift S).comap (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.rows ι := PP.sqLift_comap t S
theorem lift_res (X : M.toPP.Sub (ι × κ)) : lift (res hBA h X) = X ⊓ A.rows ι ⊔ B.rows ι := PP.sqLift_sqRes X
theorem res_mono {X Y : M.toPP.Sub (ι × κ)} (l : X ≤ Y) : res hBA h X ≤ res hBA h Y := PP.sqRes_mono l
theorem length_subquotient_eq_rel (S : (M.sq A B hBA h).Sub ι) : FiniteLengthSystem.lg S = (M.rel (lift S) (B.rows ι)).toReal := by
  rw [FiniteLengthSystem.lg, rel_sq, lift_bot]
end Len

namespace FiniteLengthSystem
variable {R : Type} [CommRing R] (M : FiniteLengthSystem.{u} R)
structure FChain where
  n : ℕ
  c : Fin (n + 1) → M.Sub Unit
  anti : Antitone c
  first : c 0 = ⊤
  last : c (Fin.last n) = ⊥
variable {M}
theorem FChain.pi_le (C : M.FChain) : (PP.Sub.pi fun j : Fin C.n => C.c j.succ) ≤
    PP.Sub.pi fun j : Fin C.n => C.c j.castSucc := PP.Sub.pi_mono fun j => C.anti j.castSucc_le_succ
def FChain.gr (C : M.FChain) : FiniteLengthSystem.{u} R :=
  M.toLen.sq (PP.Sub.pi fun j : Fin C.n => C.c j.castSucc) (PP.Sub.pi fun j : Fin C.n => C.c j.succ) C.pi_le
    (rel_ne_top _ _)
private def FChain.pieces (C : M.FChain) {ι : Type} [Fintype ι] (S : M.Sub ι) : M.Sub (ι × Unit × Fin C.n) :=
  TateTwistSubquotients.blk fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
private theorem FChain.lift_res_pieces (C : M.FChain) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    Len.lift (Len.res C.pi_le (rel_ne_top _ _) (C.pieces S)) = C.pieces S := by
  refine TateTwistSubquotients.sqLift_sqRes_of_le ?_ ?_ <;> rw [← TateTwistSubquotients.blk_pow] <;> refine TateTwistSubquotients.blk_mono fun j => ?_
  · exact le_sup_right
  · exact sup_le inf_le_right (PP.Sub.pow_mono (C.anti j.castSucc_le_succ))
private theorem FChain.rel_pieces (C : M.FChain) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (M.rel (C.pieces S) ((PP.Sub.pi fun j : Fin C.n => C.c j.succ).rows ι)).toReal = lg S := by
  have piece := fun j : Fin C.n => TateTwistSubquotients.toReal_rel_piece S (PP.Sub.pow_mono (ι := ι) (C.anti j.castSucc_le_succ))
  have h₁ := Fin.sum_univ_castSucc fun j => lg (S ⊓ (C.c j).pow ι)
  have h₂ := Fin.sum_univ_succ fun j => lg (S ⊓ (C.c j).pow ι)
  rw [C.last, PP.Sub.pow_bot, inf_bot_eq, length_bot₂] at h₁
  rw [C.first, PP.Sub.pow_top, inf_top_eq] at h₂
  rw [← TateTwistSubquotients.blk_pow, pieces, TateTwistSubquotients.rel_blk, ENNReal.toReal_sum fun _ _ => rel_ne_top _ _]
  simp only [piece, Finset.sum_sub_distrib]
  linarith
theorem FChain.exists_grMap (C : M.FChain) (ι : Type) [Fintype ι] : ∃ f : M.Sub ι →o C.gr.Sub ι,
    (∀ S, val (f S) = val S) ∧ f ⊤ = ⊤ ∧ ∀ S (x : ι × Unit × Fin C.n → M.W),
      x ∈ PP.liftSq _ _ (f S).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
        (S ⊓ PP.Sub.pow ι (C.c j.castSucc) ⊔ PP.Sub.pow ι (C.c j.succ)).1 := by
  refine ⟨⟨fun S => Len.res C.pi_le (rel_ne_top _ _) (C.pieces S), fun S T h => Len.res_mono <|
    TateTwistSubquotients.blk_mono fun j => sup_le_sup_right (inf_le_inf_right _ h) _⟩, fun S => ?_, ?_, fun S x => ?_⟩
  · exact (Len.length_subquotient_eq_rel _).trans ((congrArg (fun X => (M.rel X _).toReal) (C.lift_res_pieces S)).trans (C.rel_pieces S))
  · refine Len.lift_injective ((C.lift_res_pieces ⊤).trans (Eq.trans ?_ Len.lift_top.symm))
    rw [← TateTwistSubquotients.blk_pow]
    exact congrArg TateTwistSubquotients.blk (funext fun j => by
      rw [top_inf_eq, sup_eq_left.2 (PP.Sub.pow_mono (C.anti j.castSucc_le_succ))])
  · exact (congrArg (x ∈ ·.1) (C.lift_res_pieces S)).to_iff.trans TateTwistSubquotients.mem_blk
def FChain.grMap (C : M.FChain) (ι : Type) [Fintype ι] : M.Sub ι →o C.gr.Sub ι := (C.exists_grMap ι).choose
def FChain.grFil (C : M.FChain) (x : M.F) : C.gr.F :=
  Fil.mapVal (C.grMap Unit) (C.exists_grMap Unit).choose_spec.1 (C.exists_grMap Unit).choose_spec.2.1 x
theorem FChain.mem_grMap (C : M.FChain) {ι : Type} [Fintype ι] (S : M.Sub ι) (x : ι × Unit × Fin C.n → M.W) :
    x ∈ (Len.lift (C.grMap ι S)).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
      (S ⊓ PP.Sub.pow ι (C.c j.castSucc) ⊔ PP.Sub.pow ι (C.c j.succ)).1 := (C.exists_grMap ι).choose_spec.2.2 S x
private theorem FChain.lift_grMap (C : M.FChain) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    Len.lift (C.grMap ι S) = C.pieces S := PP.Sub.ext fun x => (C.mem_grMap S x).trans TateTwistSubquotients.mem_blk.symm
theorem FChain.map_grMap_le (C : M.FChain) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι) :
    (C.grMap ι A).map t ≤ C.grMap κ (A.map t) := by
  refine Len.lift_le.1 ((Len.lift_map t _).trans_le (sup_le ?_ (TateTwistSubquotients.rows_le_sqLift _)))
  rw [C.lift_grMap, C.lift_grMap]
  exact (TateTwistSubquotients.blk_map_le t _).trans (TateTwistSubquotients.blk_mono fun j => TateTwistSubquotients.piece_map_le t A _ _)
theorem FChain.grMap_comap_le (C : M.FChain) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ) :
    C.grMap ι (B.comap t) ≤ (C.grMap κ B).comap t :=
  PP.Sub.map_le_iff.1 ((C.map_grMap_le t _).trans ((C.grMap κ).mono (PP.Sub.map_comap_le t B)))
theorem FChain.grMap_oplus (C : M.FChain) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    C.grMap (ι ⊕ κ) (A.oplus B) = (C.grMap ι A).oplus (C.grMap κ B) := by
  refine Len.lift_injective (PP.Sub.ext fun x => (C.mem_grMap _ x).trans (Iff.trans ?_ TateTwistSubquotients.mem_sqLift_oplus.symm))
  refine Iff.trans ?_ (and_congr (C.mem_grMap A _) (C.mem_grMap B _)).symm
  simp only [TateTwistSubquotients.piece_oplus, PP.Sub.mem_oplus, forall_and]
end FiniteLengthSystem

namespace FiniteLengthSystem
variable {R : Type} [CommRing R]
open HCone
structure Degen (M N : FiniteLengthSystem.{u} R) where
  gr : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  lengthGr : ∀ ι [Fintype ι] (A : M.Sub ι), lg (gr ι A) = lg A
  gr_top : ∀ ι [Fintype ι], gr ι ⊤ = ⊤
  map_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), (gr ι A).map t ≤ gr κ (A.map t)
  le_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    gr ι (B.comap t) ≤ (gr κ B).comap t
  gr_oplus : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ),
    gr (ι ⊕ κ) (A.oplus B) = (gr ι A).oplus (gr κ B)
def Degen.fil {M N : FiniteLengthSystem.{u} R} (d : Degen M N) (x : M.F) : N.F :=
  Fil.mapVal (d.gr Unit) (d.lengthGr Unit) (d.gr_top Unit) x
structure IsGrAlong {M N : FiniteLengthSystem.{u} R} (d : Degen M N) (V : M.F) (V' : N.F) : Prop where
  opp : Fil.Opp (d.fil V) V'
  keeps : ∀ x, Fil.Keeps (d.fil V) V' (d.fil x)
  ip_eq : ∀ x, ip (d.fil x) (d.fil V) = ip x V
  dist_eq : ∀ x y, Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop (𝓝 (dist (d.fil x) (d.fil y)))
def FChain.degen {M : FiniteLengthSystem.{u} R} (C : M.FChain) : Degen M C.gr where
  gr ι _ := C.grMap ι
  lengthGr ι _ := (C.exists_grMap ι).choose_spec.1
  gr_top ι _ := (C.exists_grMap ι).choose_spec.2.1
  map_le := C.map_grMap_le
  le_comap := C.grMap_comap_le
  gr_oplus := C.grMap_oplus
theorem FChain.degen_fil {M : FiniteLengthSystem.{u} R} (C : M.FChain) (x : M.F) : C.degen.fil x = C.grFil x := rfl
def Degen.comp {M N P : FiniteLengthSystem.{u} R} (e : Degen N P) (d : Degen M N) : Degen M P where
  gr ι _ := (e.gr ι).comp (d.gr ι)
  lengthGr ι _ A := (e.lengthGr ι _).trans (d.lengthGr ι A)
  gr_top ι _ := by simp [d.gr_top, e.gr_top]
  map_le t A := (e.map_le t _).trans ((e.gr _).mono (d.map_le t A))
  le_comap t B := ((e.gr _).mono (d.le_comap t B)).trans (e.le_comap t _)
  gr_oplus A B := by simp [d.gr_oplus, e.gr_oplus]
theorem Degen.comp_fil {M N P : FiniteLengthSystem.{u} R} (e : Degen N P) (d : Degen M N) (x : M.F) :
    (e.comp d).fil x = e.fil (d.fil x) := rfl
def Degen.DegenerationEquivariant {M N : FiniteLengthSystem.{u} R} (d : Degen M N) {G : Type} [Group G] (a : Act G M) (b : Act G N) : Prop :=
  ∀ g ι [Fintype ι] (A : M.Sub ι), d.gr ι ((a.hom g).app ι A) = (b.hom g).app ι (d.gr ι A)

def subquotientSystem (M : FiniteLengthSystem.{u} R) (b a : M.Sub Unit) (h : b ≤ a) : FiniteLengthSystem.{u} R := M.toLen.sq a b h (rel_ne_top _ _)
theorem isPreLen_pi {J : Type} [Fintype J] (M : J → FiniteLengthSystem.{u} R) : IsPreLen (PP.pi fun j => (M j).toPP)
    fun A B => ∑ j, (M j).rel (PP.piComp A j) (PP.piComp B j) := TateTwistSubquotients.isPreLen_pi M
theorem isFLen_pi {J : Type} [Fintype J] (M : J → FiniteLengthSystem.{u} R) : IsFLen (PreLen.of (PP.pi fun j => (M j).toPP)
    (fun A B => ∑ j, (M j).rel (PP.piComp A j) (PP.piComp B j)) (isPreLen_pi M)) := TateTwistSubquotients.isFLen_pi M _
def pi {J : Type} [Fintype J] (M : J → FiniteLengthSystem.{u} R) : FiniteLengthSystem.{u} R := FiniteLengthSystem.of (PreLen.of (PP.pi fun j => (M j).toPP)
    (fun A B => ∑ j, (M j).rel (PP.piComp A j) (PP.piComp B j)) (isPreLen_pi M)) (isFLen_pi M)
def subquotientRestrict {M : FiniteLengthSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    M.Sub ι →o (M.subquotientSystem b a h).Sub ι where
  toFun S := Len.res h (rel_ne_top _ _) (S.comap (sel R fun i => (i, ())))
  monotone' _ _ l := Len.res_mono (PP.Sub.comap_mono _ l)
private theorem lift_subquotientRestrict {M : FiniteLengthSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    Len.lift (subquotientRestrict h ι S) = TateTwistSubquotients.up ι (S ⊓ a.pow ι ⊔ b.pow ι) := TateTwistSubquotients.sqLift_sqRes_up h S
theorem length_subquotientRestrict {M : FiniteLengthSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    lg (subquotientRestrict h ι S) = lg (S ⊓ a.pow ι) - lg (S ⊓ b.pow ι) := by
  refine (Len.length_subquotient_eq_rel _).trans ?_
  rw [lift_subquotientRestrict, ← TateTwistSubquotients.up_pow, TateTwistSubquotients.rel_up, TateTwistSubquotients.toReal_rel_piece S (PP.Sub.pow_mono h)]
theorem subquotientRestrict_lip {M : FiniteLengthSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (S T : M.Sub Unit) (l : T ≤ S) :
    val (subquotientRestrict h Unit S) - val (subquotientRestrict h Unit T) ≤ 1 * (val S - val T) := by
  have h₁ := ValLat.rel_inf_le S T (a.pow Unit)
  have h₂ : lg (T ⊓ b.pow Unit) ≤ lg (S ⊓ b.pow Unit) := length_mono₂ (inf_le_inf_right _ l)
  rw [ValLat.rel, ValLat.rel, inf_eq_right.2 l, inf_eq_right.2 (inf_le_inf_right _ l)] at h₁
  simp only [val_eq_length, length_subquotientRestrict] at h₁ ⊢
  linarith
theorem subquotientRestrict_top {M : FiniteLengthSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    subquotientRestrict h ι ⊤ = ⊤ := by
  refine Len.lift_injective ((lift_subquotientRestrict h ⊤).trans (Eq.trans ?_ Len.lift_top.symm))
  rw [top_inf_eq, sup_eq_left.2 (PP.Sub.pow_mono h), TateTwistSubquotients.up_pow]
theorem subquotientRestrict_bot {M : FiniteLengthSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    subquotientRestrict h ι ⊥ = ⊥ := by
  refine Len.lift_injective ((lift_subquotientRestrict h ⊥).trans (Eq.trans ?_ Len.lift_bot.symm))
  rw [bot_inf_eq, bot_sup_eq, TateTwistSubquotients.up_pow]
def subquotientFiltration {M : FiniteLengthSystem.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (x : M.F) : (M.subquotientSystem b a h).F :=
  Fil.mapLip (subquotientRestrict h Unit) 1 (subquotientRestrict_lip h) (subquotientRestrict_top h Unit) (subquotientRestrict_bot h Unit) x
end FiniteLengthSystem

end AbcFoundations
