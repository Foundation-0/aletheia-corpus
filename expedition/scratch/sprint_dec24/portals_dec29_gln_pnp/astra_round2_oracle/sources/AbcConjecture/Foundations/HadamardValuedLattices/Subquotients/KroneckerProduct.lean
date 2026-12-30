module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationAction
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.TateTwistSubquotients
universe u
open PP PP.Sub
variable {R : Type} [CommRing R] {M : PP.{u} R} {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]

open Classical in
abbrev kron (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)

omit [Fintype ι'] in
theorem act_kron (t : Matrix ι' ι R) (x : ι × κ → M.W) :
    act M.W (kron κ t) x = fun p => act M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  funext p
  simp [act_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem pi_map_kron (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (Sub.pi Y).map (kron J t) = Sub.pi fun j => (Y j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_pi.2 fun j => ⟨_, mem_pi.1 hx j, by rw [act_kron]⟩
  · choose x hx e using fun j => mem_map.1 (mem_pi.1 hy j)
    refine ⟨fun p => x p.2 p.1, mem_pi.2 hx, ?_⟩
    rw [act_kron]
    exact funext fun p => congrFun (e p.2) p.1

theorem pi_comap_kron (t : Matrix ι' ι R) (Y : J → M.Sub ι') :
    (Sub.pi Y).comap (kron J t) = Sub.pi fun j => (Y j).comap t :=
  Sub.ext fun x => by simp only [mem_comap, mem_pi, act_kron]

theorem rows_mono {A B : M.Sub κ} (h : B ≤ A) : B.rows ι ≤ A.rows ι :=
  fun _ hx => mem_rows.2 fun i => h (mem_rows.1 hx i)

theorem pow_sum (U : M.Sub Unit) : U.pow (ι ⊕ κ) = (U.pow ι).oplus (U.pow κ) :=
  Sub.ext fun x => by simp only [mem_pow, mem_oplus, Sum.forall]

omit [Fintype ι] in
theorem selection_mul_selection_symm [DecidableEq ι] (e : ι ≃ κ) : sel R e * sel R e.symm = 1 := by
  rw [sel_mul_sel_eq_sel_comp, e.symm_comp_self, sel_id_eq_one]

theorem comap_selection_eq_map_symm (e : ι ≃ κ) (A : M.Sub ι) : A.comap (sel R e) = A.map (sel R e.symm) := by
  classical
  exact (map_eq_comap (selection_mul_selection_symm e.symm) (selection_mul_selection_symm e) A).symm

theorem comap_selection_comap_symm (e : ι ≃ κ) (A : M.Sub ι) : (A.comap (sel R e)).comap (sel R e.symm) = A := by
  classical rw [comap_comap, selection_mul_selection_symm, comap_one]

theorem comap_selection_le_iff (e : ι ≃ κ) {A B : M.Sub ι} : A.comap (sel R e) ≤ B.comap (sel R e) ↔ A ≤ B :=
  ⟨fun h => by simpa only [comap_selection_comap_symm] using comap_mono (sel R e.symm) h, comap_mono _⟩

def renameCoordinates (e : ι ≃ κ) : M.Sub ι ≃o M.Sub κ where
  toFun A := A.comap (sel R e)
  invFun B := B.comap (sel R e.symm)
  left_inv := comap_selection_comap_symm e
  right_inv := comap_selection_comap_symm e.symm
  map_rel_iff' := comap_selection_le_iff e

theorem mem_rename₂ {e : ι ≃ κ} {A : M.Sub ι} {x} : x ∈ (renameCoordinates e A).1 ↔ (fun i => x (e i)) ∈ A.1 := mem_comap_selection_iff
theorem mem_rename_symm {e : ι ≃ κ} {A : M.Sub κ} {x} : x ∈ ((renameCoordinates e).symm A).1 ↔ (fun i => x (e.symm i)) ∈ A.1 :=
  mem_comap_selection_iff

theorem rel_rename (N : PreLen.{u} R) (e : ι ≃ κ) (A B : N.toPP.Sub ι) : N.rel (renameCoordinates e A) (renameCoordinates e B) = N.rel A B := by
  classical
  change N.rel (A.comap (sel R e)) (B.comap (sel R e)) = _
  rw [comap_selection_eq_map_symm, comap_selection_eq_map_symm, N.rel_map_split (selection_mul_selection_symm e)]

def up (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub (ι × Unit) := renameCoordinates (Equiv.prodPUnit ι).symm
theorem mem_up {A : M.Sub ι} {x} : x ∈ (up ι A).1 ↔ (fun i => x (i, ())) ∈ A.1 := mem_rename₂
theorem up_eq_pi (A : M.Sub ι) : up ι A = Sub.pi fun _ : Unit => A :=
  Sub.ext fun _ => mem_up.trans ⟨fun h => mem_pi.2 fun _ => h, fun h => mem_pi.1 h ()⟩
theorem up_pow (U : M.Sub Unit) : up ι (U.pow ι) = U.rows ι :=
  Sub.ext fun _ => mem_up.trans (mem_pow.trans mem_rows.symm)
theorem up_map (t : Matrix ι' ι R) (A : M.Sub ι) : up ι' (A.map t) = (up ι A).map (kron Unit t) := by
  rw [up_eq_pi, up_eq_pi, pi_map_kron]
theorem up_comap (t : Matrix ι' ι R) (A : M.Sub ι') : up ι (A.comap t) = (up ι' A).comap (kron Unit t) := by
  rw [up_eq_pi, up_eq_pi, pi_comap_kron]
theorem rel_up (N : PreLen.{u} R) (A B : N.toPP.Sub ι) : N.rel (up ι A) (up ι B) = N.rel A B := rel_rename N _ A B

def blk (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := renameCoordinates ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.pi Y)
theorem mem_blk {Y : J → M.Sub ι} {x} : x ∈ (blk Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 := mem_rename₂.trans mem_pi
theorem blk_mono {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : blk Y ≤ blk Z := (renameCoordinates _).monotone (pi_mono h)
theorem blk_pow (U : J → M.Sub Unit) : (blk fun j => (U j).pow ι) = (Sub.pi U).rows ι :=
  Sub.ext fun x => by
    simp only [mem_blk, mem_pow, mem_rows, mem_pi]
    exact forall_comm
theorem rel_blk (N : PreLen.{u} R) (Y Z : J → N.toPP.Sub ι) : N.rel (blk Y) (blk Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [blk, blk, rel_rename, N.rel_pi]
theorem blk_map_le (t : Matrix ι' ι R) (Y : J → M.Sub ι) :
    (blk Y).map (kron (Unit × J) t) ≤ blk fun j => (Y j).map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_blk.2 fun j => ⟨_, mem_blk.1 hx j, by rw [act_kron]⟩

theorem piece_map_le (t : Matrix ι' ι R) (S : M.Sub ι) (a b : M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.map_sup]
  exact sup_le_sup ((map_inf_le t _ _).trans (inf_le_inf_left _ (map_pow_le t a))) (map_pow_le t b)

theorem piece_oplus (S : M.Sub ι) (T : M.Sub κ) (a b : M.Sub Unit) : S.oplus T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).oplus (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [pow_sum, pow_sum, oplus_inf, oplus_sup]

theorem toReal_rel_piece {N : FiniteLengthSystem.{u} R} (S : N.Sub ι) {a b : N.Sub ι} (h : b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = FiniteLengthSystem.lg (S ⊓ a) - FiniteLengthSystem.lg (S ⊓ b) := by
  rw [N.rel_sup_left, ← N.rel_inf, FiniteLengthSystem.toReal_rel_of_le inf_le_left, inf_assoc, inf_eq_right.2 h]

section Sq
variable {A B : M.Sub κ} {hBA : B ≤ A}
theorem sqLift_le_rows (S : (PP.sq A B hBA).Sub ι) : sqLift S ≤ A.rows ι := by
  rw [← sqLift_top (hBA := hBA)]; exact sqLift_le.2 le_top
theorem rows_le_sqLift (S : (PP.sq A B hBA).Sub ι) : B.rows ι ≤ sqLift S := by
  rw [← sqLift_bot (hBA := hBA)]; exact sqLift_le.2 bot_le
theorem sqLift_sqRes_of_le {X : M.Sub (ι × κ)} (h₁ : B.rows ι ≤ X) (h₂ : X ≤ A.rows ι) :
    sqLift (sqRes hBA X) = X := by rw [sqLift_sqRes, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
theorem mem_sqLift_oplus {S : (PP.sq A B hBA).Sub ι} {T : (PP.sq A B hBA).Sub ι'} {x} :
    x ∈ (sqLift (S.oplus T)).1 ↔
      (fun p => x (.inl p.1, p.2)) ∈ (sqLift S).1 ∧ (fun p => x (.inr p.1, p.2)) ∈ (sqLift T).1 :=
  ⟨fun ⟨h, l, r⟩ => ⟨⟨fun i => h (.inl i), l⟩, fun i => h (.inr i), r⟩,
    fun ⟨⟨h, l⟩, h', r⟩ => ⟨Sum.rec h h', l, r⟩⟩
end Sq

theorem sqLift_sqRes_up {a b : M.Sub Unit} (h : b ≤ a) (S : M.Sub ι) :
    sqLift (sqRes h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [sqLift_sqRes, OrderIso.map_sup, OrderIso.map_inf, up_pow, up_pow]

end AbcFoundations.TateTwistSubquotients
