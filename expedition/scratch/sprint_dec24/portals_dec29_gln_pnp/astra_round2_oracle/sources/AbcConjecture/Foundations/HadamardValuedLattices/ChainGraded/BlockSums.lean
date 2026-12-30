module

public import AbcConjecture.Foundations.HadamardValuedLattices.Subquotients
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.InjectiveImageLength

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace ChainGraded
open PP PP.Sub
variable {R : Type} [CommRing R] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

open Classical in
def kron (μ : Type) (t : Matrix κ ι R) : Matrix (κ × μ) (ι × μ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix μ μ R)

omit [Fintype κ] in
theorem act_kron {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ] (t : Matrix κ ι R)
    (x : ι × μ → W) (k : κ) (m : μ) : act W (kron μ t) x (k, m) = act W t (fun i => x (i, m)) k := by
  classical
  simp [kron, act_apply, Fintype.sum_prod_type, Matrix.one_apply]

section Blk
variable {M N : PP.{u} R}
def blk (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.pi Y).comap (sel R fun p : ι × J => (p.1, (), p.2))

theorem mem_blk {Y : J → M.Sub ι} {x} : x ∈ (blk Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  mem_comap_selection_iff.trans mem_pi

theorem blk_mono {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : blk Y ≤ blk Z := comap_mono _ (pi_mono h)

theorem blk_inf (Y Z : J → M.Sub ι) : blk (fun j => Y j ⊓ Z j) = blk Y ⊓ blk Z := by
  rw [blk, pi_inf, Sub.comap_inf, blk, blk]

theorem blk_sup (Y Z : J → M.Sub ι) : blk (fun j => Y j ⊔ Z j) = blk Y ⊔ blk Z := by
  refine le_antisymm (fun x hx => ?_) (sup_le (blk_mono fun _ => le_sup_left) (blk_mono fun _ => le_sup_right))
  choose a ha b hb e using fun j => mem_sup.1 (mem_blk.1 hx j)
  exact mem_sup.2 ⟨fun p => a p.2.2 p.1, mem_blk.2 ha, fun p => b p.2.2 p.1, mem_blk.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem rows_pi (U : J → M.Sub Unit) : (Sub.pi U).rows ι = blk fun j => (U j).pow ι :=
  ext_mem fun x => by
    simp only [mem_rows, mem_blk, mem_pow]
    exact (forall_congr' fun _ => Sub.mem_pi).trans forall_comm

theorem blk_comap (t : Matrix κ ι R) (Y : J → M.Sub κ) : blk (fun j => (Y j).comap t) =
    (blk Y).comap (kron (Unit × J) t) :=
  ext_mem fun x => by simp only [mem_blk, Sub.mem_comap, act_kron]

theorem blk_map (t : Matrix κ ι R) (Y : J → M.Sub ι) : blk (fun j => (Y j).map t) =
    (blk Y).map (kron (Unit × J) t) := by
  refine ext_mem fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun j => Sub.mem_map.1 (mem_blk.1 hy j)
    refine ⟨fun p => x p.2.2 p.1, mem_blk.2 hx, funext fun p => ?_⟩
    exact (act_kron t (fun p : ι × Unit × J => x p.2.2 p.1) p.1 p.2).trans (congrFun (e p.2.2) p.1)
  · rintro ⟨x, hx, rfl⟩
    exact mem_blk.2 fun j => ⟨_, mem_blk.1 hx j, funext fun k => (act_kron t x k ((), j)).symm⟩

theorem app_blk (φ : M.Hom N) (Y : J → M.Sub ι) : φ.app _ (blk Y) = blk fun j => φ.app ι (Y j) := by
  rw [blk, φ.app_comap, φ.app_pi, blk]

def down (X : M.Sub (ι × Unit)) : M.Sub ι := X.comap (sel R Prod.fst)

theorem mem_down {X : M.Sub (ι × Unit)} {x} : x ∈ (down X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := mem_comap_selection_iff

theorem down_mono {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : down X ≤ down Y := comap_mono _ h

theorem down_inf (X Y : M.Sub (ι × Unit)) : down (X ⊓ Y) = down X ⊓ down Y := Sub.comap_inf _ X Y

theorem down_sup (X Y : M.Sub (ι × Unit)) : down (X ⊔ Y) = down X ⊔ down Y := by
  refine le_antisymm (fun x hx => ?_) (sup_le (down_mono le_sup_left) (down_mono le_sup_right))
  obtain ⟨a, ha, b, hb, e⟩ := mem_sup.1 (mem_down.1 hx)
  exact mem_sup.2 ⟨fun i => a (i, ()), mem_down.2 ha, fun i => b (i, ()), mem_down.2 hb,
    funext fun i => congrFun e (i, ())⟩

theorem down_rows (U : M.Sub Unit) : down (U.rows ι) = U.pow ι :=
  ext_mem fun x => by simp only [mem_down, mem_rows, mem_pow]

theorem down_comap_sel_unit (S : M.Sub ι) : down (S.comap (sel R fun i => (i, ()))) = S :=
  ext_mem fun _ => mem_down.trans mem_comap_selection_iff

theorem down_comap (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    down (X.comap (kron Unit t)) = (down X).comap t :=
  ext_mem fun x => by
    rw [mem_down, Sub.mem_comap, Sub.mem_comap, mem_down]
    exact iff_of_eq (congrArg (· ∈ X.1) (funext fun p => act_kron t _ p.1 p.2))

theorem down_map (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    down (X.map (kron Unit t)) = (down X).map t := by
  refine ext_mem fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := Sub.mem_map.1 (mem_down.1 hy)
    exact ⟨fun i => x (i, ()), mem_down.2 hx, funext fun k => (act_kron t x k ()).symm.trans (congrFun e (k, ()))⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_down.2 ⟨_, mem_down.1 hx, funext fun p => act_kron t _ p.1 p.2⟩
end Blk

section Lengths
open FiniteLengthSystem
variable {M : FiniteLengthSystem.{u} R}

theorem length_blockSum₂ (Y : J → M.Sub ι) : lg (M := M) (blk Y) = ∑ j, lg (Y j) :=
  (length_comap_equiv ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) _).trans (length_pi₂ Y)

theorem length_down₂ (X : M.Sub (ι × Unit)) : lg (M := M) (down X) = lg X := length_comap_equiv (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem rows_le_lift (S : (M.toLen.sq A B hBA h).Sub ι) : B.rows ι ≤ Len.lift S :=
  Len.lift_bot.symm.trans_le (Len.lift_le.2 bot_le)

theorem lift_le_rows (S : (M.toLen.sq A B hBA h).Sub ι) : Len.lift S ≤ A.rows ι :=
  (Len.lift_le.2 le_top).trans_eq Len.lift_top

theorem lift_map (t : Matrix J ι R) (S : (M.toLen.sq A B hBA h).Sub ι) :
    Len.lift (S.map t : (M.toLen.sq A B hBA h).Sub J) = (Len.lift S).map (kron κ t) ⊔ B.rows J := Len.lift_map t S

theorem lift_comap (t : Matrix J ι R) (S : (M.toLen.sq A B hBA h).Sub J) :
    Len.lift (S.comap t : (M.toLen.sq A B hBA h).Sub ι) = (Len.lift S).comap (kron κ t) ⊓ A.rows ι :=
  Len.lift_comap t S

theorem length_subquotient_eq (S : (M.toLen.sq A B hBA h).Sub ι) :
    lg S = lg (M := M) (Len.lift S) - lg (M := M) (B.rows ι) :=
  (Len.length_subquotient_eq_rel S).trans (toReal_rel_of_le (rows_le_lift S))
end Lengths
end ChainGraded

end AbcFoundations
