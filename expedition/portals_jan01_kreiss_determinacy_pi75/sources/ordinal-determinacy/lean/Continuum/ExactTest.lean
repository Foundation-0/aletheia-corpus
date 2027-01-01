import Continuum.LockTable
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

local notation "A₀" => prod I λ₀
local notation "L₀" => order I R λ₀
local notation "F₀" => space M A₀

variable {W Y : Z}
local notation "Q₀" => preserving M I R λ₀ C B H
local notation "U₀" => assignments M I H

namespace Arena
variable (d : Arena M I R κ)
include d

theorem excludes (j : Region M I R J) (f : FilterCode M I R W) (miss : J ∉ W)
    (a : p ∈ P₀) :
    ¬ ConsistentAt P₀ S₀ (tags M I λ₀) (lockTable M I R λ₀ W) p (cut M I λ₀ J) := by
  intro same
  obtain ⟨C,w,b⟩ := club_iff.mp a
  have c : Stage M I R κ C p := ⟨w,b⟩
  obtain ⟨i,hi,_,ci⟩ := c.closed.2.1 omegaZ (Ordinal.toZFSet_mem_toZFSet_iff.mpr d.big.uncountable)
  have h := (d.through_level hi).1
  have ih : i ∈ through i := mem_insert _ _
  have m := d.base.model
  let u := prod (I \ J) (through i)
  have hu : u ∈ F₀ := in_space.mpr ⟨prod_sub (fun _ k => (mem_sdiff.mp k).1)
    (d.ordinal.subset_of_mem h),m.product (m.difference d.toBoard.all.1 j.1) (m.trans _ d.levels h)⟩
  have z := empty_space m A₀
  have g : Matrix.Agree (prod J (C ∩ through i)) ∅ u := by
    intro x hx
    obtain ⟨l,hl,y,_,rfl⟩ := mem_prod.mp hx
    exact iff_of_false (notMem_empty _) (fun p => (mem_sdiff.mp (pair_mem_prod.mp p).1).2 hl)
  have eq := d.branch_eq c j z hu g
  have l := d.branch_le c h z
  have k := d.branch_le c h hu
  obtain ⟨y,hy⟩ := condition_nonempty (below_iff.mp l).1
  let t := segment I (through i) y
  have ht : t ∈ assignments M I (through i) := segment_mem m d.toBoard.all.1 (m.trans _ d.levels h)
    (in_space.mp (pos_space (below_iff.mp l).1 hy)).2
  have e : Pins I (through i) (branchAt I C p (through i) ∅) t :=
    (c.lock h hy).change (fun _ o => (segment_agrees _ _ _ _ o).symm)
  have yes := (lock_iff (W := W) hi ht (below_iff.mp l).1).mpr ⟨I,f.2.top,e⟩
  refine same _ ((tags_iff d.ordinal).mpr ⟨hi,ht⟩) _ _ l k eq yes ?_
  rintro ⟨q,hq,r,v⟩
  obtain ⟨L,o,t'⟩ := (lock_iff hi ht hq).mp v
  have low := d.lattice_iff.mp (f.1 o)
  apply miss
  refine f.2.up low j ?_ o
  intro x hx
  by_contra n
  obtain ⟨p',hp'⟩ := condition_nonempty hq
  have x' := low.2.1 hx
  have q' := pair_mem_prod.mpr ⟨x',mem_inter.mpr ⟨ci,ih⟩⟩
  have u' : pair x i ∈ u := pair_mem_prod.mpr ⟨mem_sdiff.mpr ⟨x',n⟩,ih⟩
  have pos := ((branchAt_iff.mp ((below_iff.mp r).2.2 hp')).2 _ q').mpr u'
  have bit := (t' _ hp' _ (pair_mem_prod.mpr ⟨hx,ih⟩)).mp pos
  have neg := (e _ hy _ (pair_mem_prod.mpr ⟨x',ih⟩)).mpr bit
  exact notMem_empty _ (((branchAt_iff.mp hy).2 _ q').mp neg)

theorem exact_test (f : FilterCode M I R W) (v : W ∈ M) (g : Generic M P₀ S₀ G)
    (j : Region M I R J) :
    classes M I λ₀ W (realized I λ₀ G) ∈ intermediateModel M I R λ₀ J G ↔ J ∈ W := by
  refine ⟨?_,d.projected_classes f v g⟩
  intro h
  rw [← d.table_read f g] at h
  obtain ⟨p,hp,u⟩ := ((d.restricts j).membership g d.tags_mem (d.table_mem v) lock_down).mp h
  exact Classical.byContradiction fun n => d.excludes j f n (g.cond _ hp) u

theorem code_inside (v : W ∈ M) (g : Generic M P₀ S₀ G) :
    classes M I λ₀ W (realized I λ₀ G) ∈ extension M G := by
  have b := d.forcing d.toBoard.all.1
  have s := b.ground g
  exact classes_mem (b.zf g) (s d.levels) (s d.frame.matrices) (s d.tags_mem) (s v) (d.realized_inside g)

theorem code_ground (f : FilterCode M I R W) (v : W ∈ M) (g : Generic M P₀ S₀ G) :
    classes M I λ₀ W (realized I λ₀ G) ∈ M ↔ W = lattice M I R := by
  have e : Region M I R ∅ := ⟨d.base.model.empty,fun _ i => (notMem_empty _ i).elim,
    fun i _ => (notMem_empty _ i).elim⟩
  have h := d.exact_test f v g e
  rw [d.null_model g] at h
  rw [h]
  exact ⟨fun a => ZFSet.ext (fun _ => ⟨fun i => f.1 i,fun i =>
    f.2.up e (d.lattice_iff.mp i) (fun _ j => (notMem_empty _ j).elim) a⟩),
    fun k => k.symm ▸ d.lattice_iff.mpr e⟩

end Arena

end
end CanonicalContinuum.Coding
