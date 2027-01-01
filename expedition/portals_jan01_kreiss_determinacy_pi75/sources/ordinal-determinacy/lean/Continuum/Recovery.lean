import Continuum.ExactTest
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

variable {N : Z}
local notation "g₀" => realized I λ₀ G
local notation "x₀" => readBits λ₀ G T
local notation "z₀" => classes M I λ₀ W g₀

def Fits (P S K T r x : Z) :=
  ∀ j ∈ K, (pair j r ∈ T → j ∈ x) ∧ (NoBit P S T j r → j ∉ x)

theorem fits_read {P S : Z} (g : Generic M P S G) (v : Down X S T) (a : r ∈ G) :
    Fits P S X T r (readBits X G T) :=
  fun _ i => ⟨fun j => mem_sep.mpr ⟨i,r,a,j⟩,fun h => h.absent v g a⟩

theorem Fits.compatible {P S : Z} (p : Fits P S X T r x) (q : Fits P S X T s x)
    (a : j ∈ X) : ¬ Opposite P S T j r s :=
  fun k => k.elim (fun l => (q _ a).2 l.2 ((p _ a).1 l.1))
    (fun l => (p _ a).2 l.1 ((q _ a).1 l.2))

theorem branch_congr (e : Matrix.Agree (prod I H) t u) (B C : Z) :
    branchAt I C B H t = branchAt I C B H u := by
  ext y
  rw [branchAt_iff,branchAt_iff]
  apply and_congr_right
  intro _
  have w : Matrix.Agree (prod I (C ∩ H)) t u :=
    fun _ j => e _ (prod_sub (fun _ i => i) (fun _ a => (mem_inter.mp a).2) j)
  exact ⟨fun z _ i => (z _ i).trans (w _ i),fun z _ i => (z _ i).trans (w _ i).symm⟩

theorem Stage.extend_agreement (b : Stage M I R κ C B) (j : Region M I R J) (h : H ∈ λ₀)
    (t' : t ∈ B) (u' : u ∈ B) (w : Matrix.Agree (prod J (C ∩ H)) t u) :
    Matrix.Agree (prod J H) t u := by
  have o := isOrdinal_toZFSet κ
  have lo : Lower L₀ (prod J H) := by
    intro x y a l
    obtain ⟨i,hi,k,_,z,_,g,_,rfl,rfl,e,v⟩ := ordered.mp l
    exact pair_mem_prod.mpr ⟨j.2.2 (pair_mem_prod.mp a).1 e,
      (o.mem h).isTransitive _ (pair_mem_prod.mp a).2 v⟩
  refine b.split.restrict_eq (prod_sub j.2.1 (o.subset_of_mem h)) lo t' u' ?_
  intro x hx
  obtain ⟨p,q⟩ := mem_inter.mp hx
  obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp p
  exact w _ (pair_mem_prod.mpr ⟨hi,mem_inter.mpr ⟨(pair_mem_prod.mp q).2,ha⟩⟩)

theorem assignment_self (a : t ∈ assignments M I H) : segment I H t = t :=
  ZFSet.ext fun _ => ⟨fun i => (mem_inter.mp i).1,
    fun i => mem_inter.mpr ⟨i,(in_space.mp a).1 i⟩⟩

namespace Arena
variable (d : Arena M I R κ)
include d

theorem recover_bit (g : Generic M P₀ S₀ G) (b : Stage M I R κ C B) (a : B ∈ G)
    (v : Down λ₀ S₀ T) (r : Reads M I R λ₀ T W C B)
    (k : W = support M I R λ₀ λ₀ T B) (hi : i ∈ λ₀) :
    i ∈ x₀ ↔ ∃ t ∈ assignments M I (through i), pair i t ∈ z₀ ∧
      pair i (branchAt I C B (through i) t) ∈ T := by
  have h := (d.through_level hi).1
  let u := segment I (through i) g₀
  have y : u ∈ assignments M I (through i) := d.segment_ground g h
  have l := d.hits_branch g h a b
  have o := fits_read g v l
  have f : FilterCode M I R W := k.symm ▸ d.filter_code b.cond v
  have dec := (r _ hi _ y _ y).1
  have hit : Matches W (through i) u g₀ := f.agrees (segment_agrees _ _ _)
  constructor
  · intro w
    exact ⟨u,y,(classes_iff d.ordinal).mpr ⟨hi,y,hit⟩,dec.resolve_right (fun n => (o _ hi).2 n w)⟩
  rintro ⟨t,ht,m,p⟩
  rcases dec with q|q
  · exact (o _ hi).1 q
  have match' := d.matches_trans f ((classes_iff d.ordinal).mp m).2.2 hit.symm
  obtain ⟨J,j,e⟩ := matches_iff.mp (match'.restrict
    (show C ∩ through i ⊆ through i from fun _ z => (mem_inter.mp z).2))
  rw [k] at j
  obtain ⟨s,c⟩ := (d.support_iff b.cond).mp j
  have m := (d.forcing d.toBoard.all.1).reflexive b.cond
  exact (d.no_conflict b h (d.assignment h ht) (d.assignment h y) m s e c hi (.inl ⟨p,q⟩)).elim

theorem surviving (g : Generic M P₀ S₀ G) (b : Stage M I R κ C B) (a : B ∈ G)
    (v : Down λ₀ S₀ T) (r : Reads M I R λ₀ T W C B) (f : FilterCode M I R W)
    (hi : i ∈ λ₀) (y' : y ∈ B) (s : Fits P₀ S₀ λ₀ T (branchAt I C B (through i) y) x₀) :
    Matches W (through i) y g₀ := by
  have h := (d.through_level hi).1
  obtain ⟨z,hz,e⟩ := d.traces g h a
  have w : segment I (through i) z = segment I (through i) g₀ := segment_eq e
  have m := d.base.model
  have l (x) (u : x ∈ B) : segment I (through i) x ∈ assignments M I (through i) :=
    segment_mem m d.toBoard.all.1 (m.trans _ d.levels h) (in_space.mp (b.split.matrices u)).2
  have pairwise := (r _ hi _ (l _ y') _ (l _ hz)).2
  rw [w,branch_congr (segment_agrees _ _ y) B C] at pairwise
  have fit := fits_read g v (d.hits_branch g h a b)
  have keep := pairwise.resolve_right fun ⟨_,u,o⟩ => s.compatible fit u o
  obtain ⟨J,j,q⟩ := matches_iff.mp keep
  have lo := d.lattice_iff.mp (f.1 j)
  have early : Matrix.Agree (prod J (C ∩ through i)) y z := by
    intro x hx
    have k := prod_sub lo.2.1 (show C ∩ through i ⊆ through i from fun _ u => (mem_inter.mp u).2) hx
    exact (segment_agrees _ _ _ _ k).symm.trans ((q _ hx).trans
      ((segment_agrees _ _ _ _ k).trans (e _ k).symm))
  have late := b.extend_agreement lo h y' hz early
  exact matches_iff.mpr ⟨_,j,fun _ v => (late _ v).trans (e _ (prod_sub lo.2.1 (fun _ a => a) v))⟩

end Arena

end
end CanonicalContinuum.Coding
