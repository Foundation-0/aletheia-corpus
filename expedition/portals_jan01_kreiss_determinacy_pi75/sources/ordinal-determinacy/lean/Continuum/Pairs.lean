import Continuum.Splice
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

def Opposite (P S T x r s : Z) :=
  (pair x r ∈ T ∧ NoBit P S T x s) ∨ (NoBit P S T x r ∧ pair x s ∈ T)

theorem Opposite.mono {P S : Z} (o : Base M P S) (v : Down X S T)
    (hx : x ∈ X) (a : Opposite P S T x r s) (l : relates S p r) (k : relates S q s) :
    Opposite P S T x p q :=
  a.imp (fun y => ⟨v hx l y.1,y.2.mono o k⟩) (fun y => ⟨y.1.mono o l,v hx k y.2⟩)

namespace Arena
variable (d : Arena M I R κ)
include d

theorem separate (b : Stage M I R κ C B) (h : H ∈ λ₀) (nl : ¬Limit.NoLast H)
    (ht : t ∈ F₀) (hu : u ∈ F₀) (v : Down X S₀ T)
    (bad : ¬ ConsistentAt P₀ S₀ X T (branchAt I C B H t)
      (cut M I λ₀ (compatibleColumns I R C H t u))) :
    ∃ D E, Stage M I R κ D E ∧ Keeps C B H D E ∧
      ∃ x ∈ X, Opposite P₀ S₀ T x (branchAt I D E H t) (branchAt I D E H u) := by
  obtain ⟨j,e⟩ := d.front_region b h ht hu
  obtain ⟨x,hx,r,s,l,k,w,o⟩ := (d.restricts j).split v (d.branch b h hu).cond e bad
  obtain ⟨a,_,f⟩ := below_iff.mp l
  obtain ⟨c,_,g⟩ := below_iff.mp k
  obtain ⟨D,p,q,cd,i,y,pr,qs,pq⟩ := d.align j a c w
  have m : Stage M I R κ D p := ⟨cd,i⟩
  have n : Stage M I R κ D q := ⟨cd,y⟩
  obtain ⟨E,z,keep,r',s'⟩ := d.two_slices b h nl ht hu m n
    (fun _ u => f (pr u)) (fun _ u => g (qs u)) pq
  refine ⟨_,E,z,keep,x,hx,?_⟩
  rw [r',s']
  exact Opposite.mono (d.forcing d.toBoard.all.1) v hx o
    (below_iff.mpr ⟨m.cond,a,pr⟩) (below_iff.mpr ⟨n.cond,c,qs⟩)

theorem no_conflict (b : Stage M I R κ C B) (h : H ∈ λ₀)
    (ht : t ∈ F₀) (hu : u ∈ F₀) (a : relates S₀ B p)
    (j : Region M I R J) (w : Matrix.Agree (prod J (C ∩ H)) t u)
    (pos : ConsistentAt P₀ S₀ X T p (cut M I λ₀ J)) (hx : x ∈ X) :
    ¬ Opposite P₀ S₀ T x (branchAt I C B H t) (branchAt I C B H u) := by
  have f := d.forcing d.toBoard.all.1
  have l := f.chain (d.branch_le b h ht) a
  have k := f.chain (d.branch_le b h hu) a
  have e := d.branch_eq b j ht hu w
  exact fun o => o.elim (fun y => pos _ hx _ _ l k e y.1 y.2)
    (fun y => pos _ hx _ _ k l e.symm y.2 y.1)

theorem predense (b : Stage M I R κ C B) (h : H ∈ λ₀) (l : relates S₀ r B) :
    ∃ t ∈ F₀, ∃ s, relates S₀ s r ∧ relates S₀ s (branchAt I C B H t) := by
  obtain ⟨a,_,w⟩ := below_iff.mp l
  obtain ⟨D,c,e⟩ := club_iff.mp a
  have g : Stage M I R κ D r := ⟨c,e⟩
  have z : (∅ : Z) ∈ F₀ :=
    in_space.mpr ⟨fun _ i => (notMem_empty _ i).elim,d.base.model.empty⟩
  obtain ⟨y,hy,_⟩ := e.total _ z
  have t := e.matrices hy
  have u := d.branch_le g h t
  refine ⟨y,t,_,u,below_iff.mpr ⟨(below_iff.mp u).1,(d.branch b h t).cond,?_⟩⟩
  intro x hx
  obtain ⟨i,v⟩ := mem_sep.mp (show x ∈ r.sep (fun x =>
      Matrix.Agree (prod I D ∩ prod I H) x y) from hx)
  have k : prod I H ⊆ A₀ := prod_sub (fun _ a => a) (d.ordinal.subset_of_mem h)
  have same := e.restrict_eq k (Board.time_lower (d.ordinal.mem h).isTransitive) i hy
    (fun _ j => v _ (mem_inter.mpr ⟨(mem_inter.mp j).2,(mem_inter.mp j).1⟩))
  exact branchAt_iff.mpr ⟨w i,fun _ j => same _ (prod_sub (fun _ a => a)
    (fun _ a => (mem_inter.mp a).2) j)⟩

end Arena

end
end CanonicalContinuum.Coding
