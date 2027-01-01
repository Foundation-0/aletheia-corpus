import Continuum.Tails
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

def branchAt (I C B H t : Z) := slice B (prod I C) (prod I H) t

structure Stage (M I R : Z) (κ : UniversalDet.Ord) (C B : Z) : Prop where
  club : Omega.Club M κ C
  split : Split M (prod I κ.toZFSet) (order I R κ.toZFSet) (prod I C) B

theorem Stage.cond (b : Stage M I R κ C B) : B ∈ P₀ := club_iff.mpr ⟨C,b.club,b.split⟩

theorem Stage.closed (b : Stage M I R κ C B) : Omega.Closed λ₀ C :=
  (Omega.closed_iff b.club.mem).mpr b.club

def Keeps (C B H D E : Z) := E ⊆ B ∧ D ∩ H = C ∩ H

theorem Keeps.trans (h : Keeps C B H D E) (l : Keeps D E H U V) : Keeps C B H U V :=
  ⟨fun _ i => h.1 (l.1 i),l.2.trans h.2⟩

theorem Keeps.mono (w : Keeps C B H D E) (I t : Z) :
    branchAt I D E H t ⊆ branchAt I C B H t := by
  intro x hx
  unfold branchAt slice at hx ⊢
  obtain ⟨p,a⟩ := mem_sep.mp hx
  refine mem_sep.mpr ⟨w.1 p,?_⟩
  rw [prod_prefix,← w.2,← prod_prefix]
  exact a

theorem branchAt_iff : x ∈ branchAt I C B H t ↔ x ∈ B ∧ Matrix.Agree (prod I (C ∩ H)) x t := by
  rw [branchAt,slice,mem_sep,prod_prefix]

namespace Arena
variable (d : Arena M I R κ)
include d

theorem branch (b : Stage M I R κ C B) (h : H ∈ λ₀) (ht : t ∈ F₀) :
    Stage M I R κ (C \ H) (branchAt I C B H t) := by
  have m := d.base.model
  have a := m.trans _ d.levels h
  have f := b.split.sliced (m.product d.toBoard.all.1 a) ht
  rw [prod_tail] at f
  exact ⟨(Omega.closed_iff (m.difference b.club.mem a)).mp (closed_tail d.ordinal h b.closed),f⟩

theorem branch_le (b : Stage M I R κ C B) (h : H ∈ λ₀) (ht : t ∈ F₀) :
    relates S₀ (branchAt I C B H t) B :=
  below_iff.mpr ⟨(d.branch b h ht).cond,b.cond,fun _ p => (branchAt_iff.mp p).1⟩

theorem branch_inc (b : Stage M I R κ C B) (j : Region M I R J)
    (hu : u ∈ F₀) (w : Matrix.Agree (prod J (C ∩ H)) t u) :
    cut M I λ₀ J (branchAt I C B H t) ⊆ cut M I λ₀ J (branchAt I C B H u) := by
  intro x hx
  obtain ⟨a,y,hy,z⟩ := mem_projectBody.mp hx
  obtain ⟨r,v⟩ := branchAt_iff.mp hy
  have m := d.base.model
  obtain ⟨q,hq,l,k⟩ := merge m (b.split.matrices r) hu (m.product j.1 d.levels)
  obtain ⟨g,hg,p⟩ := b.split.total q hq
  have same : Matrix.Agree (prod J λ₀) y g :=
    b.split.restrict_eq (prod_sub j.2.1 (fun _ i => i)) (Board.column_lower j.2.2) r hg
      (fun i o => (l i (mem_inter.mp o).1).symm.trans (p _ (mem_inter.mp o).2))
  refine mem_projectBody.mpr ⟨a,g,branchAt_iff.mpr ⟨hg,?_⟩,fun i o => (z i o).trans (same i o)⟩
  intro i o
  obtain ⟨n,hn,c,hc,rfl⟩ := mem_prod.mp o
  have e := pair_mem_prod.mpr ⟨hn,(mem_inter.mp hc).1⟩
  by_cases t' : n ∈ J
  · have f := pair_mem_prod.mpr ⟨t',b.club.sub (mem_inter.mp hc).1⟩
    exact (same _ f).symm.trans ((v _ (pair_mem_prod.mpr ⟨hn,hc⟩)).trans
      (w _ (pair_mem_prod.mpr ⟨t',hc⟩)))
  exact (p _ e).symm.trans (k _ (fun g => t' (pair_mem_prod.mp g).1))

theorem branch_eq (b : Stage M I R κ C B) (j : Region M I R J)
    (ht : t ∈ F₀) (hu : u ∈ F₀) (w : Matrix.Agree (prod J (C ∩ H)) t u) :
    cut M I λ₀ J (branchAt I C B H t) = cut M I λ₀ J (branchAt I C B H u) :=
  ZFSet.ext fun _ => ⟨fun i => d.branch_inc b j hu w i,
    fun i => d.branch_inc b j ht (fun _ v => (w _ v).symm) i⟩

theorem front_region (b : Stage M I R κ C B) (h : H ∈ λ₀) (ht : t ∈ F₀) (hu : u ∈ F₀) :
    Region M I R (compatibleColumns I R C H t u) ∧
    cut M I λ₀ (compatibleColumns I R C H t u) (branchAt I C B H t) =
      cut M I λ₀ (compatibleColumns I R C H t u) (branchAt I C B H u) := by
  obtain ⟨m,l,v⟩ := d.common b.club.mem (d.base.model.trans _ d.levels h) (in_space.mp ht).2
    (in_space.mp hu).2
  have j : Region M I R (compatibleColumns I R C H t u) := ⟨m,sep_subset,l⟩
  exact ⟨j,d.branch_eq b j ht hu ((v _ j.2.1 l).mp (fun _ i => i))⟩

end Arena

end
end CanonicalContinuum.Coding
