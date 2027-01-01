import Continuum.GenericRead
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

def realized (I K G : Z) :=
  (prod I K).sep fun z => ∃ B ∈ G, ∀ y ∈ B, z ∈ y

def Pins (J H B t : Z) := ∀ y ∈ B, Matrix.Agree (prod J H) y t

theorem realized_mem (m : ModelsZF M) (a : I ∈ M) (b : K ∈ M) (g : G ∈ M) :
    realized I K G ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ B ∈ v (some 0), ∀ y ∈ B, v none ∈ y) := by firstOrder
  exact e.sep m (m.product a b) (fun _ => G) (fun _ => g)

theorem Pins.sub (a : Pins J H B t) (v : E ⊆ B) : Pins J H E t :=
  fun _ k => a _ (v k)

theorem Pins.left (a : Pins J H B t) (s : U ⊆ J) : Pins U H B t :=
  fun _ k _ b => a _ k _ (prod_sub s (fun _ q => q) b)

theorem Pins.change (a : Pins J H B t) (e : Matrix.Agree (prod J H) t u) : Pins J H B u :=
  fun _ k _ b => (a _ k _ b).trans (e _ b)

theorem Stage.some (s : Stage M I R κ C B) : B.Nonempty := by
  obtain ⟨x,hx,_⟩ := s.split.total _ (empty_space s.split.frame.model A₀)
  exact ⟨x,hx⟩

theorem condition_nonempty (h : B ∈ P₀) : B.Nonempty := by
  obtain ⟨_,c,f⟩ := club_iff.mp h
  exact Stage.some ⟨c,f⟩

theorem Stage.lock (b : Stage M I R κ C B) (h : H ∈ λ₀)
    (s : y ∈ branchAt I C B H t) : Pins I H (branchAt I C B H t) y := by
  obtain ⟨a,p⟩ := branchAt_iff.mp s
  intro z hz
  obtain ⟨v,q⟩ := branchAt_iff.mp hz
  have o := isOrdinal_toZFSet κ
  apply b.split.restrict_eq (prod_sub (fun _ e => e) (o.subset_of_mem h))
    (Board.time_lower (o.mem h).isTransitive) v a
  intro i hi
  have j : i ∈ prod I (C ∩ H) := by
    rw [← prod_prefix]
    exact mem_inter.mpr ⟨(mem_inter.mp hi).2,(mem_inter.mp hi).1⟩
  exact (q _ j).trans (p _ j).symm

theorem Pins.generic (g : Generic M P₀ S₀ G) (hb : B ∈ G) (s : prod J H ⊆ A₀)
    (k : Pins J H B t) : Matrix.Agree (prod J H) (realized I λ₀ G) t := by
  intro z hz
  rw [realized,mem_sep]
  refine ⟨?_,fun a => ⟨s hz,B,hb,fun _ i => (k _ i _ hz).mpr a⟩⟩
  rintro ⟨_,E,he,v⟩
  obtain ⟨Y,m,l,r⟩ := g.directed B hb E he
  obtain ⟨x,hx⟩ := condition_nonempty (g.cond _ m)
  exact (k _ ((below_iff.mp l).2.2 hx) _ hz).mp (v _ ((below_iff.mp r).2.2 hx))

namespace Arena
variable (d : Arena M I R κ)
include d

theorem realized_inside (g : Generic M P₀ S₀ G) : realized I λ₀ G ∈ extension M G := by
  have b := d.forcing d.toBoard.all.1
  exact realized_mem (b.zf g) (b.ground g d.toBoard.all.1) (b.ground g d.levels) (b.generic_mem g)

theorem prefix_lock (g : Generic M P₀ S₀ G) (h : H ∈ λ₀) :
    ∃ p ∈ G, Pins I H p (realized I λ₀ G) := by
  let V := (P₀).sep fun p => ∃ y ∈ p, Pins I H p y
  have b := d.forcing d.toBoard.all.1
  have k := d.base.model.product d.toBoard.all.1 (d.base.model.trans _ d.levels h)
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ y ∈ v none, ∀ x ∈ v none, Matrix.Agree (v (some 0)) x y) := by
    unfold Matrix.Agree
    firstOrder
  have vm : V ∈ M := e.sep d.base.model b.order.conditions (fun _ => prod I H) (fun _ => k)
  have dense : ∀ p ∈ G, ∃ q ∈ V, relates S₀ q p := by
    intro p hp
    obtain ⟨C,c,f⟩ := club_iff.mp (g.cond _ hp)
    have a : Stage M I R κ C p := ⟨c,f⟩
    have z := empty_space d.base.model A₀
    have l := d.branch_le a h z
    obtain ⟨x,hx⟩ := condition_nonempty (b.left l)
    exact ⟨_,mem_sep.mpr ⟨b.left l,x,hx,a.lock h hx⟩,l⟩
  obtain ⟨p,hp,a⟩ := b.meet g vm dense
  obtain ⟨y,_,f⟩ := (mem_sep.mp a).2
  have u := Pins.generic g hp (prod_sub (fun _ k => k) (d.ordinal.subset_of_mem h)) f
  exact ⟨p,hp,Pins.change f (fun _ i => (u _ i).symm)⟩

theorem traces (g : Generic M P₀ S₀ G) (h : H ∈ λ₀) (hp : B ∈ G) :
    ∃ y ∈ B, Matrix.Agree (prod I H) y (realized I λ₀ G) := by
  obtain ⟨p,a,v⟩ := d.prefix_lock g h
  obtain ⟨q,b,l,u⟩ := g.directed _ hp _ a
  obtain ⟨x,hx⟩ := condition_nonempty (g.cond _ b)
  exact ⟨x,(below_iff.mp l).2.2 hx,v _ ((below_iff.mp u).2.2 hx)⟩

end Arena

end
end CanonicalContinuum.Coding
