import Continuum.BodyGraph
namespace CanonicalContinuum.Cone
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R X S K J H G F T W B D Y E U A C L V p q r i j k x y z : Z}
variable {f : Z → Z}
variable {κ : UniversalDet.Ord}
local notation "K₀" => κ.toZFSet

local notation "A₀" => prod I K₀
local notation "L₀" => order I R K₀
local notation "U₀" => prod I C
local notation "P₀" => poset M I R K₀ I
local notation "S₀" => inclusion P₀
local notation "F₀" => graphOn A₀ (cellMap f)
local notation "σ" => impose A₀ U₀ F₀ B

theorem matrices (h : X ∈ P₀) : X ⊆ space M A₀ := by
  obtain ⟨_,_,_,v⟩ := whole_iff.mp h
  exact v.matrices

namespace Listing
variable (a : Arena M I R κ) (d : Listing M κ.toZFSet C f)
  (b : Split M (prod I κ.toZFSet) (order I R κ.toZFSet) (prod I C) B)
include a d b

theorem forward (h : X ∈ P₀) : σ X ∈ P₀ := by
  obtain ⟨V,v,k,r⟩ := whole_iff.mp h
  obtain ⟨T,s⟩ := d.push v (fun _ i => k.1 _ i)
  exact whole_iff.mpr ⟨T,s.image,d.closed_forward s k,
    (d.timing a.toBoard).transport b (d.cells a.base.order.conditions s) r⟩

theorem backward (h : Y ∈ P₀) (l : Y ⊆ B) : shrink M A₀ U₀ F₀ Y ∈ P₀ := by
  obtain ⟨T,t,k,r⟩ := whole_iff.mp h
  have sub := club_sub (fun _ i => k.1 _ i) (fun _ i => d.club.1 _ i) r b a.nonempty l
  obtain ⟨V,s⟩ := d.pull t sub
  exact whole_iff.mpr ⟨V,s.domain,d.closed_back s k,
    (d.timing a.toBoard).reflect (d.cells a.base.order.conditions s) r⟩

theorem iso : Iso M P₀ S₀ B σ := by
  have t := d.timing a.toBoard
  have w := a.forcing a.toBoard.all.1
  have e {x} (w : x ∈ P₀) := d.forward a b w
  have h : B ∈ P₀ := whole_iff.mpr ⟨_,d.cod,d.club,b⟩
  refine ⟨w,h,t.body_graph w.order.conditions b.body (fun _ v => e v),
    fun _ i => below_iff.mpr ⟨e i,h,sep_subset⟩,?_,?_,?_⟩
  · intro Y l
    obtain ⟨v,_,s⟩ := below_iff.mp l
    exact ⟨_,d.backward a b v s,t.inverse_right b s⟩
  · intro x u y v p
    exact (t.inverse_left b (matrices u)).symm.trans
      ((congrArg (shrink M A₀ U₀ F₀) p).trans (t.inverse_left b (matrices v)))
  intro x u y v
  rw [below_iff,below_iff,and_iff_right (e u),and_iff_right (e v),and_iff_right u,
    and_iff_right v,t.le b (matrices u) (matrices v)]

end Listing

theorem isomorphic (a : Arena M I R κ) (h : B ∈ P₀) : ∃ f, Iso M P₀ S₀ B f := by
  obtain ⟨C,c,b⟩ := club_iff.mp h
  obtain ⟨f,d⟩ := listing a.zfc a.big c
  exact ⟨_,d.iso a b⟩

theorem move (a : Arena M I R κ) (g : Generic M P₀ S₀ G) (h : B ∈ P₀) :
    ∃ H, Generic M P₀ S₀ H ∧ B ∈ H ∧ extension M H = extension M G := by
  obtain ⟨_,d⟩ := isomorphic a h
  exact d.through g

end
end CanonicalContinuum.Cone
