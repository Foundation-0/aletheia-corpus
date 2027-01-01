import Erdos1183.CleanLidSetup
import Erdos1183.WorldStrip

/-! The common sign strip supplies every supermask list frame. -/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n : ℕ} {G Ω ι : Type*}
    [Fintype G] [DecidableEq G] [DecidableEq ι]
    {p : Bank ι} {decode : (ι → Bool) → Ω}

def newBands (L : Finset ℕ) (J : ℕ) := L.filter (J ≤ ·)

theorem Sample.member (x : Sample P S L J) : x.row.val.1.i ∈ newBands L J :=
  mem_filter.mpr ⟨x.row.member,x.fresh⟩

namespace Setup
variable (v : Setup P S L J n G) (r : v.First Ω) (R : Ω → Record)

set_option maxHeartbeats 600000 in
def frame (h : List (Sample P S L J))
    (a : Strip P S (newBands L J) ι) (ha : a.Realizes (R ∘ decode) p) :
    (v.grid r R).Frame h p decode where
  scope x := univ.biUnion fun j : Fin x.row.val.1.n => a.footprint (x.row.val.1.point j)
  ext x := univ.biUnion fun j : Fin x.row.val.1.n =>
    a.support x.row.val.1.i (x.row.val.1.point j)
  base x f j := a.base f x.row.val.1.i (x.row.val.1.point j)
  sign x j := a.gpin x.row.val.1.i (x.row.val.1.point j)
  reads x _ := by
    intro f g he
    refine Prod.ext (funext fun j => ?_) rfl
    let z := x.row.val.1
    change ((R ∘ decode) f).incoming P z.i (z.point j) =
      ((R ∘ decode) g).incoming P z.i (z.point j)
    have hj := x.row.good.covers j
    rw [ha.start f _ x.member _ hj,ha.start g _ x.member _ hj]
    exact congrArg₂ Bool.xor (a.read _ x.member _ hj f g
      (fun _ hu => he _ (mem_biUnion.mpr ⟨j,mem_univ _,a.kept _ x.member _ hj hu⟩)))
      (he _ (mem_biUnion.mpr ⟨j,mem_univ _,a.marked _ x.member _ hj⟩))
  word x _ f := by
    funext j
    let z := x.row.val.1
    change ((R ∘ decode) f).incoming P z.i (z.point j) = _
    rw [ha.start f _ x.member _ (x.row.good.covers j)]
    simp only [Near.flip,draw,mem_filter,mem_univ,true_and]
    cases f (a.gpin z.i (z.point j)) <;> simp
  base_reads x _ := by
    intro f g he
    funext j
    exact a.read _ x.member _ (x.row.good.covers j) f g
      (fun _ hu => he _ (mem_biUnion.mpr ⟨j,mem_univ _,hu⟩))
  target _ _ := fun _ _ _ => rfl
  private_sign x _ j := by
    intro he
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp he
    exact a.free _ x.member _ (x.row.good.covers j) _ (x.row.good.covers k) hk
  fair x _ j := ha.fair _ x.member _ (x.row.good.covers j)
  same x _ j k := a.match_sign x.member (x.row.good.covers j) (x.row.good.covers k)
  named x _ y _ j := by
    intro he
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp he
    exact mem_image.mpr ⟨k,mem_univ _,(a.main _ x.member _ (x.row.good.covers j)
      _ (y.row.good.covers k) hk).symm⟩

end Setup
end
end Erdos1183.World.Lid
