import ExteriorHigh.FlowDistinct
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}

open Descriptive

theorem branches_in (m : ModelsZF M) (hx : X ∈ M) (hk : K ∈ M) (b : B ∈ M) (c : Closed K B) :
    treeZ (branches X c) ∈ M := by
  let v := ![omegaZ,X,K]
  have eq : treeZ (branches X c) = Tower.relation Rel M v (Positions M X) B := by
    ext z
    constructor
    · intro h
      obtain ⟨⟨l,g⟩,rfl⟩ := mem_range.mp h
      change posZ (l.map Prod.snd) ∈ slice X K B (natZ l.length) (posZ (l.map Prod.fst)) at g
      exact relation_iff.mpr ⟨(positions_spec m hx _).mpr ⟨_,natZ_in_omega _,(node l).1⟩,
        (mem_sep.mp g).1,_,natZ_in_omega _,node l,(mem_sep.mp g).2.2⟩
    intro h
    obtain ⟨p,_,q,i,rfl,n,hn,⟨g,u⟩,d⟩ := (mem_sep.mp h).2
    obtain ⟨n,rfl⟩ := omegaZ_cases hn
    obtain ⟨l,rfl,rfl⟩ := posZ_onto g
    exact (section_mem c l _).mpr (mem_sep.mpr ⟨i,u,d⟩)
  rw [eq]
  exact relation_mem m rel_code (by intro i;fin_cases i;exact m.omega_mem;exact hx;exact hk)
    (positions_in m hx) b

theorem branch_test (c : Closed K B) (x : Play (Letter X)) (y : Play (Letter K)) :
    Branch (branches X c) x y ↔ ∀ i, posZ (prefixAt y i) ∈ tests K B x i := by
  unfold Branch
  apply forall_congr'
  intro i
  rw [tests_eq,← mem_treeZ,zip_prefix,section_mem,Search.prefix_length]

namespace Walk
variable {s : Frame} (r : Walk M P X s)


include r
theorem homogeneous (u : UnboundedSupercompacts M) (e : Envelope M X A s G)
    (c : Closed s.d.K s.B) (g : Correct M s.d.K X A s.B)
    {χ : Ord} (b : s.a = χ.toZFSet) (z : Letter X) :
    Rich M X A χ := by
  have m := r.base.outer.1
  have sub : s.d.Q ⊆ M := fun _ h => m.trans _ e.outer h
  refine ⟨s.d.K,r.label,r.system e b z,r.distinct e,r.represents e u g,branches X c,
    branches_in m (sub r.initial.visible) (e.mem m) (sub r.initial.board) c,
    fun l => ⟨_,r.slice_large e l,fun _ a => (section_mem c l _).mpr a⟩,?_⟩
  intro x hx
  constructor
  · rintro ⟨y,hy,p⟩
    exact g x hx y hy ((branch_test c x y).mp p)
  intro a
  obtain ⟨y,h,p⟩ := (r.represents e u g x hx).mpr a _
    (tests_mem m (sub r.initial.board) (e.mem m) (sub r.initial.visible) hx) (r.sections e x)
  exact ⟨y,h,(branch_test c x y).mpr p⟩
end Walk

end
end UniversalDet.ExteriorHigh.Flow
