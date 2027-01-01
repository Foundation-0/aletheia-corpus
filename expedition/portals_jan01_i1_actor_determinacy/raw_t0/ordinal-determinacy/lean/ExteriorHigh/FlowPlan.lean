import ExteriorHigh.FlowOutput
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


def Guard (ω K a v : Z) :=
  ∀ i ∈ ω, ∀ k ∈ ω, ∀ I ∈ K, ∀ A ∈ K, ∀ d ∈ K,
    d = pair I A → Tag K i k d v → a ∈ I

structure Plan (M K X A U a B : Z) : Prop where
  board : B ∈ M
  subset : B ⊆ Positions M K
  empty : posZ ([] : List (Letter K)) ∈ B
  closed : Closed K B
  correct : Correct M K X A B
  step : ∀ p ∈ B, ∃ v ∈ K, pair p v ∈ legal M K X U ∧ Guard omegaZ K a v ∧
    ∀ w ∈ K, Response K v w → ∀ x ∈ X, Sends M omegaZ K p v w x B

def constants (B a : Z) := prod (prod {B} B) {a}

theorem constants_mem (m : ModelsZF M) (b : B ∈ M) (i : a ∈ M) :
    constants B a ∈ M := m.product (m.product (m.sing b) b) (m.sing i)

theorem constant_entry {p : Z} (h : p ∈ B) :
    pair (pair B p) a ∈ constants B a :=
  pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,h⟩,mem_singleton.mpr rfl⟩

theorem plan_rule (d : Race.Window M Q K) (label : row K D root ∈ M)
    (r : Plan M K X A (row K D root) a B) (o : a.IsOrdinal)
    (ne : X.Nonempty) (b : B ∈ Q) :
    Rule Q omegaZ (natZ 0) K X D (moves K) B (constants B a) := by
  rintro p i y hy ⟨_,_,rfl,g⟩
  have ey : y = a := mem_singleton.mp (pair_mem_prod.mp g).2
  subst y
  obtain ⟨v,l,k,h,t⟩ := r.step p i
  have u := small_mem label (show row K D root ⊆ K from sep_subset)
  have z : root = pair (natZ 0) (natZ 0) := by simp [root,natZ]
  refine ⟨Listing.ordinal_iff.mpr o,v,l,l,
    ⟨root,d.inner.ordered d.inner.empty d.inner.empty,z,_,d.wide u,row_iff.mpr rfl,
      d.legal u (legal_iff.mp k).2.2⟩,h,?_⟩
  intro w hw j
  have go : ∀ x ∈ X, Down Q omegaZ K B (constants B a) p a v w x := by
    intro x hx
    obtain ⟨z,lz,r',q,iq,m⟩ := t w hw j x hx
    exact ⟨_,iq,a,hy,iq,rfl,⟨_,d.inner.ordered b (d.inner.trans _ b iq),rfl,constant_entry iq⟩,
      z,lz,r',Race.shorten d.inner m⟩
  obtain ⟨x,hx⟩ := ne
  exact ⟨⟨_,hx,go _ hx⟩,go⟩

end
end UniversalDet.ExteriorHigh.Flow
