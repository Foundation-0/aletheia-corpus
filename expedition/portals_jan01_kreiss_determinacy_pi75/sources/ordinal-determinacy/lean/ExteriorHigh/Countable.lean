import ExteriorHigh.GameWin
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

variable {p q v z i k j' t f y x o u b c : Z}
open Descriptive
open Search.Code.Collapse

theorem collapsed_pair (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (cnt : (M : Set Z).Countable) (h : η.toZFSet ∈ M)
    (hx : X ∈ M) (abs : Absolute M X A) :
    ∃ E, Collapsed M η E ∧ ∃ U ∈ M, ∃ V ∈ M, ∃ t : PairTrees (Letter X) (Letter U) (Letter V),
      TreePairIn M t ∧ t.Represents (Tracks M _) (Tracks M _) (Tracks M _) (fun x => playZ x ∈ A) ∧
        t.Covers (Tracks E _) (Tracks E _) (Tracks E _) := by
  have i := neeman_in m.1 h
  have j := (neeman_top η).1
  have b : Forcing.Base M (neeman η) (reverse (neeman η)) := ⟨m.1,reverse_order m.1 i⟩
  obtain ⟨g,gen⟩ := Forcing.collapse_generic m.1 cnt h
  have k := reverse_generic (fun _ => neeman_mem) gen
  obtain ⟨μ,l,r⟩ := Race.contain m.1 unb (v := fun _ : Fin 1 => neeman η) (fun _ => i)
  obtain ⟨f,y,z⟩ := Magidor.onto_subset m l i
    (fun _ h => (Magidor.cut m.1 l).trans _ (r 0) h) ⟨_,j⟩
  obtain ⟨_,_,a,c,t,q,s,u⟩ := absolute_pair m.1 hx (abs μ l.2.1.1)
  have e : Collapsed M η (extension M g) :=
    ⟨b.zfc k m.2,b.ground k,g,gen,
      _,(valuation_iff m.1.trans).mpr (eval_extension _ _)⟩
  exact ⟨_,e,_,a,_,c,t,q,s,u _ ⟨_,_,b.order,⟨_,y,z⟩,_,k,eval_extension _ _⟩⟩

theorem rich_countable (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (cnt : (M : Set Z).Countable) (hx : X ∈ M) (ne : X.Nonempty)
    (abs : Absolute M X A) {χ : Ord} (a : χ.toZFSet ∈ M) :
    Rich M X A χ := by
  obtain ⟨δ,d,b⟩ := Race.contain m.1 unb (v := ![X,χ.toZFSet])
    (by intro i;fin_cases i;exact hx;exact a)
  have k := m.1.rank_mem d.2.1.1
  obtain ⟨η,j,w⟩ := Race.contain m.1 unb (v := fun _ : Fin 1 => rankIn M δ) (fun _ => k)
  obtain ⟨E,col,U,i,V,l,t,h,p,c⟩ := collapsed_pair m unb cnt j.2.1.1 hx abs
  have r := game_win m unb d j col (w 0) (b 0) ne (b 1) i l h c
  obtain ⟨B,g⟩ := plan m.1 k (Magidor.cut m.1 d) (b 0) i r (fun x a => (p x a).1.mp)
  exact from_plan m unb d (b 1) (b 0) ne l h.2 g (fun x i a z => (p x i).2.mp z a)

theorem countable (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (cnt : (M : Set Z).Countable) (hx : X ∈ M) (ne : X.Nonempty)
    (abs : Absolute M X A) {χ : Ord} (a : χ.toZFSet ∈ M) :
    Homogeneous M X A χ :=
  (rich_countable m unb cnt hx ne abs a).forget

end
end UniversalDet.ExteriorHigh.Flow
