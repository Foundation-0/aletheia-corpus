import ExteriorHigh.FlowPlan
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

def start (M Q K T E B a : Z) : Frame :=
  ⟨⟨Q,K,T,E,derived M K T E,moves K⟩,B,constants B a,emptyHistory K,a⟩

theorem build (m : ModelsZFC M) (u : UnboundedSupercompacts M) (d : SupercompactIn M δ)
    {χ : Ord} (a : χ.toZFSet ∈ rankIn M δ) (x : X ∈ rankIn M δ) (ne : X.Nonempty)
    (r : root ∈ T) (h : Stretch.System M (rankIn M δ) T E H)
    (g : Plan M (rankIn M δ) X A (upper M (rankIn M δ) T E root) χ.toZFSet B)
    (z : ∀ y : Play (Letter X), playZ y ∈ M → playZ y ∈ A →
      ∃ W ∈ M, Section.Falls M omegaZ (natZ 0) T X (playZ y) E root W) :
    Rich M X A χ := by
  let K := rankIn M δ
  let F := constants B χ.toZFSet
  have iF := constants_mem m.1 g.board (Preserve.low a)
  obtain ⟨C,w,c⟩ := Race.ceiling m.1 h.tree (Preserve.low x) h.edges
  obtain ⟨S,U,G,V,l,b,i,_⟩ := Race.stairs m u h.large w iF
  obtain ⟨Q,P,e,f,y,p,l',b'⟩ := Race.space m u h.cut l b
    (v := ![T,E,derived M K T E,moves K,B,F])
    (by
      intro n; fin_cases n
      exact h.tree; exact h.edges; exact h.facts; exact moves_mem m.1 h.cut h.large
      exact g.board; exact iF)
  have t : Race.Board Q K T E (derived M K T E) (moves K) :=
    ⟨f.model.1,y.top,(deep_cut m d).restrict y.lo,p 0,p 1,p 2,p 3,Race.access _,Race.live y u d h (p 0)⟩
  have q := f.model.1
  let s := start M Q K T E B χ.toZFSet
  have o : On M P X 0 s :=
    ⟨⟨⟨f,t⟩,x,r,p 4,p 5,plan_rule y (h.up r) g (isOrdinal_toZFSet χ) ne (p 4)⟩,
      g.empty,constant_entry g.empty,posZ_isFunc []⟩
  obtain ⟨v⟩ := walk e o
  obtain ⟨j,ij⟩ := ne
  refine v.homogeneous u (G := G) ⟨rfl,g.subset,m.1.trans _ e.domain f.mem,b'.top,
    b.deep.model.1.trans _ b.base l.base,b.deep,?_⟩ g.closed g.correct rfl ⟨_,ij⟩
  intro t' i' a' D' j'
  obtain ⟨W,k,w'⟩ := c t' i' (z _ i' a')
  have o' := l'.deep.model.1.trans _ i k
  exact ⟨S,U,W,G,V,l',o',Race.restrict_falls q y.lo (q.trans _ l'.top o') w',b',j'⟩

variable {t : tree (Letter X × Letter Y)}

theorem from_plan (m : ModelsZFC M) (u : UnboundedSupercompacts M) (d : SupercompactIn M δ)
    {χ : Ord} (a : χ.toZFSet ∈ rankIn M δ) (x : X ∈ rankIn M δ) (ne : X.Nonempty)
    (y : Y ∈ M) (i : treeZ t ∈ M)
    (g : Plan M (rankIn M δ) X A (upper M (rankIn M δ) (nodes t) (edgesOf M t) root) χ.toZFSet B)
    (f : ∀ r : Play (Letter X), playZ r ∈ M → playZ r ∈ A → ¬ Projects t (Tracks M Y) r) :
    Rich M X A χ := by
  obtain ⟨_,h⟩ := tree_system m.1 (m.1.rank_mem d.2.1.1) (Magidor.cut m.1 d) (Preserve.low x) y i
  exact build m u d a x ne (root_in t) h g (fun r k j =>
    Section.of_failure m (Preserve.low x) y i k (f r k j))

end
end UniversalDet.ExteriorHigh.Flow
