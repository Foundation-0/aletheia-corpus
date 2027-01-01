import UniversalDet.Restored
import UniversalDet.SearchLedger

/-!
# External determination of all games in the canonical model

An ordinary winning strategy is required to belong to W. There is no
claim here that it belongs to the canonical inner model of W. The first
theorem specializes the published collapse disjunctions and the recent
Berkeley inputs exactly as in the main construction. The more general
version keeps the tower heights and collapse heights separate.
-/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Descriptive Search.Code Search.Code.Small Forcing
variable {W J X A : Z} {N : Z → Expanded} {L : Language} {δ : Ord}

theorem external_games (m : ModelsZFC W) (cnt : (W : Set Z).Countable)
    (large : UnboundedExtendibles W) (s : Source W J)
    (neeman : NeemanAtExtendibles) : AllGroundGames J W := by
  have sub : J ⊆ W := by
    obtain ⟨⟨n,_,rfl,b⟩,_⟩ := s
    exact b.canonical.describes.sub
  intro X hx ne A ha
  obtain ⟨d,lt,h⟩ := large _ (m.1.rankOrdinal (sub hx))
  obtain ⟨E,gen⟩ := collapse_exists m cnt h.2.1.1
  exact (s.pairs m cnt large d h X hx ne A ha).win neeman m h (sub hx) ne lt gen

/-- The two disjunctions in Neeman 6.7 and 6.10 at a single Woodin
height. As in Neeman.lean the witnesses are ordinal-labelled trees.
The complement in the collapse is recomputed on all the new plays. -/
def NeemanAt (W : Z) (δ : Ord) :=
  ∀ X ∈ rankIn W δ, X.Nonempty →
  ∀ γ : Ord, γ.toZFSet ∈ W → ∀ T : tree (Letter X × Letter γ.toZFSet), treeZ T ∈ W →
  ∀ E : Z, Collapsed W δ E →
    ((worldGames W X).Can .second (Projects T (Tracks W _)) ∨
      (worldGames E X).Can .first (fun x => ¬ Projects T (Tracks E _) x)) ∧
    ((worldGames W X).Can .first (Projects T (Tracks W _)) ∨
      (worldGames E X).Can .second (fun x => ¬ Projects T (Tracks E _) x))

/-- Consequences at cofinally many supercompact heights, separated
from the construction. Smallness of bounded ranks is the ordinary
inaccessibility conclusion. No tree or game conclusion occurs here. -/
def PaperHigh (W : Z) (N : Z → Expanded) (L : Language) :=
  ∀ α : Ord, α.toZFSet ∈ W → ∃ δ > α, δ.toZFSet ∈ W ∧ SolovayAt W δ ∧
    (∀ ξ < δ, ∃ β < δ, ∃ f ∈ W, Onto β.toZFSet (rankIn W ξ) f) ∧
    ∃ s : OrdinaryTower W δ, PaperAt s N L

def Disjunctions (W : Z) :=
  ∀ α : Ord, α.toZFSet ∈ W → ∃ δ > α, δ.toZFSet ∈ W ∧ NeemanAt W δ

theorem PaperHigh.high (m : ModelsZFC W) (cnt : (W : Set Z).Countable)
    (b : Canonical W N L) (p : PaperHigh W N L) : High W N L := by
  intro X hx
  obtain ⟨d,lt,hd,sol,small,s,paper⟩ := p _ (m.1.rankOrdinal hx)
  refine ⟨d,hd,lt,?_,s.system,paper.invariance cnt b.toInner⟩
  intro P R o size _ g gen V _ ev H full inside
  rw [Small.extension_eq (Iteration.raw_valuation ev m.1.trans).universe_eq]
  apply sol _ full g inside _ P R o gen
  obtain ⟨β,hβ,f,hf,surj⟩ := small _ size
  refine ⟨rankIn W P.rank,full.1 (m.1.rank_mem (m.1.rankOrdinal o.conditions)),
    rankIn_trans m.1.trans _,?_,β,hβ,f,full.1 hf,surj⟩
  intro z hz
  have k := gen.cond _ hz
  exact rankIn_iff.mpr ⟨m.1.trans _ o.conditions k,rank_lt_of_mem k⟩

theorem external_high (m : ModelsZFC W) (cnt : (W : Set Z).Countable)
    (b : Canonical W N L) (p : PaperHigh W N L) (neeman : Disjunctions W) :
    AllGroundGames (N W).carrier W := by
  intro X hx ne A ha
  have xw := b.describes.sub hx
  obtain ⟨d,lt,hd,k⟩ := neeman _ (m.1.rankOrdinal xw)
  obtain ⟨E,h⟩ := collapse_exists m cnt hd
  have o := Collapse.reverse_order m.1 (Collapse.neeman_in m.1 hd)
  obtain ⟨γ,ν,hγ,hν,t,ht,rep,cover⟩ :=
    pairs_at_order m cnt b (p.high m cnt b) o (Collapse.neeman_top d)
      (preserves_zfc m o) (Collapse.neeman_extensions m.1 d) _ hx ne _ ha
  have cases' := k X (rankIn_iff.mpr ⟨xw,lt⟩) ne
  exact world_determined h.1.1 (h.2.1 xw) t (Tracks W _) (Tracks E _)
    (Tracks W _) (Tracks E _) rep (cover E h)
    (cases' γ hγ _ ht.1 E h).2 (cases' ν hν _ ht.2 E h).1

/-- The same pair construction also works for any fixed set order. -/
theorem pair_high (m : ModelsZFC W) (cnt : (W : Set Z).Countable)
    (b : Canonical W N L) (p : PaperHigh W N L)
    {P R t : Z} (o : GroundOrder W P R) (h : IsTop P R t)
    {extensions : Z → Prop} (inc : Includes W P R extensions) :
    HasPairs (N W).carrier W extensions :=
  pairs_at_order m cnt b (p.high m cnt b) o h (preserves_zfc m o) inc

end
end UniversalDet.Companion
