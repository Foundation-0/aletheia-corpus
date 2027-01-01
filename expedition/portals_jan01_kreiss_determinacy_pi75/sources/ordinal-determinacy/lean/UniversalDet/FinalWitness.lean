import UniversalDet.FinalChain

/-! Stronger conclusions recorded separately for the same witness.
Order-by-order complements quantify over every generic extension
of the final model by the specified order. -/
namespace UniversalDet.Construction
noncomputable section
open ZFSet Search.Code Forcing Limit
variable {M D W G P R : Z} {Ω : Cardinal.{0}} {L : Language}
    {g : Ord → Ord} {K : Ord}

def PairsAtEveryOrder (D W : Z) :=
  ∀ P R t, GroundOrder W P R → IsTop P R t →
    HasPairs D W (fun E => ∃ G, Generic W P R G ∧ Iteration.Evaluates W E G)

structure Witness (D W : Z) : Prop where
  world : FinalWorld W
  ground : ModelsZF D
  choice : DC D
  sub : D ⊆ W
  ordinals : ∀ i : Ord, i.toZFSet ∈ W → i.toZFSet ∈ D
  plays : OldPlays D W
  games : AllGroundGames D W
  pairs : PairsAtEveryOrder D W
  presentation : ∃ U G P R, (D : Set Z).Countable ∧ Presented restoration U D G P R ∧
    CofinalCuts restoration D G P R ∧ W = extension D G

theorem witness (n : NeemanAtExtendibles)
    (c : PresentedFrame restoration (chain Ω L) g Ω.ord K P R)
    {B : Ord → Prop} (u : c.Supported B)
    (h : Source (extension (c.D c.κ) c.G) (Successor.next restoration L (c.D c.κ))) :
    Witness (c.D c.κ) (extension (c.D c.κ) c.G) := by
  have fw := final n c u h
  rw [← next_hull c (following K)] at h
  have cnt := c.collapse.stage_count c.frame.bound
  have count := extension_countable cnt c.G
  have m := u.model
  have large := u.extendibles
  have v := c.presented
  have old := v.old u.basis.dc u.cuts
  have q := c.frame.diagonal v.sub old m
  refine ⟨fw,u.basis.model,u.basis.dc,v.sub,fun _ => v.ordinals,old,
    q.allGames n large (fun _ k => collapse_exists m count k.2.1.1)
      (h.pairs m count large),?_,_,_,_,_,cnt,v,u.cuts,rfl⟩
  intro A S t ord ht
  have b : Base (extension (c.D c.κ) c.G) A S := ⟨m.1,ord⟩
  apply q.pairs _ (h.pairs_order m count large ord ht (fun _ k => k))
  rintro E ⟨G,gen,ev⟩
  rw [Small.extension_eq ev]
  exact ⟨b.zf gen,b.ground gen⟩

end
end UniversalDet.Construction
