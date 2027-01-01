import UniversalDet.InternalPull
import UniversalDet.SearchForcing

/-!
# The two collapse disjunctions, with actual ordinal witnesses

The external input here is a SPECIAL CASE of Neeman 6.7 and 6.10.
Use an extendible (Magidor, hence supercompact, hence Woodin by Jech,
Set Theory, Exercise 34.1). We do not assume a determinacy theorem about
complementing pairs. Col(ω,δ) collapses δ itself. It is not the order
Col(ω,<δ) used in the stationary-tower comparison.
-/
namespace UniversalDet
noncomputable section
open ZFSet Descriptive Search.Code

def FiniteCollapse (δ : Ord) (p : Z) : Prop :=
  (∃ l : List Z, ∀ x : Z, x ∈ p ↔ x ∈ l) ∧ UniqueValues p ∧
  p ⊆ prod omegaZ δ.toZFSet

def Collapsed (W : Z) (δ : Ord) (E : Z) : Prop :=
  ModelsZFC E ∧ W ⊆ E ∧
  ∃ g, MeetsGround W (FiniteCollapse δ) (fun p q => q ⊆ p) g ∧
    ∃ val, Valuation W E g val

abbrev Tracks (V X : Z) : Play (Letter X) → Prop := (worldGames V X).play

def NeemanAtExtendibles : Prop :=
  ∀ W : Z, ModelsZFC W → ∀ δ : Ord, ExtendibleIn W δ →
  ∀ X : Z, X ∈ rankIn W δ → X.Nonempty →
  ∀ γ : Ord, γ.toZFSet ∈ W → ∀ T : tree (Letter X × Letter γ.toZFSet), treeZ T ∈ W →
  ∀ E : Z, Collapsed W δ E →
    ((worldGames W X).Can .second (Projects T (Tracks W _)) ∨
      (worldGames E X).Can .first (fun x => ¬ Projects T (Tracks E _) x)) ∧
    ((worldGames W X).Can .first (Projects T (Tracks W _)) ∨
      (worldGames E X).Can .second (fun x => ¬ Projects T (Tracks E _) x))

/-- One pair of ground trees. The quantified extension may contain new
input plays and new sequences of witnesses. -/
def AbsolutePair (W X A : Z) (extensions : Z → Prop) : Prop :=
  ∃ γ ν : Ord, γ.toZFSet ∈ W ∧ ν.toZFSet ∈ W ∧
    ∃ t : PairTrees (Letter X) (Letter γ.toZFSet) (Letter ν.toZFSet),
      TreePairIn W t ∧
      t.Represents (Tracks W X) (Tracks W _) (Tracks W _) (fun x => playZ x ∈ A) ∧
      ∀ E, extensions E → t.Covers (Tracks E X) (Tracks E _) (Tracks E _)

variable {W X Y A B : Z} {extensions : Z → Prop}

theorem AbsolutePair.reduce (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W)
    (ext : ∀ E, extensions E → ModelsZF E ∧ W ⊆ E)
    {f : Letter X → Letter Y} (r : Reduces W f A B)
    (p : AbsolutePair W Y B extensions) :
    AbsolutePair W X A extensions := by
  obtain ⟨γ,ν,hγ,hν,t,ht,rep,cover⟩ := p
  let I := { E : Z // extensions E }
  obtain ⟨g,h⟩ := r.pullback m m.omega_mem hx hy (fun i : I => i.val)
    (fun i => (ext i.val i.property).1) (fun i => (ext i.val i.property).2)
    t (fun E => Tracks E _) (fun E => Tracks E _) rep (fun i => cover _ i.property)
  exact ⟨γ,ν,hγ,hν,t.inverse f,ht.inverse m hx hy hγ hν f r.1,g,
    fun E he => h ⟨E,he⟩⟩

theorem AbsolutePair.win (N : NeemanAtExtendibles)
    (m : ModelsZFC W) {δ : Ord} (hd : ExtendibleIn W δ)
    (hx : X ∈ W) (ne : X.Nonempty) (r : X.rank < δ)
    {E : Z} (he : Collapsed W δ E)
    (p : AbsolutePair W X A (Collapsed W δ)) :
    WinnerIn W X A := by
  obtain ⟨γ,ν,hγ,hν,t,ht,rep,cover⟩ := p
  have cases' := N W m δ hd X (rankIn_iff.mpr ⟨hx,r⟩) ne
  exact world_determined he.1.1 (he.2.1 hx) t (Tracks W _) (Tracks E _)
    (Tracks W _) (Tracks E _) rep (cover E he)
    (cases' γ hγ _ ht.1 E he).2 (cases' ν hν _ ht.2 E he).1
end
end UniversalDet
