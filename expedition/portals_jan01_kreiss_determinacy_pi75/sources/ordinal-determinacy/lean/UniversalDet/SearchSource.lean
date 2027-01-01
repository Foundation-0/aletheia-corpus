import UniversalDet.SearchDecision

/-!
# From the canonical comparison to absolute complements at one order

The support U is chosen before the tower height. The inputs in this file
make no reference to any forcing table, tree, branch or correctness test.
Tower facts are external, referring to Berkeley, 28 December 2026,
Theorem 2.3, Proposition 2.4 and the parameter observation of 2.6.
The stationary seed and definability of the relation forcing a given
pointwise image are ordinary stationary-tower inputs.
-/
namespace UniversalDet.Search.Code.Small
noncomputable section
open Iteration
variable {M P R o U Y B : Z} {δ : Ord} {N : Z → Expanded} {i : Image M}
    {L : Language} {extensions : Z → Prop}

/-- Comparison for one tower outcome on a support in the ground. -/
structure Outcome (M U : Z) (δ : Ord) (N : Z → Expanded) (L : Language) (i : Image M) where
  tower : Z
  collapse : Z
  towerZF : ModelsZF tower
  collapseZF : ModelsZF collapse
  baseT : M ⊆ tower
  targetIn : i.target ⊆ tower
  graph : graphOn U i.map ∈ tower
  targetEq : N i.target = N tower
  collapseEq : N tower = N collapse
  transitive : (N tower).carrier.IsTransitive
  ordinals : ∀ z ∈ tower, z.IsOrdinal → z ∈ (N tower).carrier
  lists : ∀ x : Play Z, seqZ x ∈ tower → (∀ n, x n ∈ (N tower).carrier) →
    seqZ x ∈ (N tower).carrier
  canonical : ExpandedMap (N M) (N i.target) i.map
  full : FullCollapse M δ collapse
  describes : Describes L collapse (N collapse)

def Outcome.compare (d : Outcome M U δ N L i) {c : Parameters} (w : Ground M c)
    (eq : c 0 = U) : Comparison w i N where
  tower := d.tower
  collapse := d.collapse
  towerZF := d.towerZF
  collapseZF := d.collapseZF
  baseT := d.baseT
  baseH := d.full.1
  targetIn := d.targetIn
  graph := by rw [eq]; exact d.graph
  targetEq := d.targetEq
  collapseEq := d.collapseEq
  canonicalIn := d.describes.sub
  transitive := d.transitive
  ordinals := d.ordinals
  lists := d.lists

/-- Internal clubs on countable subsets, with the cofinality instances
used by the proof. A stationary set must meet every such club. -/
def clubs (M U : Z) := {C : Z | C ⊆ CountableIn M U ∧ ClubIn M U C}

structure Tower (M U Y B : Z) (δ : Ord) (N : Z → Expanded) (L : Language) where
  Index : Type 1
  images : Index → Image M
  first : Index
  seed : ∀ A ∈ M, A ⊆ CountableIn M U → StationaryIn (clubs M U) A →
    ∃ k, imageSupport (images k).map U ∈ (images k).map A
  compare : ∀ k, Outcome M U δ N L (images k)
  formula : ImageFormula M Y images
  individual : FixedOn M Y images
  ψ : Form (Fin 2)
  S : Z
  defined : Defined (N M) B S ψ
  fixed : ∃ T ∈ M, ∀ k, (images k).map S = T

/-- Forcing data involving no games. The extension class may list only
some of the generic extensions of this order. -/
def Includes (M P R : Z) (extensions : Z → Prop) :=
  ∀ E, extensions E → ∃ g, Forcing.Generic M P R g ∧ Evaluates M E g

def PreservesZFC (M P R : Z) :=
  ∀ g, Forcing.Generic M P R g → ModelsZFC (Forcing.extension M g)

theorem extension_eq {E g : Z} (h : Evaluates M E g) : E = Forcing.extension M g :=
  ZFSet.ext fun z => (h z).trans (Forcing.eval_extension _ _ _).symm

theorem Order.absolute (a : Order M P R o Y) (ac : ChoiceIn M)
    (preserve : PreservesZFC M P R) (inc : Includes M P R extensions)
    (gen : ∃ g, Forcing.Generic M P R g)
    (hB : B ∈ M) (hd : δ.toZFSet ∈ M) (hP : P.rank < δ) (hR : R.rank < δ)
    (absorb : SmallAbsorption M δ) (D : Tower M a.support Y B δ N L) :
    AbsolutePair M Y B extensions := by
  obtain ⟨letters⟩ := form_table a.m a.inside D.first D.formula D.individual
  obtain ⟨T,hT,hfix⟩ := D.fixed
  let b : Binding M Y δ D.images := ⟨L,D.ψ,D.S,T,hT,hfix,hd,letters⟩
  let w := a.ground b.test hB
  let h : ExtendsZF M P R := fun g G => (preserve g G).1
  let d : Data M Y B extensions := {
    c := a.data b.test B
    alphabet := rfl
    payoff := rfl
    w := w
    full := a.full b.test B
    law := a.laws b.test hB
    Index := D.Index
    images := D.images
    δ := δ
    language := L
    test := Collapse.truth δ
    params := b.params a B
    tower := {
      N := N
      defn := D.defined
      clubs := clubs M a.support
      dom := fun _ hc => hc.1
      club := fun _ hc => hc.2
      seed := D.seed
      compare := fun k => (D.compare k).compare w rfl
      map := fun k => (D.compare k).canonical
      collapse := fun k => (D.compare k).full
      describe := fun k => (D.compare k).describes
    }
    inside := hd
    absorb := absorb
    names := a.nameData b.test hB hP hR h
    truth := b.truth a hB hP hR h
    ground := by
      obtain ⟨g,G⟩ := gen
      exact fun x hx => a.realized b.test hB hP hR h G x (a.inclusion G hx)
    new := by
      intro E he
      obtain ⟨g,G,ev⟩ := inc E he
      rw [extension_eq ev]
      exact fun x hx => a.realized b.test hB hP hR h G x hx
  }
  apply d.absolute ac
  intro E he
  obtain ⟨g,G,ev⟩ := inc E he
  rw [extension_eq ev]
  exact ⟨preserve _ G,a.inclusion G⟩

end
end UniversalDet.Search.Code.Small
