import UniversalDet.SearchOrdinary

/-!
# Literature ledger and end of the moving-letter construction

This is a conditional theorem over transitive set models. All entries
below are premises, not axioms. In particular the recent manuscript is
an external input and its proofs have not been checked in Lean here.

* Berkeley Inner Model Theory Group, *A canonical model of set theory*,
  28 December 2026, https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf
  (SHA-256 17fd4321ed9e91a99fad8a692cd6fb0c8f9fd7fa44a46cde23b69def5b3a2a57).
  The standing assumption on p. 2 is a proper class of supercompacts.
  For the present instance take a proper class of extendibles, using
  the usual large-cardinal implications to supercompactness and hence
  to inaccessibility, and the persistence of sufficiently high
  supercompacts under set forcing. These implications are part of the
  external specialization, not the small-rank calculation proved below.
* Definition 2.2 supplies the uniform pure membership formulas and the
  inner-model properties of Small.Inner. The unary predicate codes the
  club-filter predicate on pairs, restricted to the carrier and false
  outside it. Proposition 2.4 supplies countable closure in the appropriate
  ambient model, and a surjection in the inner model onto each nonempty
  member. Theorem 2.7 identifies the alphabets and ordinal sets. The
  parameter clause in Small.Canonical is the observation at the start
  of the proof of Lemma 2.6, applied to membership in a given set.
* The countable stationary tower of height δ supplies Small.OrdinaryTower.
  The seed domain and criterion are the standard tower facts used at
  the start of the proof of 2.8, for U in the ground V_δ. The name
  clause is ordinary amenability in the forcing extension and the
  forcing theorem for the uniformly defined restriction of the generic
  ultrapower. This clause allows the restriction to vary with the filter.
  No ground restriction of the embedding is assumed.
* Theorem 2.3(2), with 2.7, gives independence in PaperAt. The equalities
  of expanded structures are 2.3(3) and 2.3(4). In (4) choose the
  comparison collapse after further forcing over the tower extension.
  For a countable transitive ground this witness can be realized in the
  ambient universe. We need only its existence there. The comparison
  collapse need not belong to the tower extension. In particular no
  inclusion of the entire tower extension in the collapse is assumed.
* Sakai and Tanno, DOI 10.60866/CAM.289, Fact 5 (p. 235) in the case of
  a generic filter as parameter supplies SolovayAt, as specified in
  SearchAbsorption. It concerns a full collapse below δ. The input
  for Neeman is instead a collapse of θ. These are independent heights.
* The equality identifying the canonical inner carrier with a specified
  J is separate. For an application to an iteration it has to be proved
  for that iteration. No identification with an iteration stage is
  contained in Berkeley or in the definition of PaperAt.

In particular, neither Berkeley 2.10 nor any tree production,
determinacy or restoration theorem is an input to this construction.
-/
namespace UniversalDet.Search.Code
noncomputable section
open UniversalDet.Search.Code.Small
variable {M J P R t : Z} {N : Z → Expanded} {L : Language} {δ : Ord}

/-- Comparison at a single qualifying height, as stipulated in 2.3. -/
structure PaperAt (s : OrdinaryTower M δ) (N : Z → Expanded) (L : Language) : Prop where
  independent : ∀ S, OrdSet (N M).carrier S → ∀ k l,
    (s.images k).map S = (s.images l).map S
  target : ∀ k, Describes L (s.images k).target (N (s.images k).target)
  tower : ∀ k, Inner (Forcing.extension M (s.filters k)) N L
  same : ∀ k, N (s.images k).target = N (Forcing.extension M (s.filters k))
  common : ∀ k, ∃ H, FullCollapse M δ H ∧ Describes L H (N H) ∧
    N (Forcing.extension M (s.filters k)) = N H

theorem PaperAt.invariance {s : OrdinaryTower M δ} (d : PaperAt s N L)
    (c : (M : Set Z).Countable) (b : Inner M N L) : Invariance s.system N L :=
  ⟨fun _ h => s.common_old c (b.describes.sub h.1) h.2 (d.independent _ h),
    d.target,d.tower,d.same,d.common⟩

/-- Berkeley and ordinary tower data at extendible heights. -/
structure Berkeley (M : Z) (N : Z → Expanded) (L : Language) : Prop where
  canonical : Canonical M N L
  towers : ∀ δ, ExtendibleIn M δ → ∃ s : OrdinaryTower M δ, PaperAt s N L

def Solovay (M : Z) := ∀ δ, ExtendibleIn M δ → SolovayAt M δ

/-- The premises for a specified set J. -/
def Source (M J : Z) :=
  (∃ N L, (N M).carrier = J ∧ Berkeley M N L) ∧ Solovay M

theorem Berkeley.source (b : Berkeley M N L) (sol : Solovay M)
    (identify : (N M).carrier = J) : Source M J :=
  ⟨⟨N,L,identify,b⟩,sol⟩

theorem Berkeley.high (b : Berkeley M N L) (sol : Solovay M) (m : ModelsZFC M)
    (count : (M : Set Z).Countable) (large : UnboundedExtendibles M) : High M N L := by
  apply high_of_extendibles m.1 large
  intro δ e
  obtain ⟨s,d⟩ := b.towers _ e
  exact ⟨small_absorption m e (sol _ e),s.system,d.invariance count b.canonical.toInner⟩

/-- One pair per alphabet and payoff for all generics of a fixed order.
The order and top are arbitrary, not required to be a collapse. -/
theorem Source.pairs_order (s : Source M J) (m : ModelsZFC M)
    (count : (M : Set Z).Countable) (large : UnboundedExtendibles M)
    (ord : GroundOrder M P R) (ht : Forcing.IsTop P R t)
    {extensions : Z → Prop} (inc : Includes M P R extensions) :
    HasPairs J M extensions := by
  obtain ⟨⟨N,L,rfl,b⟩,sol⟩ := s
  exact pairs_at_order m count b.canonical (b.high sol m count large) ord ht
    (preserves_zfc m ord) inc

/-- For Neeman the pair covers all extensions by the given collapse,
including their plays missing from the ground. -/
theorem Source.pairs (s : Source M J) (m : ModelsZFC M)
    (count : (M : Set Z).Countable) (large : UnboundedExtendibles M)
    (θ : Ord) (hθ : ExtendibleIn M θ) : HasPairs J M (Collapsed M θ) :=
  s.pairs_order m count large
    (Collapse.reverse_order m.1 (Collapse.neeman_in m.1 hθ.2.1.1))
    (Collapse.neeman_top θ) (Collapse.neeman_extensions m.1 θ)

end
end UniversalDet.Search.Code
