import UniversalDet.SearchTower
import UniversalDet.IterationRank

/-!
# Exact separation of the §2 external premises

The external manuscript is the Berkeley Inner Model Theory Group's
*A canonical model of set theory*, 28 December 2026, pp. 3–5.
The alphabet and parameters below have no reference to games. For the
diagonal application a cofinal family of extendibles may be used for
the tower heights, by the usual implication to supercompactness.
-/
namespace UniversalDet.Search.Code.Small
noncomputable section
open ZFSet
variable {M X Y B P R o : Z} {N : Z → Expanded} {L : Language} {δ : Ord}

/-- Canonical sets of ordinals by Berkeley 2.7. -/
def OrdSet (J S : Z) := S ∈ J ∧ ∀ z ∈ S, ZFSet.IsOrdinal z

/-- A Cη, with the ambient membership in J stated separately. -/
def Alphabet (J Y : Z) :=
  ∃ η : Ord, η.toZFSet ∈ J ∧ ∀ z : Z, z ∈ Y ↔ z ∈ J ∧ z ⊆ η.toZFSet

theorem alphabet_letters {J : Z} (h : Alphabet J Y) {z : Z} (hz : z ∈ Y) : OrdSet J z := by
  obtain ⟨η,_,defn⟩ := h
  obtain ⟨hj,sub⟩ := (defn z).mp hz
  exact ⟨hj,fun _ h' => (isOrdinal_toZFSet η).mem (sub h')⟩

/-- Inner-model facts from Definition 2.2 and Proposition 2.4.
The canonical predicate is interpreted by the same language in each
ambient universe. -/
structure Inner (M : Z) (N : Z → Expanded) (L : Language) : Prop where
  describes : Describes L M (N M)
  zf : ModelsZF (N M).carrier
  ordinals : ∀ z ∈ M, z.IsOrdinal → z ∈ (N M).carrier
  closed : ∀ x : Play Z, seqZ x ∈ M → (∀ n, x n ∈ (N M).carrier) → seqZ x ∈ (N M).carrier

/-- The first part of 2.4 for nonempty sets. The parameter observation
is the first sentence in the proof of Lemma 2.6, at arbitrary sets A. -/
structure Canonical (M : Z) (N : Z → Expanded) (L : Language) : Prop extends Inner M N L where
  surj : ∀ X ∈ (N M).carrier, ZFSet.Nonempty X → ∃ Y ∈ (N M).carrier,
    Alphabet (N M).carrier Y ∧ ∃ F ∈ (N M).carrier, Onto Y X F
  parameter : ∀ A ∈ (N M).carrier, ∃ S, OrdSet (N M).carrier S ∧
    ∃ ψ, Defined (N M) A S ψ

/-- The actual equalities are equalities of expanded structures. The
existential H is a full collapse extension in the exterior universe.
With a countable transitive ground one can realize the further forcing
extension mentioned in Berkeley 2.3(4). -/
structure Invariance (s : TowerSystem M δ) (N : Z → Expanded) (L : Language) : Prop where
  fixed : ∀ S, OrdSet (N M).carrier S → ∃ T ∈ M, ∀ k, (s.images k).map S = T
  target : ∀ k, Describes L (s.images k).target (N (s.images k).target)
  tower : ∀ k, Inner (Forcing.extension M (s.filters k)) N L
  same : ∀ k, N (s.images k).target = N (Forcing.extension M (s.filters k))
  common : ∀ k, ∃ H, FullCollapse M δ H ∧
    Describes L H (N H) ∧ N (Forcing.extension M (s.filters k)) = N H

/-- A cofinal supply of stationary towers, with small forcing absorption
for the full collapse. In the intended application δ is supercompact.
The explicit parameters U, Y and B of the intermediate tower structure
do not occur here. -/
def High (M : Z) (N : Z → Expanded) (L : Language) :=
  ∀ x ∈ M, ∃ δ : Ord, δ.toZFSet ∈ M ∧ x.rank < δ ∧ SmallAbsorption M δ ∧
    ∃ s : TowerSystem M δ, Invariance s N L

def AtExtendibles (M : Z) (N : Z → Expanded) (L : Language) :=
  ∀ δ, ExtendibleIn M δ → SmallAbsorption M δ ∧
    ∃ s : TowerSystem M δ, Invariance s N L

theorem high_of_extendibles (m : ModelsZF M) (large : UnboundedExtendibles M)
    (h : AtExtendibles M N L) : High M N L := by
  intro x hx
  obtain ⟨δ,bound,e⟩ := large _ (m.rankOrdinal hx)
  exact ⟨δ,e.2.1.1,bound,h δ e⟩

namespace Invariance
variable {s : TowerSystem M δ} (h : Invariance s N L)
include h

theorem outcome (hd : δ.toZFSet ∈ M) (base : Inner M N L) (k : s.ImageIndex)
    {U : Z} (hu : U ∈ M) (small : U.rank < δ) :
    Nonempty (Outcome M U δ N L (s.images k)) := by
  obtain ⟨H,full,descr,eq⟩ := h.common k
  have v := full_collapse_zf s.base.model hd full
  have top := s.top.member (s.gen k)
  exact ⟨Forcing.extension M (s.filters k),H,s.models k,v,
    Forcing.ground_in s.base.model (Forcing.eval_extension _ _) top (s.base.point s.top.1),
    s.target k,s.graph hu small k,h.same k,eq,(h.tower k).zf.trans,(h.tower k).ordinals,
    (h.tower k).closed,expanded_map base.describes (h.target k),full,descr⟩

theorem instance_at (count : (M : Set Z).Countable) (base : Canonical M N L)
    (hy : Y ∈ M) (alphabet : Alphabet (N M).carrier Y) (hB : B ∈ (N M).carrier)
    (hd : δ.toZFSet ∈ M) {U : Z} (hu : U ∈ M) (hne : ZFSet.Nonempty U) (us : U.rank < δ) (ys : Y.rank < δ) :
    Nonempty (Tower M U Y B δ N L) := by
  obtain ⟨k₀⟩ := s.some_index count
  obtain ⟨formula⟩ := s.formula count hy ys
  obtain ⟨S,ord,ψ,defn⟩ := base.parameter B hB
  exact ⟨s.ImageIndex,s.images,k₀,s.seed _ hu hne us,
    fun k => Classical.choice (h.outcome hd base.toInner k hu us),formula,
    fun z hz => h.fixed z (alphabet_letters alphabet hz),ψ,S,defn,h.fixed S ord⟩

end Invariance

theorem high_enough (m : ModelsZF M) (high : High M N L) (a : Order M P R o Y) :
    ∃ δ : Ord, δ.toZFSet ∈ M ∧ P.rank < δ ∧ R.rank < δ ∧
      a.support.rank < δ ∧ Y.rank < δ ∧ SmallAbsorption M δ ∧
      ∃ s : TowerSystem M δ, Invariance s N L := by
  let u := ({P,R} : Z)
  let v := ({a.support,Y} : Z)
  have hu : u ∈ M := m.pair _ a.base.order.conditions _ a.base.order.order
  have hv : v ∈ M := m.pair _ a.support_mem _ a.inside
  obtain ⟨δ,hd,lt,h⟩ := high _ (m.pair _ hu _ hv)
  have ul := (rank_lt_of_mem (show u ∈ ({u,v} : Z) by simp)).trans lt
  have vl := (rank_lt_of_mem (show v ∈ ({u,v} : Z) by simp)).trans lt
  exact ⟨δ,hd,(rank_lt_of_mem (show P ∈ u by simp [u])).trans ul,
    (rank_lt_of_mem (show R ∈ u by simp [u])).trans ul,
    (rank_lt_of_mem (show a.support ∈ v by simp [v])).trans vl,
    (rank_lt_of_mem (show Y ∈ v by simp [v])).trans vl,h⟩

/-- Every nonempty alphabet and every payoff of the canonical model,
for all extensions of this order. -/
theorem pairs_at_order (m : ModelsZFC M) (count : (M : Set Z).Countable)
    (base : Canonical M N L) (high : High M N L)
    (ord : GroundOrder M P R) (ht : Forcing.IsTop P R o)
    (preserve : PreservesZFC M P R)
    {extensions : Z → Prop} (inc : Includes M P R extensions) :
    HasPairs (N M).carrier M extensions := by
  have sub := base.describes.sub
  have ext (E : Z) (he : extensions E) : ModelsZF E ∧ M ⊆ E := by
    obtain ⟨g,G,ev⟩ := inc _ he
    exact ⟨extension_eq ev ▸ (preserve g G).1,Forcing.ground_in m.1 ev (ht.member G)
      (m.1.trans _ ord.conditions ht.1)⟩
  refine hasPairs_of_alphabets m base.zf sub base.closed ext
    (Alphabet (N M).carrier) base.surj ?_
  intro Y hy alphabet ne B hB
  obtain ⟨y,hyY⟩ := ne
  let a : Order M P R o Y := ⟨⟨m.1,ord⟩,ht,sub hy,⟨y,hyY⟩⟩
  obtain ⟨δ,hd,hp,hr,hu,hy',absorb,s,h⟩ := high_enough m.1 high a
  obtain ⟨D⟩ := h.instance_at count base a.inside alphabet hB.1 hd a.support_mem
    ⟨y,a.letters hyY⟩ hu hy'
  obtain ⟨g,G,_⟩ := a.base.through count ht.1
  exact a.absolute m.2 preserve inc ⟨g,G⟩ (sub hB.1) hd hp hr absorb D

end
end UniversalDet.Search.Code.Small
