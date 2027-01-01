import Foundations.TowerReduction

/-! For an internal family of countable subsets of an alphabet, the
club test is equivalent to evaluation at any one tower seed. This
is the instance of Theorem 2.8 needed for measures. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {M X A : Z} {δ η : Ord} {s : OrdinaryTower M δ}

theorem old_seed (m : ModelsZF M) (cnt : (M : Set Z).Countable)
    (s : OrdinaryTower M δ) (hx : X ∈ M) (lt : X.rank < δ)
    (fixed : FixedOn M X s.images) (k : s.Index) :
    imageSupport (s.images k).map X ∈ M := by
  obtain ⟨f⟩ := s.system.formula cnt hx lt
  let b := (s.images k).map
  have old (x : Z) (h : x ∈ X) : b x ∈ M := by
    obtain ⟨y,hy,w⟩ := fixed _ h
    exact (show (s.images k).map x ∈ M from (w k).symm ▸ hy)
  have r (x : Z) (h : x ∈ X) (y : Z) (hy : y ∈ M) :
      Holds M f.form (bindVar y (bindVar x f.env)) ↔ y = b x := by
    rw [f.exactImage x h y hy]
    refine ⟨fun a => (a k).symm,fun a i => ?_⟩
    obtain ⟨_,_,z⟩ := fixed x h
    exact (z i).trans ((z k).symm.trans a.symm)
  have t (x : Z) (h : x ∈ X) :
      ∃! y, y ∈ M ∧ Holds M f.form (bindVar y (bindVar x f.env)) :=
    ⟨b x,⟨old x h,(r x h _ (old x h)).mpr rfl⟩,fun _ l => (r x h _ l.1).mp l.2⟩
  obtain ⟨B,hb,q⟩ := m.repl _ f.form f.env f.inside X hx t
  have eq : imageSupport (s.images k).map X = B := by
    ext y
    rw [q]
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := mem_range.mp h
      exact ⟨old _ x.property,_,x.property,(r _ x.property _ (old _ x.property)).mpr rfl⟩
    rintro ⟨hy,x,hx,l⟩
    exact mem_range.mpr ⟨⟨x,hx⟩,((r x hx y hy).mp l).symm⟩
  rwa [eq]

theorem alphabet_images (cnt : (M : Set Z).Countable) (h : PaperAt s N language)
    (a : Alphabet (N M).carrier X) : FixedOn M X s.images := by
  intro x hx
  have k := alphabet_letters a hx
  exact s.common_old cnt (sub M k.1) k.2 (h.independent _ k)

theorem same_seed (h : PaperAt s N language) (a : Alphabet (N M).carrier X)
    (k l : s.Index) : imageSupport (s.images k).map X = imageSupport (s.images l).map X := by
  unfold imageSupport
  apply congrArg ZFSet.range
  funext x
  exact h.independent _ (alphabet_letters a x.property) k l

theorem trace_paper (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (hd : δ.toZFSet ∈ M) (h : PaperAt s N language) (b : Canonical M N language)
    (ha : A ∈ (N M).carrier) {z : Z} (hz : z ∈ M) (i k : s.Index) :
    z ∈ (s.images i).map A ↔ z ∈ (s.images k).map A := by
  obtain ⟨S,hs,ψ,d⟩ := b.parameter _ ha
  exact trace_of_name m cnt hd (compare_of_paper h) hs (h.independent _ hs) d hz i k

theorem single_seed (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (sc : SupercompactIn M δ) (h : PaperAt s N language) (b : Canonical M N language)
    (a : Alphabet (N M).carrier X) (hx : X ∈ M) (lt : X.rank < δ)
    (ha : A ∈ (N M).carrier) (p : A ⊆ CountableIn M X) (i : s.Index) :
    OnClub M X A ↔ imageSupport (s.images i).map X ∈ (s.images i).map A := by
  rw [seed_iff m hx (sc.2.1.limit m.1 sc.1.le) lt s (sub M ha) p]
  refine ⟨fun t => t i,fun t k => ?_⟩
  rw [same_seed h a k i]
  exact (trace_paper m cnt sc.2.1.1 h b ha (old_seed m.1 cnt s hx lt
    (alphabet_images cnt h a) i) i k).mp t

end
end UniversalDet.Foundations.Berkeley
