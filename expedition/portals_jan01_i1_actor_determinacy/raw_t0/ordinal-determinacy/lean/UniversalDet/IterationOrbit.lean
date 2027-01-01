import UniversalDet.IterationPermutation

/-! Density of the orbit of a condition with trivial prefix.
The dense open set is formed in the ground by separation on the
actual poset. Only ground automorphisms are used. -/
namespace UniversalDet.Iteration
open ZFSet Search.Code
noncomputable section

variable {P R L A D G H E r : Z} {α : Type}

theorem perm_formula (p r l a : α) :
    Expressible (fun _ v => Permutes (v p) (v r) (v l) (v a)) := by
  have e : Expressible (fun _ (v : α → Z) =>
      IsFunc (v p) (v p) (v a) ∧
      (∀ y ∈ v p, ∃ x ∈ v p, pair x y ∈ v a) ∧
      (∀ x ∈ v p, ∀ y ∈ v p, ∀ z ∈ v p, pair x z ∈ v a → pair y z ∈ v a → x = y) ∧
      (∀ x ∈ v p, ∀ y ∈ v p, ∀ u ∈ v p, ∀ t ∈ v p, pair x u ∈ v a → pair y t ∈ v a →
        (pair x y ∈ v r ↔ pair u t ∈ v r)) ∧ (∀ x ∈ v l, pair x x ∈ v a)) := by firstOrder
  obtain ⟨φ,h⟩ := e
  refine ⟨φ,fun W m S v hv => (h W m S v hv).trans ?_⟩
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
    fun h => ⟨h.func,h.onto,h.one,h.respects,h.fixes⟩⟩

def orbit (D P R L r : Z) :=
  P.sep fun q => ∃ a ∈ D, Permutes P R L a ∧ ∃ y ∈ P, pair r y ∈ a ∧ pair q y ∈ R

theorem orbit_mem (m : ModelsZF D) (hp : P ∈ D) (hr : R ∈ D)
    (hl : L ∈ D) (hm : r ∈ P) : orbit D P R L r ∈ D := by
  let v := ![P,R,L,r]
  have hv : InModel D v := by
    intro i
    fin_cases i
    · exact hp
    · exact hr
    · exact hl
    · exact m.trans _ hp hm
  have e : Expressible (fun W (u : Option (Fin 4) → Z) =>
      ∃ a ∈ W, Permutes (u (some 0)) (u (some 1)) (u (some 2)) a ∧
        ∃ y ∈ u (some 0), pair (u (some 3)) y ∈ a ∧ pair (u none) y ∈ u (some 1)) := by
    apply Expressible.bound
    apply Expressible.conj
    · apply perm_formula
    · firstOrder
  exact e.sep m hp v hv

/-- Compatibility of the two L restrictions, with s witnessing it.
This formulation also works for a preorder with redundant codes. -/
def PrefixCompatible (R L p q : Z) : Prop :=
  ∃ s ∈ L, ∀ t ∈ L, pair p t ∈ R ∨ pair q t ∈ R → pair s t ∈ R

def RelativeHomogeneous (D P R L : Z) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, PrefixCompatible R L p q →
    ∃ A ∈ D, Permutes P R L A ∧ ∃ y ∈ P, pair p y ∈ A ∧
      ∃ t ∈ P, pair t q ∈ R ∧ pair t y ∈ R

theorem orbit_dense (o : GroundOrder D P R) (hom : RelativeHomogeneous D P R L)
    (hm : r ∈ P) (triv : ∀ q ∈ P, PrefixCompatible R L r q) :
    Dense (fun p => p ∈ P) (relates R) (orbit D P R L r) := by
  refine ⟨fun _ h => (mem_sep.mp h).1,?_,?_⟩
  · intro q hq
    obtain ⟨A,hA,a,y,hy,hry,t,ht,htq,hty⟩ := hom _ hm q hq (triv _ hq)
    exact ⟨t,mem_sep.mpr ⟨ht,A,hA,a,y,hy,hry,hty⟩,htq⟩
  · intro q hq p hp hpq
    obtain ⟨_,A,hA,a,y,hy,hry,hqy⟩ := mem_sep.mp hq
    exact mem_sep.mpr ⟨hp,A,hA,a,y,hy,hry,o.trans _ _ _ hpq hqy⟩

/-- Move a given exterior generic through the master while leaving
its entire L restriction unchanged. -/
theorem move_generic (m : ModelsZF D) (e : ModelsZF E) (sub : D ⊆ E)
    (o : GroundOrder D P R) (hl : L ∈ D) (hom : RelativeHomogeneous D P R L)
    (hm : r ∈ P) (triv : ∀ q ∈ P, PrefixCompatible R L r q)
    (g : MeetsGround E (fun p => p ∈ P) (relates R) G) :
    ∃ A ∈ D, Permutes P R L A ∧
      MeetsGround E (fun p => p ∈ P) (relates R) (pull P A G) ∧
      r ∈ pull P A G ∧ ∀ x ∈ L, x ∈ pull P A G ↔ x ∈ G := by
  have hd := orbit_mem m o.conditions o.order hl hm
  obtain ⟨q,hq,h⟩ := g.meet _ (sub hd) (orbit_dense o hom hm triv)
  obtain ⟨_,A,hA,a,y,hy,hry,hqy⟩ := mem_sep.mp h
  exact ⟨A,hA,a,a.generic e (sub o.conditions) (sub hA) g,
    mem_sep.mpr ⟨hm,y,g.upward q hq y hy hqy,hry⟩,fun _ hx => a.fixed hx⟩

end
end UniversalDet.Iteration
