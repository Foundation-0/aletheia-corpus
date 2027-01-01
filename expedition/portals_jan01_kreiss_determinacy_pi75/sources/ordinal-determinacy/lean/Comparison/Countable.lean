import Comparison.Measure
import UniversalDet.SuccessorWalk

/-! Countable choice by DC and internal countable unions.
The output of the choice lemma is an old sequence with a covering
property. No well-order or global selector on the codomain is used. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Limit.Packing
variable {R K W : Z}

theorem cover (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) (hr : R ∈ D)
    (h : s ∈ CountableIn D Y) (ne : X.Nonempty)
    (tot : ∀ a ∈ s, ∃ x ∈ X, pair x a ∈ R) :
    ∃ p : Play (Letter X), playZ p ∈ D ∧ ∀ a ∈ s, ∃ n, pair (p n).val a ∈ R := by
  have base : Base D X (prod X X) :=
    ⟨m,hx,m.product hx hx,fun _ e => e,fun _ e => pair_mem_prod.mpr ⟨e,e⟩,
      fun _ _ _ a b => pair_mem_prod.mpr ⟨(pair_mem_prod.mp a).1,(pair_mem_prod.mp b).2⟩⟩
  by_cases k : s.Nonempty
  · have ext (x : Z) (e : x ∈ X) (a : Z) (ha : a ∈ s) :
        ∃ y ∈ X, relates (prod X X) y x ∧ pair y a ∈ R := by
      obtain ⟨y,hy,t⟩ := tot a ha
      exact ⟨y,hy,pair_mem_prod.mpr ⟨hy,e⟩,t⟩
    obtain ⟨p,hp,_,ok⟩ := Successor.cover_countable base dc hr h k ne ext
    exact ⟨p,hp,ok⟩
  obtain ⟨x,e⟩ := ne
  obtain ⟨p,hp,_⟩ := dc _ hx _ (m.product hx hx)
    (fun _ t => ⟨_,e,pair_mem_prod.mpr ⟨t,e⟩⟩) ⟨x,e⟩
  exact ⟨p,hp,fun _ t => (k ⟨_,t⟩).elim⟩

theorem omega_small (m : ModelsZF D) (s : omegaZ ⊆ X) : omegaZ ∈ CountableIn D X :=
  count_of_lists m m.omega_mem s (Lists.idle m m.omega_mem)

theorem square_small (m : ModelsZF D) (h : s ∈ CountableIn D X) (inc : prod s s ⊆ Y) :
    prod s s ∈ CountableIn D Y := by
  have hs := (countable_parts h).1
  have hh := m.product m.omega_mem m.omega_mem
  have ls := (lists_of_count h m).square m m.omega_mem hs
  exact count_of_lists m (m.product hs hs) inc
    ((square m m.omega_mem le_rfl).chain ls m m.omega_mem hh (m.product hs hs))

def ListsAll (w f a : Z) :=
  (∀ i ∈ w, ∀ x ∈ a, ∀ y ∈ a, pair i x ∈ f → pair i y ∈ f → x = y) ∧
  ∀ x ∈ a, ∃ i ∈ w, pair i x ∈ f

def ReadsList (w Y f a : Z) :=
  ListsAll w f a ∧ ∀ z ∈ f, ∃ i ∈ w, ∃ x ∈ a, z = pair i x ∧ x ∈ Y

theorem list_exists (m : ModelsZF D) (h : s ∈ CountableIn D X) :
    ∃ f ∈ powers D (prod omegaZ X), ReadsList omegaZ X f s := by
  rcases (mem_sep.mp h).2 with k|⟨f,hf,fn,onto⟩
  · exact ⟨∅,mem_powers.mpr ⟨m.empty,fun _ a => (notMem_empty _ a).elim⟩,
      ⟨fun _ _ _ u => (k ⟨_,u,rfl⟩).elim,fun _ u => (k ⟨_,u,rfl⟩).elim⟩,
      fun _ a => (notMem_empty _ a).elim⟩
  have inc := (countable_parts h).2
  refine ⟨f,mem_powers.mpr ⟨hf,?_⟩,⟨fun _ hi _ _ _ _ => (fn.2 _ hi).unique,onto⟩,?_⟩
  · intro z hz
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod.mp (fn.1 hz)
    exact pair_mem_prod.mpr ⟨hi,inc hx⟩
  · intro z hz
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod.mp (fn.1 hz)
    exact ⟨_,hi,_,hx,rfl,inc hx⟩

theorem ReadsList.unique (h : ReadsList W X f s) : UniqueValues f := by
  have parts {i x : Z} (k : pair i x ∈ f) : i ∈ W ∧ x ∈ s := by
    obtain ⟨j,hj,y,hy,e,_⟩ := h.2 _ k
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨hj,hy⟩
  intro i x y a b
  exact h.1.1 _ (parts a).1 _ (parts a).2 _ (parts b).2 a b

def flat (W X L p : Z) :=
  filterPairs (prod (prod W W) X) fun t x =>
    ∃ i ∈ W, ∃ j ∈ W, t = pair i j ∧
      ∃ f ∈ L, pair i f ∈ p ∧ pair j x ∈ f ∧
        (∀ j ∈ W, ∀ x ∈ X, ∀ y ∈ X, pair j x ∈ f → pair j y ∈ f → x = y)

theorem flat_mem (m : ModelsZF D) (hw : W ∈ D) (hx : X ∈ D) (hl : L ∈ D) (hp : F ∈ D) :
    flat W X L F ∈ D := by
  let k := fun i : Fin 4 => some (some (some i))
  have p : Expressible (fun _ (v : Option (Option (Option (Fin 4))) → Z) =>
      ∃ i ∈ v (k 0), ∃ j ∈ v (k 0), v (some none) = pair i j ∧
      ∃ f ∈ v (k 2), pair i f ∈ v (k 3) ∧ pair j (v none) ∈ f ∧
        (∀ j ∈ v (k 0), ∀ x ∈ v (k 1), ∀ y ∈ v (k 1),
          pair j x ∈ f → pair j y ∈ f → x = y)) := by firstOrder
  obtain ⟨φ,t⟩ := p
  have env : InModel D ![W,X,L,F] := by
    intro i; fin_cases i; exact hw; exact hx; exact hl; exact hp
  have bnd := m.product (m.product hw hw) hx
  apply m.filter bnd _ _ env φ
  intro x x' y y' z hz
  exact t D m.trans _ _ (((env.cons (m.trans _ bnd hz)).cons x').cons y')

theorem flat_unique (h : UniqueValues F) : UniqueValues (flat W X L F) := by
  intro i x y hx hy
  obtain ⟨a,j,_,l,hl,rfl,f,_,k,t,u⟩ := pair_filterPairs.mp hx
  obtain ⟨b,j',_,l',_,e,g,_,q,d,_⟩ := pair_filterPairs.mp hy
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain rfl := h k q
  exact u _ hl _ (pair_mem_prod.mp a).2 _ (pair_mem_prod.mp b).2 t d

theorem union_small (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (h : s ∈ CountableIn D (CountableIn D X)) : ⋃₀ s ∈ CountableIn D X := by
  let L := powers D (prod omegaZ X)
  have hl : L ∈ D := m.power _ (m.product m.omega_mem hx)
  obtain ⟨hs,sub⟩ := countable_parts h
  let R := (prod L s).sep fun z => ∃ f ∈ L, ∃ a ∈ s, z = pair f a ∧ ReadsList omegaZ X f a
  have hr : R ∈ D := by
    have code : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ f ∈ v (some 0), ∃ a ∈ v (some 1), v none = pair f a ∧
        ReadsList (v (some 2)) (v (some 3)) f a) := by unfold ReadsList ListsAll; firstOrder
    exact code.sep m (m.product hl hs) ![L,s,omegaZ,X]
      (by intro i; fin_cases i; exact hl; exact hs; exact m.omega_mem; exact hx)
  have tot (a : Z) (ha : a ∈ s) : ∃ f ∈ L, pair f a ∈ R := by
    obtain ⟨f,hf,k⟩ := list_exists m (sub ha)
    exact ⟨f,hf,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hf,ha⟩,f,hf,a,ha,rfl,k⟩⟩
  have ne : L.Nonempty := ⟨∅,mem_powers.mpr ⟨m.empty,fun _ e => (notMem_empty _ e).elim⟩⟩
  obtain ⟨p,hp,ok⟩ := cover m dc hl hr h ne tot
  have inside : ⋃₀ s ⊆ X := by
    intro x h
    obtain ⟨a,ha,e⟩ := mem_sUnion.mp h
    exact (countable_parts (sub ha)).2 e
  have un := (isFunc_iff.mp (play_isFunc p)).2.1
  apply count_of_lists m (m.union _ hs) inside
  refine (square m m.omega_mem le_rfl).chain
    ⟨_,flat_mem m m.omega_mem hx hl hp,flat_unique un,?_⟩ m m.omega_mem
      (m.product m.omega_mem m.omega_mem) (m.union _ hs)
  intro x h
  obtain ⟨a,ha,e⟩ := mem_sUnion.mp h
  obtain ⟨n,k⟩ := ok _ ha
  obtain ⟨_,f,hf,b,_,eq,r⟩ := mem_sep.mp k
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  obtain ⟨i,hi,t⟩ := r.1.2 x e
  have pairIn := pair_mem_prod.mpr ⟨natZ_in_omega n,hi⟩
  exact ⟨_,pairIn,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨pairIn,inside h⟩,
    _,natZ_in_omega n,_,hi,rfl,_,hf,(seqZ_apply _ _ _).mpr rfl,t,
    fun _ _ _ _ _ _ x y => r.unique x y⟩⟩

theorem combine_small (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (hs : s ∈ CountableIn D X) (ht : t ∈ CountableIn D X) :
    s ∪ t ∈ CountableIn D X := by
  have hc := countable_in m hx
  have h := union_small m dc hx (adjoin_countable m hc
    (adjoin_countable m hc (empty_small m) ht) hs)
  have e : s ∪ t = ⋃₀ (insert s (insert t (∅ : Z))) := by ext z; simp
  rwa [e]

end
end UniversalDet.TA
