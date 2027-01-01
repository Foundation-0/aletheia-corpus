import UniversalDet.SuccessorClub

/-!
# The reverse direction of the all-generics seed test

Use the proved descending-sequence lemma on the club itself,
ordered by reverse inclusion. This direction requires no separate
literature hypothesis.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration Order
variable {M X A C : Z} {δ : Ord}

theorem rank_countable_lt (M : Z) (lim : IsSuccLimit δ) (hx : X.rank < δ) :
    (CountableIn M X).rank < δ :=
  (rank_mono (show CountableIn M X ⊆ X.powerset from fun _ k =>
    mem_powerset.mpr (countable_parts k).2)).trans_lt
    ((rank_powerset _).trans_lt (lim.succ_lt hx))

def refinement (C : Z) :=
  (prod C C).sep fun z => ∃ a ∈ C, ∃ b ∈ C, z = pair a b ∧ ∀ x ∈ b, x ∈ a

theorem refines {a b : Z} (ha : a ∈ C) (hb : b ∈ C) :
    relates (refinement C) a b ↔ b ⊆ a := by
  constructor
  · intro k
    obtain ⟨_,_,_,_,e,h⟩ := (mem_sep.mp k).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact fun _ t => h _ t
  exact fun k => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ha,hb⟩,_,ha,_,hb,rfl,fun _ t => k t⟩

theorem refinement_base (m : ModelsZF M) (hc : C ∈ M) : Base M C (refinement C) := by
  refine ⟨m,hc,?_,fun _ k => sep_subset k,fun _ u => (refines u u).mpr (fun _ k => k),?_⟩
  · have code : Expressible (fun _ (v : Option (Fin 1) → Z) =>
        ∃ a ∈ v (some 0), ∃ b ∈ v (some 0), v none = pair a b ∧ ∀ x ∈ b, x ∈ a) := by
      firstOrder
    exact code.sep m (m.product hc hc) (fun _ => C) (fun _ => hc)
  intro a b c l r
  obtain ⟨ha,hb⟩ := pair_mem_prod.mp (show pair a b ∈ prod C C from sep_subset l)
  have h := (pair_mem_prod.mp (show pair b c ∈ prod C C from sep_subset r)).2
  exact (refines ha h).mpr (fun _ k => (refines ha hb).mp l ((refines hb h).mp r k))

theorem seed_club (m : ModelsZFC M) (hx : X ∈ M) (lim : IsSuccLimit δ)
    (lt : X.rank < δ) (s : OrdinaryTower M δ) (k : s.Index)
    (club : ClosedUnbounded M X C) : imageSupport (s.images k).map X ∈ (s.images k).map C := by
  have h := club.member
  let O := (prod C X).sep fun z => ∃ p ∈ C, ∃ x ∈ X, z = pair p x ∧ x ∈ p
  have ho : O ∈ M := by
    have code : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∃ p ∈ v (some 0), ∃ x ∈ v (some 1), v none = pair p x ∧ x ∈ p) := by firstOrder
    exact code.sep m.1 (m.1.product h hx) ![C,X] (by intro i; fin_cases i; exact h; exact hx)
  have read {p x} (hp : p ∈ C) (u : x ∈ X) : pair p x ∈ O ↔ x ∈ p := by
    constructor
    · intro l
      obtain ⟨_,_,_,_,e,t⟩ := (mem_sep.mp l).2
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact t
    exact fun t => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hp,u⟩,_,hp,_,u,rfl,t⟩
  have e : ∅ ∈ CountableIn M X := mem_sep.mpr
    ⟨mem_inter.mpr ⟨mem_powerset.mpr (fun _ l => (notMem_empty _ l).elim),m.1.empty⟩,
      .inl (fun ⟨_,l,_⟩ => notMem_empty _ l)⟩
  obtain ⟨a,ha,_⟩ := club.cofinal _ e
  by_cases nx : X.Nonempty
  · apply seed_reads m (refinement_base m.1 h) ⟨a,ha⟩ hx nx h ho
      (fun p hp => ⟨p,club.domain hp,fun _ u => (read hp u).mp⟩) _ _ s lt
      ((rank_mono club.domain).trans_lt (rank_countable_lt M lim lt)) k
    · intro p hp x u
      obtain ⟨b,hb,v⟩ := club.cofinal _ (adjoin_countable m.1 hx (club.domain hp) u)
      exact ⟨b,hb,(refines hb hp).mpr (fun _ l => v (mem_insert_of_mem _ l)),
        (read hb u).mpr (v (mem_insert _ _))⟩
    apply reads_iff.mpr
    intro f hf step y _ sub eq
    have cover := club.closed (fun i => (f i).val) hf (fun i => (f i).property)
      (fun i => (refines (f (i+1)).property (f i).property).mp (step i))
    have same : y = ⋃₀ (ZFSet.range fun i => (f i).val) := by
      ext x
      rw [mem_sUnion]
      constructor
      · intro u
        obtain ⟨i,t⟩ := (eq x (sub u)).mp u
        exact ⟨_,mem_range.mpr ⟨i,rfl⟩,(read (f i).property (sub u)).mp t⟩
      rintro ⟨z,hz,l⟩
      obtain ⟨i,rfl⟩ := mem_range.mp hz
      have u := (countable_parts (club.domain (f i).property)).2 l
      exact (eq x u).mpr ⟨i,(read (f i).property u).mpr l⟩
    exact same ▸ cover
  have sub := (countable_parts (club.domain ha)).2
  have eq : X = a := ZFSet.ext fun _ => ⟨fun u => (nx ⟨_,u⟩).elim,fun u => sub u⟩
  have h' : X ∈ C := eq ▸ ha
  rw [← countable_image m.1 (s.images k) (club.domain h')]
  exact ((s.images k).elem.mem hx h).mp h'

theorem seed_iff (m : ModelsZFC M) (hx : X ∈ M) (lim : IsSuccLimit δ)
    (lt : X.rank < δ) (s : OrdinaryTower M δ)
    (ha : A ∈ M) (sub : A ⊆ CountableIn M X) :
    OnClub M X A ↔ ∀ k, imageSupport (s.images k).map X ∈ (s.images k).map A := by
  refine ⟨?_,s.criterion _ hx lt _ ha sub⟩
  rintro ⟨C,club,l⟩ k
  have code : Expressible (fun _ (v : Fin 2 → Z) => ∀ x ∈ v 0, x ∈ v 1) := by firstOrder
  have hv : InModel M ![C,A] := by intro i; fin_cases i; exact club.member; exact ha
  exact (code.transfer (s.images k).elem m.1.trans (s.images k).trans _ hv).mp
    (fun _ u => l u) _ (seed_club m hx lim lt s k club)

end
end UniversalDet.Successor
