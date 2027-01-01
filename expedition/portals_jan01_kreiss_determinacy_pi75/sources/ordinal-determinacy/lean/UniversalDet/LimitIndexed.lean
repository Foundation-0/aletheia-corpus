import UniversalDet.LimitChain

/-!
# Fixed tags for any countable family of ordinal-indexed sets

Each stage can name its order, relation, lower ranks and auxiliary data
at once. The tag code on the ambient universe imposes no internal
definability or amenability assumption on the individual stages.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet
variable {Ω : Cardinal.{0}} {D : Ord → Z} {κ η ζ i : Ord} {K : Z} {q : Z → Z}
    {F : Ord → Ord} {P : Z → Prop} {A : ℕ → Ord → Z}

def indexed (A : ℕ → Ord → Z) (P : Z → Prop) (z : Z) : Prop :=
  (∃ x : Z, z = pair (natZ 0) x ∧ P x) ∨
  (∃ (n : ℕ) (i : Ord), z = pair (natZ (n+1)) (pair i.toZFSet (A n i)))

theorem indexed_pred (x : Z) : indexed A P (pair (natZ 0) x) ↔ P x := by
  constructor
  · rintro (⟨_,h,hp⟩|⟨n,_,h⟩)
    · exact (pair_inj.mp h).2.symm ▸ hp
    · exact False.elim (Nat.succ_ne_zero n (natZ_inj.mp (pair_inj.mp h).1).symm)
  · exact fun h => Or.inl ⟨x,rfl,h⟩

theorem indexed_row (n : ℕ) (i : Ord) (x : Z) :
    indexed A P (pair (natZ (n+1)) (pair i.toZFSet x)) ↔ x = A n i := by
  constructor
  · rintro (⟨_,h,_⟩|⟨k,j,h⟩)
    · exact False.elim (Nat.succ_ne_zero n (natZ_inj.mp (pair_inj.mp h).1))
    obtain ⟨u,v⟩ := pair_inj.mp h
    obtain ⟨w,e⟩ := pair_inj.mp v
    rw [Nat.succ.inj (natZ_inj.mp u),Ordinal.toZFSet_injective w]
    exact e
  · intro h
    exact Or.inr ⟨n,i,by rw [h]⟩

theorem indexed_preserve (e : Tagged K D (control F (indexed A P)) κ η ζ q)
    {x : Z} (hx : x ∈ rankIn K η) : P x ↔ P (q x) := by
  have lt := (Ordinal.natCast_lt_omega0 0).trans e.big
  have h : natZ 0 ∈ rankIn K η := e.ordinal (lt.trans e.src)
  have he := preserves_extra e (e.pair_mem h hx)
  rw [e.ordered h hx,show q (natZ 0) = natZ 0 from e.jump.1 _ lt,
    indexed_pred,indexed_pred] at he
  exact he

theorem tagged_ord {U : Z → Prop} (e : Tagged K D U κ η ζ q) (hi : i < η) :
    q i.toZFSet = (up q i).toZFSet :=
  (Iteration.maps_ordinal e.elem e.source e.target (e.ordinal hi)
    (isOrdinal_toZFSet _)).toZFSet_rank_eq.symm

theorem indexed_image (e : Tagged K D (control F (indexed A P)) κ η ζ q)
    (n : ℕ) (hi : i < η) (hx : A n i ∈ rankIn K η) : q (A n i) = A n (up q i) := by
  have lt := (Ordinal.natCast_lt_omega0 (n+1)).trans e.big
  have h : natZ (n+1) ∈ rankIn K η := e.ordinal (lt.trans e.src)
  have a := e.ordinal hi
  have he := preserves_extra e (e.pair_mem h (e.pair_mem a hx))
  rw [e.ordered h (e.pair_mem a hx),e.ordered a hx,
    show q (natZ (n+1)) = natZ (n+1) from e.jump.1 _ lt,tagged_ord e hi,
    indexed_row,indexed_row] at he
  exact he.mp rfl

theorem indexed_ordinal (e : Tagged K D (control F (indexed A P)) κ η ζ q)
    (hi : i < η) : P i.toZFSet ↔ P (up q i).toZFSet := by
  have h := indexed_preserve e (e.ordinal hi)
  rwa [tagged_ord e hi] at h

/-- The order family must give an actual prefix projection. It need
only do so at direct cuts, as indicated by the parameter predicate U. -/
structure Prefix (Ω : Cardinal.{0}) (A : ℕ → Ord → Z) (U : Ord → Prop) : Prop where
  carrier : ∀ i < Ω.ord, A 0 i ∈ vonNeumann Ω.ord
  order : ∀ i < Ω.ord, A 1 i ∈ vonNeumann Ω.ord
  low : ∀ i < Ω.ord, U i → ∀ p ∈ A 0 i, p.rank < i
  refl : ∀ i < Ω.ord, ∀ p ∈ A 0 i, pair p p ∈ A 1 i
  project : ∀ i < Ω.ord, U i → ∀ j, i < j → j < Ω.ord →
    OrderTest.Projects (A 0 i) (A 1 i) (A 0 j) (A 1 j)

theorem Prefix.chain {U : Ord → Prop} (pre : Prefix Ω A U)
    (s : Supply Ω D (control F (indexed A P)) κ) (h : U κ) :
    OrderTest.Chain κ (A 0 κ) (A 1 κ) := by
  have hp := pre.carrier κ s.1
  have hr := pre.order κ s.1
  obtain ⟨η,hi,hη,ζ,hζ,q,e,_⟩ := s.2.2.2 _
    (max_lt (mem_vonNeumann.mp hp) (mem_vonNeumann.mp hr))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hi
  have hP := rankIn_iff.mpr ⟨hp,h₁⟩
  have hR := rankIn_iff.mpr ⟨hr,h₂⟩
  apply OrderTest.chain e hη hP hR (pre.low _ s.1 h) (pre.refl _ s.1)
  rw [indexed_image e 0 e.src hP,indexed_image e 1 e.src hR]
  exact pre.project _ s.1 h _ (e.src.trans e.moves)
    ((rankIn_iff.mp (e.elem.maps (e.ordinal e.src))).2.trans hζ)

end
end UniversalDet.Limit
