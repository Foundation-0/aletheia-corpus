import UniversalDet.LimitCritical

/-!
# Simultaneous bounds on the critical point

Tag a function on the ordinals, as well as an arbitrary extra predicate.
On a sufficiently high source, the image of a function value at a fixed
argument has to be the same value. This implies strict closure below κ.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Order
variable {Ω : Cardinal.{0}} {κ η ζ : Ord} {D : Ord → Z} {P : Z → Prop}
    {q : Z → Z} {F : Ord → Ord} {K : Z}

def control (F : Ord → Ord) (P : Z → Prop) (z : Z) : Prop :=
  (∃ i : Ord, z = pair (natZ 0) (pair i.toZFSet (F i).toZFSet)) ∨
    (∃ x : Z, z = pair (natZ 1) x ∧ P x)

theorem control_data (i : Ord) (x : Z) :
    control F P (pair (natZ 0) (pair i.toZFSet x)) ↔ x = (F i).toZFSet := by
  constructor
  · rintro (⟨j,h⟩|⟨_,h,_⟩)
    · obtain ⟨e,hx⟩ := pair_inj.mp (pair_inj.mp h).2
      rw [Ordinal.toZFSet_injective e]
      exact hx
    · exact False.elim (Nat.zero_ne_one (natZ_inj.mp (pair_inj.mp h).1))
  · intro h
    exact Or.inl ⟨i,by rw [h]⟩

theorem control_tag (x : Z) : control F P (pair (natZ 1) x) ↔ P x := by
  constructor
  · rintro (⟨_,h⟩|⟨_,h,hp⟩)
    · exact False.elim (Nat.one_ne_zero (natZ_inj.mp (pair_inj.mp h).1))
    · exact (pair_inj.mp h).2.symm ▸ hp
  · exact fun h => Or.inr ⟨x,rfl,h⟩

theorem preserves_extra (e : Tagged K D (control F P) κ η ζ q)
    {x : Z} (hx : x ∈ rankIn K η) : P x ↔ P (q x) := by
  have lt := (Ordinal.natCast_lt_omega0 1).trans e.big
  have h : natZ 1 ∈ rankIn K η := e.ordinal (lt.trans e.src)
  have he := e.predicate (e.pair_mem h hx)
  rw [e.ordered h hx,show q (natZ 1) = natZ 1 from e.jump.1 _ lt,
    control_tag,control_tag] at he
  exact he

theorem fixed_value (e : Tagged K D (control F P) κ η ζ q)
    {i : Ord} (hi : i < κ) (hf : F i < η) : q (F i).toZFSet = (F i).toZFSet := by
  have lt := (Ordinal.natCast_lt_omega0 0).trans e.big
  have h : natZ 0 ∈ rankIn K η := e.ordinal (lt.trans e.src)
  have a := e.ordinal (hi.trans e.src)
  have b := e.ordinal hf
  have he := e.predicate (e.pair_mem h (e.pair_mem a b))
  rw [e.ordered h (e.pair_mem a b),show q (natZ 0) = natZ 0 from e.jump.1 _ lt,
    e.ordered a b,e.jump.1 i hi,control_data,control_data] at he
  exact he.mp rfl

theorem value_lt (e : Tagged K D (control F P) κ η ζ q)
    {i : Ord} (hi : i < κ) (hf : F i < η) : F i < κ := by
  have eq := fixed_value e hi hf
  by_contra! bad
  have low : (q (F i).toZFSet).rank < η := by rwa [eq,Ordinal.rank_toZFSet]
  apply (not_lt_of_ge (le_of_lt e.moves))
  rcases bad.eq_or_lt with h|h
  · rwa [h]
  · exact (rank_lt_of_mem ((e.elem.mem (e.ordinal e.src) (e.ordinal hf)).mp
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr h))).trans low

theorem Supply.closed (s : Supply Ω D (control F P) κ)
    (small : ∀ i < Ω.ord, F i < Ω.ord) : ∀ i < κ, F i < κ := by
  intro i hi
  obtain ⟨_,lt,_,_,_,_,e,_⟩ := s.2.2.2 _ (small i (hi.trans s.1))
  exact value_lt e hi lt

/-- The extra predicate is fixed for the entire cofinal supply. -/
theorem controlled (v : Vopenka Ω) (D : Ord → Z) (P : Z → Prop) (F : Ord → Ord)
    (small : ∀ i < Ω.ord, F i < Ω.ord) :
    ∃ κ, Supply Ω D (control F P) κ ∧ ∀ i < κ, F i < κ := by
  obtain ⟨κ,s⟩ := supply v D (control F P)
  exact ⟨κ,s,s.closed small⟩

/-- Include a lower bound, for example the current stage. -/
theorem controlled_above (v : Vopenka Ω) (D : Ord → Z) (P : Z → Prop) (F : Ord → Ord)
    (small : ∀ i < Ω.ord, F i < Ω.ord) {a : Ord} (ha : a < Ω.ord) :
    ∃ κ > a, Supply Ω D (control (fun i => max a (F i)) P) κ ∧ ∀ i < κ, F i < κ := by
  obtain ⟨κ,s,h⟩ := controlled v D P (fun i => max a (F i)) (fun i hi => max_lt ha (small i hi))
  exact ⟨κ,(max_lt_iff.mp (h _ s.2.1.pos)).1,s,fun i hi => (max_lt_iff.mp (h i hi)).2⟩

theorem external_frame (v : Vopenka Ω) {g : Ord → Ord} (t : Tower Ω.ord D g)
    (start : D 0 = vonNeumann Ω.ord) : ∃ κ, Frame Ω.ord D g κ := by
  obtain ⟨κ,s,h⟩ := controlled v D (fun _ => False) g t.small
  refine ⟨κ,t,s.1,s.2.1,h,?_⟩
  intro b hb
  obtain ⟨η,hi,_,ζ,hζ,q,e,hg⟩ := s.2.2.2 b hb
  rw [start]
  exact ⟨η,hi,ζ,hζ,_,q,e,hg⟩

end
end UniversalDet.Limit
