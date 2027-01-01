import Foundations.TowerUnion

/-! Internal images, binary joins, and unions along an old sequence. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Limit.Packing

def values (A B F : Z) := B.sep fun y => ∃ x ∈ A, pair x y ∈ F

theorem values_mem (m : ModelsZF M) (ha : A ∈ M) (hb : B ∈ M) (hf : F ∈ M) :
    values A B F ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ x ∈ v (some 0), pair x (v none) ∈ v (some 1)) := by firstOrder
  exact c.sep m hb ![A,F] (by intro i; fin_cases i; exact ha; exact hf)

theorem values_list (m : ModelsZF M) (ha : A ∈ M) (hb : B ∈ M) (hf : F ∈ M)
    (l : Lists M omegaZ A) (u : UniqueValues F) :
    Lists M omegaZ (values A B F) :=
  l.chain ⟨_,hf,u,fun _ e => (mem_sep.mp e).2⟩ m m.omega_mem ha (values_mem m ha hb hf)

theorem count_binary (m : ModelsZFC M) (a : A ∈ CountableIn M X)
    (b : B ∈ CountableIn M X) : A ∪ B ∈ CountableIn M X := by
  have ha := (countable_parts a).1
  have hb := (countable_parts b).1
  have h := m.1.pair _ ha _ hb
  have e : (∅ : Z) ∈ CountableIn M {A,B} := Fixed.empty_count m.1
  have f := adjoin_countable m.1 h
    (adjoin_countable m.1 h e (show B ∈ ({A,B} : Z) by simp)) (show A ∈ ({A,B} : Z) by simp)
  have eq : A ∪ B = ⋃₀ ({A,B} : Z) := by ext z; simp
  rw [eq]
  refine count_union m h (lists_of_count m.1 f) ?_
  intro z hz
  simp only [mem_insert_iff,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact a
  exact b

theorem count_chain (m : ModelsZFC M) (hx : X ∈ M) (f : ℕ → Z) (hf : seqZ f ∈ M)
    (h : ∀ n, f n ∈ CountableIn M X) : ⋃₀ (ZFSet.range f) ∈ CountableIn M X := by
  let V := CountableIn M X
  have v := countable_in m.1 hx
  have e : ZFSet.range f = values omegaZ V (seqZ f) := by
    ext z
    constructor
    · intro hz
      obtain ⟨n,rfl⟩ := mem_range.mp hz
      exact mem_sep.mpr ⟨h n,_,natZ_in_omega n,(seqZ_apply _ _ _).mpr rfl⟩
    intro hz
    obtain ⟨i,hi,k⟩ := (mem_sep.mp hz).2
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact mem_range.mpr ⟨_,(seqZ_apply _ _ _).mp k⟩
  rw [e]
  refine count_union m (values_mem m.1 m.1.omega_mem v hf)
    (values_list m.1 m.1.omega_mem v hf (Lists.idle m.1 m.1.omega_mem) ?_) (fun _ k => sep_subset k)
  intro i x y a b
  obtain ⟨j,eq⟩ := mem_range.mp a
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  exact (seqZ_apply _ _ _).mp b

theorem full_club (m : ModelsZFC M) (hx : X ∈ M) :
    ClosedUnbounded M X (CountableIn M X) :=
  ⟨countable_in m.1 hx,fun _ h => h,fun _ h => ⟨_,h,fun _ e => e⟩,
    fun f hf h _ => count_chain m hx f hf h⟩

theorem Positive.exists (m : ModelsZFC M) (hx : X ∈ M) (h : Positive M X A) : A.Nonempty := by
  obtain ⟨a,_,ha⟩ := h.meets _ (full_club m hx)
  exact ⟨a,ha⟩

end
end UniversalDet.Foundations.Tower
