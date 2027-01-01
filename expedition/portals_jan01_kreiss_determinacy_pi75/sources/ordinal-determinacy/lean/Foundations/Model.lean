import Foundations.TransitiveBase

/-! The hierarchy union and the restricted predicate of Definition 2.2.
The definition uses the elementary bounded presentation of canonicity.
The equivalence with the tower criterion has its own hypotheses. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Search.Code.Listing Construct
variable {M d x A : Z} {ι : Type}

def level (M d : Z) (α : Ord) := stage (base (sets M d)) (filter M d) α

def carrier (M : Z) :=
  M.sep fun x => ∃ η : Ord, η.toZFSet ∈ M ∧
    ∃ α : Ord, α.toZFSet ∈ M ∧ x ∈ level M η.toZFSet α

def N (M : Z) : Expanded := ⟨carrier M,fun x => x ∈ carrier M ∧ Flag M x⟩

def Inside (M x : Z) :=
  ∃ d ∈ M, OrdinalTest d ∧ ∃ C ∈ M, Sets M d C ∧
    ∃ X ∈ M, Base M C X ∧ ∃ F ∈ M, Filter M d F ∧ RelL M X F x

theorem inside_code (a : ι) : Expressible (fun M v => Inside M (v a)) := by
  unfold Inside
  apply Expressible.bound
  apply Expressible.conj
  · unfold OrdinalTest
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (sets_code _ _)
  apply Expressible.bound
  apply Expressible.conj (code_base _ _)
  apply Expressible.bound
  apply Expressible.conj (filter_code _ _)
  apply rel_code

theorem level_in (m : ModelsZF M) (hd : d ∈ M) {α : Ord} (ha : α.toZFSet ∈ M) :
    level M d α ∈ M :=
  (stage_value m (base_in m (sets_in m hd)) (filter_in m hd) ha).1

theorem sub (M : Z) : (N M).carrier ⊆ M := by
  change carrier M ⊆ M
  unfold carrier
  exact sep_subset

theorem mem_iff (m : ModelsZF M) :
    x ∈ (N M).carrier ↔ ∃ η : Ord, η.toZFSet ∈ M ∧
      ∃ α : Ord, α.toZFSet ∈ M ∧ x ∈ level M η.toZFSet α := by
  change x ∈ carrier M ↔ _
  unfold carrier
  rw [mem_sep]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨_,hd,_,ha,t⟩ := h
  exact m.trans _ (level_in m hd ha) t

theorem transitive (m : ModelsZF M) : (N M).carrier.IsTransitive := by
  intro y hy a h
  obtain ⟨η,hd,α,ha,t⟩ := (mem_iff m).mp hy
  exact (mem_iff m).mpr ⟨_,hd,_,ha,Construct.trans (base_trans _ _) α _ t h⟩

theorem inside_iff (m : ModelsZF M) : Inside M x ↔ x ∈ (N M).carrier := by
  rw [mem_iff m]
  constructor
  · rintro ⟨d,hd,o,C,hc,c,X,hx,b,F,hf,f,t⟩
    obtain rfl := (sets_iff m hc).mp c
    obtain rfl := (base_iff m hc hx).mp b
    obtain rfl := (filter_iff m hd hf).mp f
    rw [← (ordinal_iff.mp o).toZFSet_rank_eq] at hd hx hf t
    exact ⟨_,hd,(rel_iff m hx hf).mp t⟩
  rintro ⟨η,hd,l⟩
  have hc := sets_in m hd
  have hx := base_in m hc
  have hf := filter_in m hd
  exact ⟨_,hd,ordinal_iff.mpr (isOrdinal_toZFSet _),_,hc,(sets_iff m hc).mpr rfl,
    _,hx,(base_iff m hc hx).mpr rfl,_,hf,(filter_iff m hd hf).mpr rfl,(rel_iff m hx hf).mpr l⟩

theorem predicate_iff (m : ModelsZF M) :
    (N M).predicate (pair d A) ↔
      pair d A ∈ (N M).carrier ∧ d ∈ M ∧ d.IsOrdinal ∧ A ∈ filter M d :=
  and_congr_right fun _ => flag_iff m

theorem uniform : ∃ L : Language, ∀ M, ModelsZF M → Describes L M (N M) := by
  have c := inside_code (0 : Fin 1)
  obtain ⟨q,k⟩ := c.conj (flag_code 0)
  obtain ⟨p,h⟩ := c
  refine ⟨⟨p,q⟩,fun M m => ⟨sub M,?_,?_⟩⟩
  · intro a ha
    exact (h M m.trans (fun _ => False) (fun _ => a) (fun _ => ha)).trans (inside_iff m)
  intro a ha
  exact (k M m.trans (fun _ => False) (fun _ => a) (fun _ => ha)).trans
    (and_congr_left fun _ => inside_iff m)

def language : Language := uniform.choose

theorem describes (m : ModelsZF M) : Describes language M (N M) :=
  uniform.choose_spec M m

theorem sets_mem (m : ModelsZF M) {η : Ord} (hd : η.toZFSet ∈ M) :
    sets M η.toZFSet ∈ (N M).carrier := by
  have h0 : (0 : Ord).toZFSet ∈ M := by simpa using m.empty
  exact (mem_iff m).mpr ⟨_,hd,_,h0,mem_stage.mpr (.inl (mem_insert _ _))⟩

theorem canonical_mem (m : ModelsZF M) (hx : x ∈ M) (c : GHCode.Canonical M x) :
    x ∈ (N M).carrier := by
  apply transitive m _ (sets_mem m (m.rankOrdinal hx))
  refine mem_sets.mpr ⟨⟨?_,hx⟩,c⟩
  intro y h
  rw [← (ordinal_iff.mp (c.1 _ h)).toZFSet_rank_eq]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem h)

end
end UniversalDet.Foundations.Berkeley
