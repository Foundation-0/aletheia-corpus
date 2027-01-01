import Foundations.CanonicalCode

/-! The sets C_η and F_η of Berkeley Definition 2.2. Both are computed
inside the ambient transitive model, including the powerset restrictions. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Search.Code.Listing Successor
variable {M d C F S A : Z} {ι : Type}

def sets (M d : Z) := (d.powerset ∩ M).sep (GHCode.Canonical M)

def filter (M d : Z) :=
  ((CountableIn M (sets M d)).powerset ∩ M).sep (OnClub M (sets M d))

def Sets (M d C : Z) := ∀ S ∈ M, S ∈ C ↔ (∀ x ∈ S, x ∈ d) ∧ GHCode.Canonical M S

def Filter (M d F : Z) :=
  ∃ C ∈ M, Sets M d C ∧ ∃ w ∈ M, Seed.Omega w ∧ ∃ V ∈ M, ClubCode.Space M w C V ∧
    ∀ A ∈ M, A ∈ F ↔ (∀ x ∈ A, x ∈ V) ∧ ClubCode.Contains M w C A

def Flag (M p : Z) :=
  ∃ d ∈ M, OrdinalTest d ∧ ∃ F ∈ M, Filter M d F ∧ ∃ A ∈ F, p = pair d A

theorem sets_code (d c : ι) : Expressible (fun M v => Sets M (v d) (v c)) := by
  unfold Sets
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply GHCode.canonical_code

theorem filter_code (d f : ι) : Expressible (fun M v => Filter M (v d) (v f)) := by
  unfold Filter
  apply Expressible.bound
  apply Expressible.conj (sets_code _ _)
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bound
  apply Expressible.conj (ClubCode.space_code _ _ _)
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply ClubCode.contains_code

theorem flag_code (p : ι) : Expressible (fun M v => Flag M (v p)) := by
  unfold Flag
  apply Expressible.bound
  apply Expressible.conj
  · unfold OrdinalTest
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (filter_code _ _)
  firstOrder

theorem mem_sets : S ∈ sets M d ↔ (S ⊆ d ∧ S ∈ M) ∧ GHCode.Canonical M S := by
  simp only [sets,mem_sep,mem_inter,mem_powerset]

theorem mem_filter : A ∈ filter M d ↔
    (A ⊆ CountableIn M (sets M d) ∧ A ∈ M) ∧ OnClub M (sets M d) A := by
  simp only [filter,mem_sep,mem_inter,mem_powerset]

theorem sets_in (m : ModelsZF M) (hd : d ∈ M) : sets M d ∈ M :=
  (GHCode.canonical_code (ι := Option (Fin 0)) none).sep m (m.power _ hd)
    (fun _ => ∅) (fun i => i.elim0)

theorem filter_in (m : ModelsZF M) (hd : d ∈ M) : filter M d ∈ M := by
  have hc := sets_in m hd
  have k := (ClubCode.contains_code (ι := Option (Fin 2)) (some 0) (some 1) none).sep
    m (m.power _ (countable_in m hc)) ![omegaZ,sets M d]
    (by intro i; fin_cases i; exact m.omega_mem; exact hc)
  unfold filter
  rw [show OnClub M (sets M d) = ClubCode.Contains M omegaZ (sets M d) from
    funext (fun _ => propext (ClubCode.contains m hc).symm)]
  exact k

theorem sets_iff (m : ModelsZF M) (hc : C ∈ M) : Sets M d C ↔ C = sets M d := by
  constructor
  · intro h
    ext S
    rw [mem_sets]
    constructor
    · intro k
      have hs := m.trans _ hc k
      obtain ⟨u,v⟩ := (h _ hs).mp k
      exact ⟨⟨fun {_} => u _,hs⟩,v⟩
    exact fun ⟨⟨u,hs⟩,v⟩ => (h _ hs).mpr ⟨fun _ k => u k,v⟩
  rintro rfl S hs
  rw [mem_sets]
  exact ⟨fun ⟨⟨u,_⟩,v⟩ => ⟨fun _ k => u k,v⟩,fun ⟨u,v⟩ => ⟨⟨fun {_} => u _,hs⟩,v⟩⟩

theorem filter_iff (m : ModelsZF M) (hd : d ∈ M) (hf : F ∈ M) :
    Filter M d F ↔ F = filter M d := by
  have h := sets_in m hd
  constructor
  · rintro ⟨C,hc,c,w,_,o,V,hv,v,l⟩
    obtain rfl := (sets_iff m hc).mp c
    obtain rfl := Seed.omega_iff.mp o
    obtain rfl := ClubCode.unique m hv v
    ext A
    rw [mem_filter]
    constructor
    · intro k
      have ha := m.trans _ hf k
      obtain ⟨u,t⟩ := (l _ ha).mp k
      exact ⟨⟨fun {_} => u _,ha⟩,(ClubCode.contains m h).mp t⟩
    exact fun ⟨⟨u,ha⟩,t⟩ => (l _ ha).mpr ⟨fun _ k => u k,(ClubCode.contains m h).mpr t⟩
  rintro rfl
  refine ⟨_,h,(sets_iff m h).mpr rfl,_,m.omega_mem,Seed.omega_iff.mpr rfl,
    _,countable_in m h,ClubCode.space _ _,?_⟩
  intro A ha
  rw [mem_filter,ClubCode.contains m h]
  exact ⟨fun ⟨⟨u,_⟩,t⟩ => ⟨fun _ k => u k,t⟩,fun ⟨u,t⟩ => ⟨⟨fun {_} => u _,ha⟩,t⟩⟩

theorem flag_iff (m : ModelsZF M) :
    Flag M (pair d A) ↔ d ∈ M ∧ d.IsOrdinal ∧ A ∈ filter M d := by
  constructor
  · rintro ⟨i,hi,o,F,hf,t,B,hb,e⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    rw [show F = filter M d from (filter_iff m hi hf).mp t] at hb
    exact ⟨hi,ordinal_iff.mp o,hb⟩
  rintro ⟨hd,o,h⟩
  have hf := filter_in m hd
  exact ⟨_,hd,ordinal_iff.mpr o,_,hf,(filter_iff m hd hf).mpr rfl,_,h,rfl⟩

end
end UniversalDet.Foundations.Berkeley
