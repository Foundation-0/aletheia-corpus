import UniversalDet.LimitLevel
import UniversalDet.SeedRun

/-!
# First-order formulas for row bounds

The formulas are witnessed on arbitrary transitive carriers. Equivalence
to Level, Next and AtLimit is proved in ZF with the specified ordinal
parameters in the carrier. The rank and choice of the carrier play no
role. The bound variable K is tested for ordinality explicitly.
-/
namespace UniversalDet.Rows
noncomputable section
open ZFSet Iteration Search.Code.Listing Limit.Packing
variable {M : Z} {σ γ : Ord} {α : Type}

def Initial (M K : Z) : Prop :=
  ∀ i ∈ K, ¬ ∃ F ∈ M, IsFunc i K F ∧ ∀ y ∈ K, ∃ x ∈ i, pair x y ∈ F

def Regular (M K : Z) : Prop :=
  ∀ i ∈ K, ∀ F ∈ M, IsFunc i K F →
    ∃ b ∈ K, ∀ j ∈ i, ∀ t ∈ K, pair j t ∈ F → ∀ u ∈ t, u ∈ b

def History (M I : Z) : Prop :=
  ∀ X ∈ M, ∀ R ∈ M, Seed.Total M I X R → ∃ F ∈ M, Seed.Run M I X R F

def Short (M K : Z) : Prop := ∀ i ∈ K, History M i

def Test (M ω K : Z) : Prop :=
  OrdinalTest K ∧ ω ∈ K ∧ Initial M K ∧ Regular M K ∧ Short M K

theorem initial_code (k : α) : Expressible (fun W v => Initial W (v k)) := by
  unfold Initial
  firstOrder

theorem regular_code (k : α) : Expressible (fun W v => Regular W (v k)) := by
  unfold Regular
  firstOrder

theorem history_code (k : α) : Expressible (fun W v => History W (v k)) := by
  unfold History Seed.Total Seed.Run
  firstOrder

theorem short_code (k : α) : Expressible (fun W v => Short W (v k)) :=
  Expressible.boundedAll k (history_code none)

theorem test_code (ω k : α) : Expressible (fun W v => Test W (v ω) (v k)) := by
  unfold Test OrdinalTest
  apply Expressible.conj
  · firstOrder
  exact (Expressible.member ω k).conj ((initial_code k).conj
    ((regular_code k).conj (short_code k)))

theorem initial_iff (hg : γ.toZFSet ∈ M) : Initial M γ.toZFSet ↔ CardinalIn M γ := by
  refine ⟨fun h => ⟨hg,fun _ a => h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr a)⟩,?_⟩
  intro h i hi
  obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  exact h.2 a ha

theorem regular_iff : Regular M γ.toZFSet ↔ RegularBound M γ := by
  constructor
  · intro h a ha F hf fn
    obtain ⟨b,hb,k⟩ := h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha) F hf fn
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    exact ⟨i,hi,fun j hj t p _ e => k j hj t (pair_mem_prod.mp (fn.1 p)).2 p _ e⟩
  · intro h i hi F hf fn
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    obtain ⟨b,hb,k⟩ := h a ha F hf fn
    exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr hb,fun j hj t _ p _ e => k j hj t p e⟩

theorem history_iff (m : ModelsZF M) (hg : γ.toZFSet ∈ M) :
    History M γ.toZFSet ↔ HistoryDC M γ := by
  have tr := (isOrdinal_toZFSet γ).isTransitive
  constructor
  · intro s X hx R hr tot
    obtain ⟨F,hf,run⟩ := s X hx R hr tot
    exact ⟨F,hf,run.1,fun _ hi _ k => run.read tr hi k⟩
  · intro s X hx R hr tot
    obtain ⟨F,hf,fn,ok⟩ := s X hx R hr tot
    refine ⟨F,hf,fn,?_⟩
    intro i hi y _ k
    exact ⟨_,take_mem m (m.trans _ hg hi) hf,take_function fn (tr _ hi),
      fun _ e => by unfold takeBelow filterPairs at e; exact (mem_sep.mp e).1,ok i hi y k⟩

theorem short_iff (m : ModelsZF M) (hg : γ.toZFSet ∈ M) :
    Short M γ.toZFSet ↔ ∀ a < γ, HistoryDC M a := by
  constructor
  · intro h a ha
    exact (history_iff m (low m hg ha)).mp (h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha))
  · intro h i hi
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    exact (history_iff m (low m hg ha)).mpr (h _ ha)

theorem test_iff (m : ModelsZF M) (hg : γ.toZFSet ∈ M) :
    Test M omegaZ γ.toZFSet ↔ Level M γ := by
  rw [Test,Search.Code.Listing.ordinal_iff,and_iff_right (isOrdinal_toZFSet γ),omegaZ,
    Ordinal.toZFSet_mem_toZFSet_iff,initial_iff hg,regular_iff,short_iff m hg]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.infinite,h.cardinal,h.regular,h.dc⟩⟩

def NextTest (M S K : Z) : Prop :=
  OrdinalTest K ∧ (¬ Lists M S K) ∧ ∀ b ∈ K, Lists M S b

def LimitTest (M S K : Z) : Prop :=
  (Regular M S ∧ K = S) ∨ (¬ Regular M S ∧ NextTest M S K)

theorem lists_code (s k : α) : Expressible (fun W v => Lists W (v s) (v k)) := by
  unfold Lists Covers
  apply Expressible.bound
  apply Expressible.conj
  · exact Search.Code.Collapse.unique_expressible none
  · firstOrder

theorem next_code (s k : α) : Expressible (fun W v => NextTest W (v s) (v k)) := by
  unfold NextTest OrdinalTest
  apply Expressible.conj
  · firstOrder
  exact (lists_code s k).neg.conj (Expressible.boundedAll k (lists_code (some s) none))

theorem limit_code (s k : α) : Expressible (fun W v => LimitTest W (v s) (v k)) :=
  ((regular_code s).conj (Expressible.eq k s)).disj
    ((regular_code s).neg.conj (next_code s k))

theorem next_iff (hg : γ.toZFSet ∈ M) :
    NextTest M σ.toZFSet γ.toZFSet ↔ Next M σ γ := by
  rw [NextTest,Search.Code.Listing.ordinal_iff,and_iff_right (isOrdinal_toZFSet γ)]
  refine ⟨fun h => ⟨hg,h.1,fun _ a => h.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr a)⟩,
    fun h => ⟨h.large,?_⟩⟩
  intro i hi
  obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  exact h.small a ha

theorem limit_iff (hg : γ.toZFSet ∈ M) :
    LimitTest M σ.toZFSet γ.toZFSet ↔ AtLimit M σ γ := by
  rw [LimitTest,AtLimit,regular_iff,Ordinal.toZFSet_injective.eq_iff,next_iff hg]

end
end UniversalDet.Rows
