import UniversalDet.SeedChoice
import UniversalDet.GroundBounds

/-! A uniform set of value names at one coordinate.
We bound possible names for the whole target rank by Collection on
the prefix order. An active child has strictly smaller rank. -/
namespace UniversalDet.Row
noncomputable section
open ZFSet Search.Code Iteration Forcing Limit.Hierarchy

variable {M P R t g H B U p q y : Z} {α : Type} {δ : Ord}

def target : Form (Fin 2) := (code_value (0 : Fin 2) 1).choose

def Names (M P R t H q y : Z) :=
  ∃ a ∈ M, Trace Collects M t H a ∧ forces M P R q target ![a,y]

def Below (M P R t H p y : Z) :=
  ∃ q ∈ P, relates R q p ∧ Names M P R t H q y

def Dense (M P R t H U : Z) :=
  ∀ p ∈ P, ∃ y ∈ U, Below M P R t H p y

def Bound (M P R t H B : Z) :=
  Search.Code.Listing.OrdinalTest B ∧
    ∃ U ∈ M, Value M B U ∧ Dense M P R t H U

def Minimum (M P R t H B : Z) :=
  Bound M P R t H B ∧ ∀ C ∈ B, ¬ Bound M P R t H C

def Reservoir (M P R t H U : Z) :=
  ∃ B ∈ M, Minimum M P R t H B ∧ Value M B U

theorem names_code (p r t h q y : α) :
    Expressible (fun W v => Names W (v p) (v r) (v t) (v h) (v q) (v y)) := by
  unfold Names
  apply Expressible.bound
  apply Expressible.conj
  · apply trace_code collects_code
  have a := forces_code target (some p) (some r) (some q) ![none,some y]
  have e (v : Option α → Z) : v ∘ ![none,some y] = ![v none,v (some y)] := by
    funext i; fin_cases i <;> rfl
  simp only [e] at a
  exact a

theorem below_code (p r t h a y : α) :
    Expressible (fun W v => Below W (v p) (v r) (v t) (v h) (v a) (v y)) := by
  unfold Below
  apply Expressible.bounded
  apply Expressible.conj
  · apply Expressible.link
  · apply names_code

theorem dense_code (p r t h u : α) :
    Expressible (fun W v => Dense W (v p) (v r) (v t) (v h) (v u)) := by
  unfold Dense
  apply Expressible.boundedAll
  apply Expressible.bounded
  apply below_code

theorem bound_code (p r t h b : α) :
    Expressible (fun W v => Bound W (v p) (v r) (v t) (v h) (v b)) := by
  unfold Bound
  apply Expressible.conj
  · unfold Search.Code.Listing.OrdinalTest; firstOrder
  apply Expressible.bound
  exact Expressible.conj (code_value _ _) (dense_code _ _ _ _ _)

theorem reservoir_code (p r t h u : α) :
    Expressible (fun W v => Reservoir W (v p) (v r) (v t) (v h) (v u)) := by
  unfold Reservoir Minimum
  apply Expressible.bound
  apply Expressible.conj
  · apply Expressible.conj
    · apply bound_code
    apply Expressible.boundedAll
    apply Expressible.neg
    apply bound_code
  · apply code_value

theorem names_iff (m : ModelsZF M) (ht : t ∈ M) (hh : H ∈ M) :
    Names M P R t H q y ↔ forces M P R q target ![check t H,y] := by
  constructor
  · rintro ⟨a,ha,h,k⟩
    rwa [(check_iff m ht hh ha).mp h] at k
  · intro k
    have v := check_mem m ht hh
    exact ⟨_,v,(check_iff m ht hh v).mpr rfl,k⟩

theorem truth (b : Base M P R) (ht : IsTop P R t) (gen : Generic M P R g)
    (hd : δ.toZFSet ∈ M) (hy : y ∈ M) :
    val g y = rankIn (extension M g) δ ↔ ∃ q ∈ g, Names M P R t δ.toZFSet q y := by
  let v := ![check t δ.toZFSet,y]
  have k := b.point ht.1
  have hv : InModel M v := by intro i; fin_cases i; exact check_mem b.model k hd; exact hy
  have vv : InModel (extension M g) (val g ∘ v) :=
    fun i => (eval_extension _ _ _).mpr ⟨_,hv i,rfl⟩
  simp only [names_iff b.model k hd]
  rw [← b.truth gen target v hv]
  refine Iff.trans ?_ ((code_value (0 : Fin 2) 1).choose_spec _ (b.transitive g) _ _ vv).symm
  change _ ↔ Value _ (val g (check t δ.toZFSet)) (val g y)
  rw [val_check (ht.member gen)]
  exact ⟨fun e => e.symm ▸ (built (b.zf gen) (b.ground gen hd)).2,
    value_eq (b.transitive g) (vv 1)⟩

theorem bound_exists (b : Base M P R) (ht : IsTop P R t) (cnt : (M : Set Z).Countable)
    (hd : δ.toZFSet ∈ M) : ∃ B ∈ M, Bound M P R t δ.toZFSet B := by
  let T : Binary (Fin 4) := fun W v => Below W (v 0) (v 1) (v 2) (v 3)
  have defT : Definable T := by
    intro β f x y
    exact below_code (f 0) (f 1) (f 2) (f 3) x y
  have hv := b.four (b.point ht.1) hd
  obtain ⟨A,ha,h⟩ := collection b.model b.order.conditions defT hv
  obtain ⟨u,d⟩ := built b.model (b.model.rankOrdinal ha)
  refine ⟨_,b.model.rankOrdinal ha,Search.Code.Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),
    _,u,d,?_⟩
  intro p hp
  obtain ⟨g,gen,hg⟩ := b.through cnt hp
  obtain ⟨y,hy,eq⟩ := (eval_extension _ _ _).mp (built (b.zf gen) (b.ground gen hd)).1
  obtain ⟨q,hq,f⟩ := (truth b ht gen hd hy).mp eq
  obtain ⟨r,hr,l,k⟩ := gen.directed _ hg _ hq
  have n := (names_iff b.model (b.point ht.1) hd).mp f
  obtain ⟨z,hz,w⟩ := h p hp ⟨y,hy,r,gen.cond _ hr,l,
    (names_iff b.model (b.point ht.1) hd).mpr (b.monotone k n)⟩
  exact ⟨z,rankIn_iff.mpr ⟨b.model.trans _ ha hz,rank_lt_of_mem hz⟩,w⟩

end
end UniversalDet.Row
