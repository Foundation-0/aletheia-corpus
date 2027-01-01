import Continuum.OrderTables
namespace CanonicalContinuum.Positions
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
local notation "F₀" => Long.lists M I Y
local notation "C₀" => trace M I

def Check (M I Y S : Z) :=
  ∃ F ∈ M, Functions M I Y F ∧ ∃ C ∈ M, TraceCode M I C ∧
    ∃ P ∈ M, Row true F Y C P ∧ ∃ R ∈ M, Row false F Y C R ∧
    ∀ f ∈ F, Pass M F P R f → Hit Y C f S

theorem check_code (i y s : ι) : Expressible (fun M v => Check M (v i) (v y) (v s)) := by
  unfold Check
  apply Expressible.bound
  apply Expressible.conj
  · unfold Functions
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (code_trace _ _)
  apply Expressible.bound
  apply Expressible.conj (row_code true _ _ _ _)
  apply Expressible.bound
  apply Expressible.conj (row_code false _ _ _ _)
  apply Expressible.boundedAll
  apply Expressible.impl (pass_code _ _ _ _)
  unfold Hit
  firstOrder

theorem check_iff (m : ModelsZF M) (i : I ∈ M) (y : Y ∈ M) :
    Check M I Y S ↔ Test M I Y S := by
  constructor
  · rintro ⟨F,h,e,C,k,q,P,_,a,R,_,b,t⟩
    obtain rfl := (functions_iff m h).mp e
    obtain rfl := (trace_unique m i k).mp q
    obtain rfl := row_iff.mp a
    obtain rfl := row_iff.mp b
    exact t
  have f := Long.lists_mem m i y
  have c := trace_mem m i
  exact fun t => ⟨_,f,(functions_iff m f).mpr rfl,_,c,(trace_unique m i c).mpr rfl,
    _,table_mem m f y c,row_iff.mpr rfl,_,table_mem m f y c,row_iff.mpr rfl,t⟩

def result (M I Y : Z) := (Y.powerset ∩ M).sep (Test M I Y)

theorem result_iff : S ∈ result M I Y ↔ (S ⊆ Y ∧ S ∈ M) ∧ Test M I Y S := by
  rw [result,mem_sep,mem_inter,mem_powerset]

theorem result_mem (m : ModelsZF M) (i : I ∈ M) (y : Y ∈ M) : result M I Y ∈ M := by
  have e : Test M I Y = Check M I Y :=
    funext fun _ => propext (check_iff m i y).symm
  unfold result
  rw [e]
  exact (check_code (ι := Option (Fin 2)) (some 0) (some 1) none).sep
    m (m.power _ y) ![I,Y] (by intro j; fin_cases j; exact i; exact y)

def Formula (w : Form (Fin 1)) (M Y A : Z) :=
  ∃ I ∈ M, Holds M w (fun _ => I) ∧ ∀ S ∈ M,
    S ∈ A ↔ (∀ x ∈ S, x ∈ Y) ∧ Check M I Y S

theorem formula_code (w : Form (Fin 1)) (y a : ι) :
    Expressible (fun M v => Formula w M (v y) (v a)) := by
  unfold Formula
  apply Expressible.bound
  apply Expressible.conj (pure_expr w (fun _ => none))
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply check_code

theorem formula_iff {w : Form (Fin 1)} (m : ModelsZF M) (h : Long.Specifies w M I)
    (y : Y ∈ M) (a : A ∈ M) : Formula w M Y A ↔ A = result M I Y := by
  constructor
  · rintro ⟨J,j,t,k⟩
    obtain rfl := (h.2 _ j).mp t
    ext S
    rw [result_iff,← check_iff m j y]
    constructor
    · intro l
      have b := m.trans _ a l
      obtain ⟨u,v⟩ := (k _ b).mp l
      exact ⟨⟨fun _ z => u _ z,b⟩,v⟩
    rintro ⟨⟨u,b⟩,v⟩
    exact (k _ b).mpr ⟨fun _ z => u z,v⟩
  rintro rfl
  refine ⟨_,h.1,(h.2 _ h.1).mpr rfl,?_⟩
  intro S s
  rw [result_iff,check_iff m h.1 y]
  exact and_congr_left fun _ => ⟨fun v _ z => v.1 z,fun v => ⟨fun _ z => v _ z,s⟩⟩

theorem uniform : ∃ φ : Form (Fin 2), ∀ M, ModelsZF M → ∀ α, Next M Ordinal.omega0 α →
    ∀ Y ∈ M, ∀ A ∈ M, Holds M φ ![Y,A] ↔ A = result M α.toZFSet Y := by
  obtain ⟨o,k⟩ := Long.omega_spec
  obtain ⟨w,v⟩ := Long.succ_spec o
  obtain ⟨φ,u⟩ := formula_code w (0 : Fin 2) 1
  refine ⟨φ,?_⟩
  intro M m α r Y y A a
  exact (u M m.trans (fun _ => False) ![Y,A] (by intro i; fin_cases i; exact y; exact a)).trans
    (formula_iff m (v _ m _ _ (k _ m) r) y a)

end
end CanonicalContinuum.Positions
