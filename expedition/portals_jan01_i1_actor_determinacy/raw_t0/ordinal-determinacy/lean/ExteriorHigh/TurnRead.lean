import ExteriorHigh.GuardRun
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}

variable {p q v z i k j' t f y x o u b c : Z}
open Descriptive

def right (x : Play (Letter K)) : Play (Letter K) := fun i => x (2*i+1)
def left (x : Play (Letter K)) : Play (Letter K) := fun i => x (2*i)

def ReadOdd (O R K n p q : Z) :=
  IsFunc n K q ∧ ∀ i ∈ n, ∃ j ∈ O, pair i j ∈ R ∧ ∃ z ∈ K, pair j z ∈ p ∧ pair i z ∈ q

theorem read_odd {n : ℕ} (x : Play (Letter K)) (s : p ⊆ playZ x)
    (r : ∀ i < n, pair (natZ (2*i+1)) (right x i).val ∈ p) :
    ReadOdd omegaZ (rounds .second) K (natZ n) p q ↔ q = posZ (prefixAt (right x) n) := by
  constructor
  · rintro ⟨f,g⟩
    ext z
    constructor
    · intro h
      obtain ⟨i,hi,y,_,rfl⟩ := mem_prod.mp (f.1 h)
      obtain ⟨i,lt,rfl⟩ := natZ_cases hi
      obtain ⟨_,_,e,u,_,a,b⟩ := g _ hi
      obtain rfl := (rounds_at _ _ _).mp e
      obtain rfl := (at_nat x _).mp (s a)
      obtain rfl := (f.2 _ hi).unique h b
      exact (Match.history_mem _ _ _).mpr ⟨i,lt,rfl⟩
    intro h
    obtain ⟨i,l,rfl⟩ := (Match.history_mem _ _ _).mp h
    obtain ⟨_,_,e,u,_,a,b⟩ := g _ (natZ_lt.mpr l)
    obtain rfl := (rounds_at _ _ _).mp e
    obtain rfl := (at_nat x _).mp (s a)
    exact b
  rintro rfl
  refine ⟨Match.history _ _,?_⟩
  intro i hi
  obtain ⟨i,l,rfl⟩ := natZ_cases hi
  exact ⟨_,natZ_in_omega _,(rounds_at _ _ _).mpr rfl,_,(right x i).property,r i l,
    (Match.history_mem _ _ _).mpr ⟨i,l,rfl⟩⟩

theorem read_pre (x : Play (Letter K)) {n r : ℕ} (h : 2*n ≤ r) :
    ReadOdd omegaZ (rounds .second) K (natZ n) (posZ (prefixAt x r)) q ↔
      q = posZ (prefixAt (right x) n) :=
  read_odd x (history_sub x r) (fun i l =>
    (Match.history_mem _ _ _).mpr ⟨2*i+1,by omega,rfl⟩)

theorem entry_pre (x : Play (Letter K)) {i n : ℕ} (h : i < n) :
    pair (natZ i) z ∈ posZ (prefixAt x n) ↔ (x i).val = z :=
  ⟨fun e => (at_nat x i).mp (history_sub x n e),fun e =>
    (Match.history_mem x _ _).mpr ⟨i,h,by rw [e]⟩⟩

def PickOdd : Forcing.Binary (Fin 3) := fun _ v i z =>
  ∃ j ∈ v 0, pair i j ∈ v 1 ∧ pair j z ∈ v 2

theorem right_mem (m : ModelsZF M) (hk : K ∈ M) (x : Play (Letter K)) (hx : playZ x ∈ M) :
    playZ (right x) ∈ M := by
  have e : Forcing.Definable PickOdd := by intro β v i y;unfold PickOdd;firstOrder
  let v := ![omegaZ,rounds .second,playZ x]
  have eq : playZ (right x) = Tower.relation PickOdd M v omegaZ K := by
    ext z
    constructor
    · intro a
      obtain ⟨n,rfl⟩ := mem_range.mp a
      exact relation_iff.mpr ⟨natZ_in_omega n,(right x n).property,_,natZ_in_omega _,
        (rounds_at _ _ _).mpr rfl,(at_nat x _).mpr rfl⟩
    intro a
    obtain ⟨_,hi,_,_,rfl,_,_,t,b⟩ := (mem_sep.mp a).2
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain rfl := (rounds_at _ _ _).mp t
    exact (at_nat _ _).mpr ((at_nat x _).mp b)
  rw [eq]
  exact relation_mem m e (by intro i;fin_cases i;exact m.omega_mem;exact rounds_mem m _;exact hx) m.omega_mem hk

end
end UniversalDet.ExteriorHigh.Flow
