import Erdos1183.TreeAngles

/-! A panel with finite lists of actual angular tests. The density
calculation applies uniformly to every interval at least as long as T. -/

namespace Erdos1183.Tree.Angle
open Finset
open scoped Classical BigOperators

structure ListTests (T D : ℕ) where
  P : ℤ
  E : ℤ
  W : ℤ
  names : ℕ → Finset ℕ
  keys : ℕ → ℕ → Finset Key
  pos : 0 < P
  room : D ≤ T
  good : ∀ j y, ∀ k ∈ keys j y, k.Good P E W T D

namespace ListTests
variable {T D : ℕ} (C : ListTests T D)

def tests : Tests T where
  radius := D
  local_radius := C.room
  names := C.names
  tight := fun j y x => ∃ k ∈ C.keys j y, k.Fits C.P C.E x
  relaxed := fun j y x => ∃ k ∈ C.keys j y, k.Fits C.P C.W x
  near := by
    rintro j y x ⟨k,hk,he⟩ z hz hu
    refine ⟨k,hk,he.move ?_ (C.good j y k hk).pad⟩
    rw [abs_le]
    omega

theorem count (j y a L : ℕ) (hl : T ≤ L) :
    ((((range L).filter fun z => C.tests.relaxed j y (a+z)).card : ℤ) * C.P) ≤
      (C.keys j y).card * (12*L*C.W) := by
  let F (k : Key) := (range L).filter fun z => k.Fits C.P C.W (↑(a+z : ℕ))
  have hs : ((range L).filter fun z => C.tests.relaxed j y (a+z)) ⊆
      (C.keys j y).biUnion F := by
    intro z hz
    obtain ⟨hz,k,hk,hf⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hz,hf⟩⟩
  have he := (card_le_card hs).trans card_biUnion_le
  refine (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr he) C.pos.le).trans ?_
  rw [Nat.cast_sum,sum_mul]
  have hu : (∑ k ∈ C.keys j y, (F k |>.card : ℤ)*C.P) ≤
      ∑ _k ∈ C.keys j y, 12*L*C.W :=
    sum_le_sum fun k hk => (C.good j y k hk).interval a L hl
  rwa [sum_const,nsmul_eq_mul] at hu

theorem sparse {A : Axis} {M ρ : ℝ} (hr : 0 ≤ ρ)
    (hn : ∀ j < A.count, ((C.names j).card : ℝ) ≤ M)
    (hW : ∀ j < A.count, ∀ y ∈ C.names j,
      12*((C.keys j y).card : ℝ)*C.W ≤ ρ*C.P) : C.tests.Sparse A M ρ := by
  refine ⟨hr,hn,?_⟩
  intro j hj y hy a L hl
  have hp : 0 < (C.P : ℝ) := by exact_mod_cast C.pos
  have hu : (((range L).filter fun z => C.tests.relaxed j y (a+z)).card : ℝ) * C.P ≤
      ((C.keys j y).card : ℝ) * (12*L*C.W) := by exact_mod_cast C.count j y a L hl
  apply le_of_mul_le_mul_right _ hp
  linarith only [hu,mul_le_mul_of_nonneg_right (hW _ hj _ hy) (Nat.cast_nonneg (α := ℝ) L)]

end ListTests
end Erdos1183.Tree.Angle
