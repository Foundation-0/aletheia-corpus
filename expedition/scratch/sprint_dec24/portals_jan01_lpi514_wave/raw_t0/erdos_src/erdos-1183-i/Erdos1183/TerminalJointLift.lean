import Erdos1183.TerminalRun
import Erdos1183.TerminalJoint
import Erdos1183.TerminalMultiplicity

/-! Lifting an unweighted success count for JOINT to a count on a
light block of arbitrary rank multiplicities. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {F B Y Z : Finset α} {wt : α → ℕ} {E : Finset (Finset α)}
variable {ok : ℕ → Prop} {s A g p u r R K a b d n : ℕ} {S : Finset ℕ}
variable {primary : RunRow} {rs : List RunRow}

def LightCap (wt : α → ℕ) (Y : Finset α) (K : ℕ) : Prop :=
  ∀ j, (rankFamily (inducedWeight wt Y) j).card ≤ K

def AllStarts (S : Finset ℕ) (wt : α → ℕ) (Y : Finset α) (v : RunRow) : Prop :=
  ∀ Z ∈ Tree.traces Y, v.sites (weight wt Z) ⊆ S

noncomputable def inducedRow (wt : α → ℕ) (F Y : Finset α) (a b d n : ℕ) : RunRow :=
  ⟨a+weight wt (fixedBottom (F ∪ Y))+b,d,n⟩

theorem ConvexPart.allStarts (hf : ConvexPart F) (hy : ConvexPart Y)
    (ha : Apart F Y) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hr : row b d n ⊆ idealWeights (inducedWeight wt F)) :
    AllStarts S wt Y (inducedRow wt F Y a b d n) := by
  intro Z hz
  unfold RunRow.sites inducedRow
  dsimp
  rw [Nat.add_right_comm _ b]
  exact hf.row_support hy ha hs hz hr

theorem LightCap.records (h : LightCap wt Y K) {W : Finset ℕ}
    {T : Finset (Finset α)} (ht : T ⊆ Tree.traces Y)
    (hs : ∀ Z ∈ T, weight wt Z ∈ W) : T.card ≤ W.card*K := by
  let L := fun j => (Tree.traces Y).filter fun Z => weight wt Z = j
  have hu : T ⊆ W.biUnion L := fun Z hz =>
    mem_biUnion.mpr ⟨_,hs _ hz,mem_filter.mpr ⟨ht hz,rfl⟩⟩
  refine union_cost hu ?_
  intro j _
  refine le_trans ?_ (h j)
  have he : ∀ Z ∈ L j, Tree.extend (Tree.restrict Y Z) = Z := fun Z hz =>
    Tree.extend_restrict (Tree.mem_traces.mp (mem_filter.mp hz).1).1
  apply card_le_card_of_injOn (Tree.restrict Y)
  · intro Z hz
    obtain ⟨hZ,hj⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_ideals.mpr (Tree.restrict_ideal hZ),?_⟩
    change weight (fun x : ↥Y => wt x.1) _ = _
    rwa [← Tree.extend_weight,he _ hz]
  · intro Z hz V hv heq
    exact (he _ hz).symm.trans ((congrArg Tree.extend heq).trans (he _ hv))

theorem LightCap.joint (h : LightCap wt Y K)
    (ha : ∀ v ∈ rs, AllStarts S wt Y v)
    (hs : (success S (weight wt Y) rs).card ≤ R) :
    (Tree.traces Y).card ≤ R*K := by
  refine (h.records (W := success S (weight wt Y) rs) Subset.rfl ?_).trans
    (Nat.mul_le_mul_right _ hs)
  intro Z hz
  exact mem_success.mpr ⟨weight_mono _ (Tree.mem_traces.mp hz).1,fun v hv => ha v hv Z hz⟩

theorem DoubleTest.of_joint (h : LightCap wt Y K) (hp : AllStarts S wt Y primary)
    (ht : ∀ e, ok e → ∀ x ∈ B, ∀ b, (success S (weight wt Y)
      [primary,⟨b,e,r⟩,⟨b+wt x,e,r⟩]).card ≤ R) :
    DoubleTest wt B Y ok S r (R*K) := by
  intro e he x hx b
  let rs := [primary,RunRow.mk b e r,RunRow.mk (b+wt x) e r]
  let W := success S (weight wt Y) rs
  let T := (Tree.traces Y).filter fun Z => weight wt Z ∈ W
  have hh : T.card ≤ W.card*K := h.records (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  refine ⟨T,hh.trans (Nat.mul_le_mul_right _ (ht e he x hx b)),?_⟩
  intro Z hz h1 h2
  refine mem_filter.mpr ⟨hz,mem_success.mpr ⟨weight_mono _ (Tree.mem_traces.mp hz).1,?_⟩⟩
  intro v hv
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact hp _ hz
  · exact h1
  · change row (b+wt x+weight wt Z) e r ⊆ S
    rwa [Nat.add_right_comm]

theorem RunData.joint (h : RunData wt E F B Y ok s A g p u)
    (hk : LightCap wt Y K) (ha : ∀ v ∈ rs, AllStarts S wt Y v)
    (hs : (success S (weight wt Y) rs).card ≤ R) :
    E.card ≤ R*K * 2^(A+u+p) :=
  h.crude.trans (Nat.mul_le_mul_right _ (hk.joint ha hs))

end Erdos1183.Terminal
