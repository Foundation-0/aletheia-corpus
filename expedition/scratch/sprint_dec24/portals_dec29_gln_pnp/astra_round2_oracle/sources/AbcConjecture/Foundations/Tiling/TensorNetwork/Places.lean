module

public import AbcConjecture.Foundations.Tiling.TensorNetwork.NetworkSums

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.NetworkSteps
variable {B V : Type} {D : CapData B}

def posQ (D : CapData B) : Q D → E2 := Sum.elim D.pos (Sum.elim (fun j => D.pos (D.kv j)) D.xp)

open Classical in
def atQ (V : Type) [Fintype V] (r : Q D → Prop) : Finset (V ⊕ Q D) := {p | ∃ q, p = .inr q ∧ r q}

variable [Fintype V] {r r' : Q D → Prop}

@[simp] theorem inl_notMem_atQ (v : V) : (Sum.inl v : V ⊕ Q D) ∉ atQ V r := by simp [atQ]
@[simp] theorem inr_mem_atQ {q : Q D} : (Sum.inr q : V ⊕ Q D) ∈ atQ V r ↔ r q := by simp [atQ]

theorem atQ_mono (h : ∀ q, r q → r' q) : atQ V r ⊆ atQ V r' := by
  rintro (v | q) hp
  · exact absurd hp (inl_notMem_atQ v)
  · exact inr_mem_atQ.2 (h q (inr_mem_atQ.1 hp))

theorem actPlace_image_atQ (y : V → E2) : D.actPlace y '' (atQ V r : Finset _) = posQ D '' {q | r q} := by
  ext x
  constructor
  · rintro ⟨v | q, hp, rfl⟩
    · exact absurd hp (inl_notMem_atQ v)
    · exact ⟨q, inr_mem_atQ.1 hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨.inr q, inr_mem_atQ.2 hq, rfl⟩

theorem isBounded_posQ (r : Q D → Prop) : Bornology.IsBounded (posQ D '' {q | r q}) := (Set.toFinite _).isBounded

theorem isBounded_vert (b : B) : Bornology.IsBounded (D.vert b) :=
  (Set.toFinite (D.pos '' {a | D.node a = b})).isBounded

theorem posQ_vert (b : B) : posQ D '' {q | q.isLeft ∧ nd D q = b} = D.vert b := by
  ext x
  constructor
  · rintro ⟨a | j, hq, rfl⟩
    · exact ⟨a, hq.2, rfl⟩
    · simp at hq
  · rintro ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨rfl, ha⟩, rfl⟩

theorem intrinsicVolume_pair_eq_len (j : D.J) : HalfPerimeter (posQ D '' {q | q = .inr (.inl j) ∨ q = .inr (.inr j)}) = D.len j := by
  rw [CapData.len, ← V1_pair, V1_eq_halfPerimeter]
  congr 1
  rw [show {q : Q D | q = .inr (.inl j) ∨ q = .inr (.inr j)} = {.inr (.inl j), .inr (.inr j)} from rfl,
    Set.image_pair, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
  rfl

theorem intrinsicVolume_singleton_posQ (q₀ : Q D) : HalfPerimeter (posQ D '' {q | q = q₀}) = 0 := by
  rw [show {q : Q D | q = q₀} = {q₀} from rfl, Set.image_singleton, firstIntrinsicVolume_singleton]

theorem intrinsicVolume_cap_le [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.Good ε γ₀) (i : D.C) :
    HalfPerimeter (posQ D '' {q | partyCap D q = some i}) ≤ HalfPerimeter (D.pos '' {a | D.capOf a = some i}) := by
  refine firstIntrinsicVolume_mono ?_ (Set.toFinite _).isBounded
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact ⟨a, hq, rfl⟩
  · exact ⟨D.kv j, (hD.capOf_pairVertex_eq j).trans hq, rfl⟩
  · exact nomatch hq

theorem intrinsicVolume_node_le [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.Good ε γ₀) {b : B} (h : ∀ q, r q → nd D q = b) :
    HalfPerimeter (posQ D '' {q | r q}) ≤ HalfPerimeter (D.vert b) := by
  rw [← firstIntrinsicVolume_convexHull (isBounded_vert b)]
  refine firstIntrinsicVolume_mono ?_ (isBounded_convexHull.2 (isBounded_vert b))
  rintro _ ⟨a | j | j, hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨a, h _ hq, rfl⟩
  · exact subset_convexHull ℝ _ ⟨D.kv j, h _ hq, rfl⟩
  · exact h _ hq ▸ hD.pairPoint_mem j

end AbcFoundations.Tiling.NetworkSteps
