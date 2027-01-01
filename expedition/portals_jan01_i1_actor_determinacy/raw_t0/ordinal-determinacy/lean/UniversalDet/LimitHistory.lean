import UniversalDet.LimitZF
import UniversalDet.Express

/-!
# Reconstructing bounded histories inside a preceding model

Use the *same syntactic formula* φ : Form (Fin 1) at all successor stages.
A history G is a set of pairs. Its i-th section is read on the fixed rank R.
At each time t, test membership in every successor image from B up to t.
This works for a descending sequence and makes the limit case a literal
intersection. A stage is reachable if some history passes all earlier tests.

All uses of Separation below have actual first-order formula witnesses.
In particular the ambient external sequence of models is not a parameter.
-/

namespace UniversalDet.Limit
noncomputable section
open ZFSet

variable {α : Type} {M R B G t : Z}

abbrev Rule := Form (Fin 1)

def Next (φ : Rule) (M R B G t x : Z) : Prop :=
  ∀ i ∈ t, i ∉ B → ∃ V ∈ M,
    (∀ y ∈ M, y ∈ V ↔ y ∈ R ∧ pair i y ∈ G) ∧
    x ∈ V ∧ Holds V φ (fun _ => x)

def Valid (φ : Rule) (M R B G t : Z) : Prop :=
  ∀ i ∈ t, i ∉ B → ∀ y ∈ R, pair i y ∈ G ↔ Next φ M R B G i y

def Reach (φ : Rule) (M R B t x : Z) : Prop :=
  ∃ G ∈ M, Valid φ M R B G t ∧ Next φ M R B G t x

theorem expresses_rule (φ : Rule) (r x : α) :
    Expressible (fun _ v => Holds (v r) φ (fun _ => v x)) := by
  refine ⟨relativize r (fun _ => x) φ, ?_⟩
  intro W hw S v hv
  exact sat_relativize_pred S (hw _ (hv r)) φ r (fun _ => x) v rfl

theorem expresses_next (φ : Rule) (r b g i x : α) :
    Expressible (fun W v => Next φ W (v r) (v b) (v g) (v i) (v x)) := by
  unfold Next
  apply Expressible.boundedAll
  apply Expressible.impl
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply expresses_rule

theorem expresses_valid (φ : Rule) (r b g t : α) :
    Expressible (fun W v => Valid φ W (v r) (v b) (v g) (v t)) := by
  unfold Valid
  apply Expressible.boundedAll
  apply Expressible.impl
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.iff
  · firstOrder
  apply expresses_next

theorem expresses_reach (φ : Rule) (r b t x : α) :
    Expressible (fun W v => Reach φ W (v r) (v b) (v t) (v x)) := by
  unfold Reach
  apply Expressible.bound
  apply Expressible.conj
  · apply expresses_valid
  · apply expresses_next

/-- The internal candidate history for stages strictly below t. -/
def history (φ : Rule) (M R B t : Z) : Z :=
  filterPairs (prod t R) (Reach φ M R B)

theorem history_mem (φ : Rule) (m : ModelsZF M) (hr : R ∈ M) (hb : B ∈ M) (ht : t ∈ M) :
    history φ M R B t ∈ M := by
  let v : Fin 2 → Z := ![R,B]
  have hv : InModel M v := by
    intro i; fin_cases i
    · exact hr
    · exact hb
  let tag : Fin 2 → Option (Option (Option (Fin 2))) := fun i => some (some (some i))
  obtain ⟨p, hp⟩ := expresses_reach φ (tag 0) (tag 1) (some none) none
  have hprod := m.product ht hr
  apply m.filter hprod _ v hv p
  intro x hx y hy z hz
  exact hp M m.trans (fun _ => False) (bindVar y (bindVar x (bindVar z v)))
    (in_bind hy (in_bind hx (in_bind (m.trans _ hprod hz) hv)))

theorem history_entry (φ : Rule) {i x : Z} (hi : i ∈ t) (hx : x ∈ R) :
    pair i x ∈ history φ M R B t ↔ Reach φ M R B i x := by
  rw [history, pair_filterPairs, and_iff_right (pair_mem_prod.mpr ⟨hi, hx⟩)]

theorem reachable_mem (φ : Rule) (m : ModelsZF M) (hr : R ∈ M) (hb : B ∈ M)
    (ht : t ∈ M) : R.sep (Reach φ M R B t) ∈ M := by
  let v : Fin 3 → Z := ![R,B,t]
  have hv : InModel M v := by
    intro i; fin_cases i
    · exact hr
    · exact hb
    · exact ht
  have p := expresses_reach φ (some (0 : Fin 3)) (some 1) (some 2) none
  exact p.sep m hr v hv

theorem slice_mem (m : ModelsZF M) (hr : R ∈ M) (hg : G ∈ M) (ht : t ∈ M) :
    R.sep (fun x => pair t x ∈ G) ∈ M := by
  let v : Fin 2 → Z := ![t,G]
  have hv : InModel M v := by
    intro i; fin_cases i
    · exact ht
    · exact hg
  exact (Expressible.link (some (0 : Fin 2)) none (some 1)).sep m hr v hv

end
end UniversalDet.Limit
