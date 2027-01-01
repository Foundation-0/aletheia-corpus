import Erdos1183.CleanRound

/-!
A reached failure on one independent current replica carries every
necessary earlier guard. No extension of this particular assignment
at the current or any later gate is assumed.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {s J i t h : ℕ} {κ : ℕ → ℕ → Type*}
  {p : Epoch s κ} {z : Word s} {R : ℝ}

theorem Epoch.scope [DecidableEq (κ t h)] :
    (p.compiled J i R z t h).scope = univ.image (p.key t h) := by
  unfold compiled opening continuation
  dsimp only
  split_ifs <;> rfl

theorem Epoch.Failed.level (hf : p.Failed J i R z t h) (hi : 0 < i) (ht : i < t) :
    group i ≤ h ∧ h ≤ group i+1 := by
  let d := t-(i+1)
  have he : t = i+(d+1) := by unfold d; omega
  rw [he] at hf
  rw [← hf.later.1]
  exact ⟨(p.incoming_levels hi J _ R).1,p.incoming_bound _ _ _ _⟩

namespace Round
variable {α τ : Type*} [Fintype α] [Fintype τ] [∀ u v, Fintype (κ u v)]
  {r : Round α τ κ} {P S : List Slot} {g : Slot} {ν : Law α}
  {μ : Law r.Space} {x : r.Space} {j : τ}

omit [Fintype α] [Fintype τ] [∀ u v, Fintype (κ u v)] in
theorem prefix_order (he : r.slots = P ++ g::S) : P.Pairwise Before := by
  have ho : r.slots.Pairwise Before := program_order _ _
  rw [he] at ho
  exact (List.pairwise_append.mp ho).1

omit [Fintype α] [Fintype τ] [∀ u v, Fintype (κ u v)] in
theorem in_prefix (he : r.slots = P ++ g::S) {a : Slot}
    (ha : a ∈ r.slots) (hb : Before a g) : a ∈ P := by
  have ho : r.slots.Pairwise Before := program_order _ _
  rw [he] at ha ho
  rcases List.mem_append.mp ha with ha|ha
  · exact ha
  rcases List.mem_cons.mp ha with he|ha
  · exact False.elim (hb.ne he)
  have hh := (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 _ ha
  exact False.elim (Before.refl_false _ (hh.trans hb))

omit [Fintype α] [Fintype τ] [∀ u v, Fintype (κ u v)] in
theorem position (he : r.slots = P ++ g::S) :
    g ∈ r.table ∧ r.start ≤ g.1 ∧ g.1 < r.start+r.count ∧ g.2 ≤ group g.1 := by
  have hm : g ∈ r.slots := by simp [he]
  exact ⟨List.mem_toFinset.mpr hm,mem_program.mp hm⟩

theorem reached.preserve (hr : r.reached ν P μ) (he : r.slots = P ++ g::S)
    (hx : 0 < μ.mass x) (v : Column κ g)
    (hf : r.fit) (ha : r.admitted ν) (hi : (r.row j).height < g.1) :
    (r.row j).held r.start r.rates g.1 (record g x v) := by
  obtain ⟨hm,hs⟩ := hr.tests (prefix_order he) hx
  have hg := position he
  refine (hf j).progress rfl hg.2.1 hg.2.2.1.le hi (ha _ hm j) ?_
  intro b hb ht
  have ho : Before b g := Or.inl ht
  rw [(r.row j).stable (Or.inr ho),preserved ho.ne.symm]
  exact hs b (in_prefix he hb ho) j

theorem reached.failure {v : Column κ g} {k : κ g.1 g.2}
    (hr : r.reached ν P μ) (he : r.slots = P ++ g::S) (hx : 0 < μ.mass x)
    (hf : r.fit) (ha : r.admitted ν)
    (hv : v ∈ (((r.code ν).test g j x).atKey k).bad) :
    let a := r.row j
    let p := a.seen r.start (record g x v)
    r.raw.keep {z | 0 < ν.mass z} g j ∧ k ∈ univ.image (a.key x.1 g.1 g.2) ∧
      a.height ≤ g.1 ∧ (a.height < g.1 → group a.height ≤ g.2 ∧ g.2 ≤ group a.height+1) ∧
      p.Failed a.birth a.height (r.rates a.height) (a.target x.1) g.1 g.2 ∧
      (a.height < g.1 → (p.origin a.birth a.height (r.rates a.height)).guarded
        (a.target x.1) (group a.height+1)) := by
  have hg := position he
  have hh := Track.recorded_failure (r := r.row j) (A := r.rates)
    (v := v) (x := x) hg.1 hg.2.1 hv.2.2
  refine ⟨hv.2.1,?_,hh.starts,hh.level (hf j).scale.large.1,hh,?_⟩
  · have hk : k ∈ ((r.row j).trial r.start r.rates g x).scope := hv.1
    rw [Track.trial,Epoch.scope] at hk
    exact hk
  · intro hi
    exact (hr.preserve he hx v hf ha hi).guards

end Round
end
end Erdos1183.Near.Schedule
