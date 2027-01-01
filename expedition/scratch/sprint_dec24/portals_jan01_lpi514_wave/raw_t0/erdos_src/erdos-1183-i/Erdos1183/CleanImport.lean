import Erdos1183.CleanZeroMatch

/-!
Persistence across an epoch boundary. While a row changes supermask
representation, it retains every earlier ordinary table above level
zero. Its old W trial is stored after intersection with admission.
The next epoch can have an arbitrary new set of table addresses.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {J i s t : ℕ} {κ : ℕ → ℕ → Type*} {R : ℝ} {z : Word s}

namespace Epoch

structure Imports (q p : Epoch s κ) (J t : ℕ) : Prop where
  word : p.word = q.word
  all : q.Z = univ
  base : ∀ u, J ≤ u → u < t → ∀ j, q.table u 0 (q.key u 0 j) = true ↔
    j ∈ p.Z ∧ p.table u 0 (p.key u 0 j) = true
  raw : ∀ u, J ≤ u → u < t → ∀ l, 0 < l → l ≤ group u → ∀ j,
    q.table u l (q.key u l j) = p.table u l (p.key u l j)

variable {p q : Epoch s κ} (h : q.Imports p J t)
include h

theorem Imports.visible (ht : 0 < t) : p.Prefix q J (t-1) (group (t-1)) := by
  refine ⟨h.word,?_⟩
  intro u hl hu l _ hv
  have ht' : u < t := by omega
  ext j
  rw [p.through_of_zero,q.through_of_zero,p.base_iff,q.base_iff,h.base _ hl ht',
    h.all]
  simp only [mem_univ,true_and]
  refine and_congr_right fun _ => forall_congr' fun m => forall_congr' fun hm =>
    forall_congr' fun hk => ?_
  rw [h.raw u hl ht' m hm (hk.trans hv)]

theorem Imports.held (v : Scale J i s R) (hp : p.Held J i R z t) :
    q.Held J i R z t := by
  have hi := hp.later
  have ht : 0 < t := by omega
  have he : t-1+1 = t := by omega
  have hz : quota J i s R 0 ≤ q.Z.card := by rw [h.all]; exact v.admitted_all
  rw [← he] at hp ⊢
  exact (h.visible ht).held v (by omega) le_rfl hz hp

theorem Imports.output (ht : 0 < t) (hl : J ≤ t) : p.output J (t-J) = q.output J (t-J) := by
  have hp := h.visible ht
  have he : ∀ u n w, J ≤ u → u+n ≤ t → p.applyEdits u w n = q.applyEdits u w n := by
    intro u n w
    induction n generalizing u w with
    | zero => intros; rfl
    | succ n ih =>
      intro hu hv
      have hw : u ≤ t-1 := by omega
      have hg : group u ≤ group (t-1) := by
        by_cases hz : u = 0
        · subst u; exact group_pos _
        exact group_mono (Nat.pos_of_ne_zero hz) hw
      rw [applyEdits,applyEdits,hp.edit hu hw hg,ih (u+1) _ (by omega) (by omega)]
  unfold Epoch.output
  rw [h.word,he J _ _ le_rfl (by omega)]

end Epoch

namespace Track
variable {α : Type*} {r : Track α κ} {A : ℕ → ℝ} {a : α}
  {p : Epoch r.length κ}

theorem carry (v : Scale r.birth r.height r.length (A r.height))
    (hp : p.Held r.birth r.height (A r.height) (r.target a) J)
    (h : (r.earlier J a).Imports p r.birth J) : r.carried J A a := by
  rw [carried,ite_eq_left hp.later]
  exact h.held v hp

end Track
end
end Erdos1183.Near.Schedule
