import Erdos1183.CleanLidMany
import Erdos1183.WorldModel

/-!
A joint epoch and physical site query with variable epochs.
The old price is paid once per site and the comparison is billed
only on the specified sites.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S H : Finset ℕ} {A B D U V : ℕ}
    {Y ι Ξ Ω : Type} [Fintype Y] [Fintype ι] [DecidableEq ι] [Fintype Ξ] [Fintype Ω]
    {R : Ω → Record} {μ : Law Ω} {c : ℝ}
    (q : Presentation P S A B D U V R Ξ Y ι)
    (hs : H ⊆ S) (sel : ℕ → ℕ)
    (ht : ∀ x ∈ H, B ≤ sel x ∧ sel x < V)
    (he : ∀ x ∈ H, epoch P.B (sel x) = sel x)
    (hu : Set.InjOn (fun x => (epoch P.B (sel x),P.phase.name (sel x) 0 x)) ↑H)
include hs ht he hu

omit [Fintype Ω] in
theorem chosen_masks (ξ : Ξ) :
    (q.source.old ξ).E (fun y => (q.source.bank ξ y).law.P
      {f | ∀ x ∈ H, (R (q.source.decode ξ y f)).super (sel x) x = true}) ≤
        ∏ x ∈ H, 2 * Zrate (sel x) := by
  let C := ∏ x ∈ H, q.pins.cost x (sel x)
  let D₀ := ∏ x ∈ H, Zrate (sel x)
  have hd : 0 ≤ D₀ := prod_nonneg fun _ _ => (Zrate_pos _).le
  have hr := q.reserved ξ
  have hc : 0 < C := prod_pos fun _ _ => hr.pos _ _
  have hl := hr.precise H hs sel ht hu
  refine le_of_mul_le_mul_left ?_ hc
  rw [← Law.E_mul]
  refine le_trans (b := D₀ * (q.source.old ξ).P {y | ∀ x ∈ H, y ∈ q.pins.hit x (sel x)}) ?_
    ((mul_le_mul_of_nonneg_left hl hd).trans_eq ?_)
  · rw [Law.P,← Law.E_mul]
    apply Law.E_mono
    intro y
    rw [mul_comm C]
    exact (many_bill q.valid hs sel ht he hu (q.decoded ξ y)).le
  rw [prod_mul_distrib,prod_mul_distrib]
  change D₀ * (_ * C) = C * (_ * D₀)
  ring

theorem source_masks :
    q.source.law.P {z | ∀ x ∈ H, (R z).super (sel x) x = true} ≤
      ∏ x ∈ H, 2 * Zrate (sel x) := by
  rw [Law.P,source_E]
  refine le_trans ?_ (q.source.outside.E_const _).le
  apply E_mono
  intro ξ
  refine le_trans ?_ (chosen_masks q hs sel ht he hu ξ)
  apply E_mono
  intro y
  apply E_mono
  intro f
  simp only [ind,cut,Set.mem_ofPred_eq,le_refl]

theorem model_masks (m : P.Model S A B D U V R μ c) :
    μ.P {z | ∀ x ∈ H, (R z).super (sel x) x = true} ≤
      ∏ x ∈ H, Real.exp c * 2 * Zrate (sel x) := by
  let E := {z | ∀ x ∈ H, (R z).super (sel x) x = true}
  have hv : Sees (fun a => Record.view H (R a)) (ind E) := by
    intro a b hh
    have hk (x) (hx : x ∈ H) := Record.Same.cover (Record.view_iff.mp hh x hx) (sel x)
    have he : a ∈ E ↔ b ∈ E := by
      exact ⟨fun h x hx => (hk x hx).symm.trans (h x hx),
        fun h x hx => (hk x hx).trans (h x hx)⟩
    simp only [ind,cut,he]
  have hm := m.against.sites hs _ hv (ind_nn _)
  rw [cut_univ] at hm
  refine hm.trans ((mul_le_mul_of_nonneg_left
    (source_masks m.display hs sel ht he hu) (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_comm c,Real.exp_nat_mul,← prod_const]
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => (mul_assoc ..).symm

end
end Erdos1183.World.Lid
