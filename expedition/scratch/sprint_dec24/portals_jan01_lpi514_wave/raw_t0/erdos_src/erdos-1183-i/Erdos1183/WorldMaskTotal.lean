import Erdos1183.WorldManifest
import Erdos1183.WorldModel

/-! Selection can precede the integration of the earlier history.
The factor two from the reserved process is paid once per site. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {α : Type} [Fintype α] {R : α → Record} {μ ν : Law α} {c d : ℝ}
variable {e p : ℕ}
namespace Scan
variable {ι Y Ξ : Type*} {H I : Finset ℕ} {g u x y : ℕ}
    {v : ι} {a : Y} {p : Pins ι Y} {r : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {w : ℕ → Bool}

theorem distinct (h : Set.InjOn (P.refined i) ↑H) : Set.InjOn P.baseName ↑H :=
  fun _ hx _ hy he => h hx hy (Layout.w_plus he _ _)

variable [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]
    (q : Presentation P S A B D U U R Ξ Y ι) 
    (hs : H ⊆ S) (hu : Set.InjOn (P.refined i) ↑H)
variable (sel lev : ℕ → ℕ) (ht : ∀ x ∈ H, B ≤ sel x ∧ sel x < U ∧
      16 ≤ sel x ∧ lev x ≤ group (sel x))
include hs hu ht

theorem inner (ξ : Ξ) :
    (q.source.old ξ).E (fun a => (q.source.bank ξ a).law.P
      {f | ∀ x ∈ H, (R (q.source.decode ξ a f)).mask P (sel x) x (lev x) = true}) ≤
      ∏ x ∈ H, 2 * density (budget (sel x)) (sel x) (lev x) := by
  let C := ∏ x ∈ H, q.pins.cost x (sel x)
  let D₀ := ∏ x ∈ H, density (budget (sel x)) (sel x) (lev x)
  have hd : 0 ≤ D₀ := prod_nonneg fun _ _ => all_density_nn (Nat.cast_nonneg _) _ _
  have hr := q.reserved ξ
  have hc : 0 < C := prod_pos fun _ _ => hr.pos _ _
  have hl := hr.selected H hs (distinct hu) sel (fun x hx => ⟨(ht x hx).1,(ht x hx).2.1⟩)
  let E := {a | ∀ x ∈ H, a ∈ q.pins.hit x (sel x)}
  apply le_of_mul_le_mul_left _ hc
  rw [← Law.E_mul]
  refine le_trans (b := D₀ * (q.source.old ξ).P E) ?_
    ((mul_le_mul_of_nonneg_left hl hd).trans_eq ?_)
  · rw [Law.P,← Law.E_mul]
    apply Law.E_mono
    intro a
    rw [mul_comm C]
    exact bill (q.decoded ξ a) q.valid hs hu sel lev ht (fun _ _ => (hr.pos _ _).le)
  change D₀ * _ = C * _
  rw [prod_mul_distrib,prod_mul_distrib]
  change D₀ * (_ * C) = C * (_ * D₀)
  ring

theorem outer :
    q.source.law.P {a | ∀ x ∈ H, (R a).mask P (sel x) x (lev x) = true} ≤
      ∏ x ∈ H, 2 * density (budget (sel x)) (sel x) (lev x) := by
  rw [Law.P,source_E]
  refine le_trans ?_ (q.source.outside.E_const _).le
  apply Law.E_mono
  intro ξ
  have he := inner q hs hu sel lev ht ξ
  refine le_trans ?_ he
  apply Law.E_mono
  intro y
  apply Law.E_mono
  intro f
  simp only [ind,cut,Set.mem_setOf_eq,le_refl]

end Scan
end World
end
end Erdos1183
