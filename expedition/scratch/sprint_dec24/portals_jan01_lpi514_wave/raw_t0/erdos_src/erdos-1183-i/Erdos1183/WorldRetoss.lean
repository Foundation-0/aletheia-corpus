import Erdos1183.WorldCover
import Erdos1183.CleanOldCost

/-! An exact fair-bit test with optional erasures. One factor two
pays for each site where some observed gate permits an erasure. -/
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

variable [Fintype ι] [DecidableEq ι] {K : ℕ → ι}

theorem lottery (hd : Set.InjOn K ↑H) (hf : ∀ x ∈ H, (b (K x)).1 = 1/2)
    (M : ℕ → Prop) (q : ℕ → ℝ) (hq : ∀ x ∈ H, 1 ≤ q x)
    (he : ∀ x ∈ H, M x → 2 ≤ q x)
    {E : Set (ι → Bool)} (ha : ∀ f ∈ E, ∀ x ∈ H, f (K x) = w x ∨ M x) :
    b.law.P E ≤ (1/2:ℝ)^H.card * ∏ x ∈ H, q x := by
  let C := fun x => {f : ι → Bool | f (K x) = w x ∨ M x}
  have hs : Separate H (fun x => {K x}) := by
    intro x hx y hy hn
    exact disjoint_singleton.mpr (fun e => hn (hd hx hy e))
  have hr : ∀ x ∈ H, Reads (κ := fun _ : ι => Bool) {K x} (ind (C x)) := by
    intro x _
    refine readInd ?_
    intro f g h
    change (f (K x) = _ ∨ _) = (g (K x) = _ ∨ _)
    rw [h _ (mem_singleton_self _)]
  refine (b.law.P_mono (B := {f | ∀ x ∈ H, f ∈ C x}) (fun f h => ha f h)).trans ?_
  rw [Law.P,← show (fun f => ∏ x ∈ H, ind (C x) f) = _ from funext (ind_all H C),
    Bank.law,factors _ (f := fun x => ind (C x)) hr hs,
    ← prod_const,← prod_mul_distrib]
  change (∏ x ∈ H, b.law.P (C x)) ≤ _
  apply prod_le_prod₀ (fun _ _ => b.law.P_nn _)
  intro x hx
  by_cases hm : M x
  · exact (b.law.P_le _).trans (by linarith only [he _ hx hm])
  have hu : C x ⊆ ask (K x) (w x) := fun _ h => Or.resolve_right h hm
  refine (b.law.P_mono hu).trans ?_
  rw [b.asks,hf _ hx]
  split <;> linarith only [hq _ hx]

theorem toss (hd : Set.InjOn K ↑H) (hf : ∀ x ∈ H, (b (K x)).1 = 1/2)
    (T : Finset ℕ) (M : ℕ → ℕ → Set (ι → Bool)) {E : Set (ι → Bool)}
    (he : ∀ f, ∃ z : ℕ → Bool, ∀ f' ∈ sectionAt E (H.image K) f, ∀ x ∈ H,
      f' (K x) = z x ∨ ∃ u ∈ T, f ∈ M x u) :
    b.law.P E ≤ (1/2:ℝ)^H.card *
      b.law.E (fun f => ∏ x ∈ H, (1 + ∑ u ∈ T, ind (M x u) f)) := by
  rw [Law.P,Bank.law,resample _ (H.image K),← Law.E_mul]
  apply Law.E_mono
  intro f
  obtain ⟨z,hz⟩ := he f
  refine lottery hd hf _ (fun x => 1 + ∑ u ∈ T, ind (M x u) f)
    (fun _ _ => le_add_of_nonneg_right (sum_nonneg (fun _ _ => ind_nn _ _))) ?_ hz
  rintro x _ ⟨u,hu,hf⟩
  have hl := single_le_sum (f := fun t => ind (M x t) f) (fun _ _ => ind_nn _ _) hu
  rw [ind_of_mem hf] at hl
  linarith only [hl]

end Scan
end World
end
end Erdos1183
