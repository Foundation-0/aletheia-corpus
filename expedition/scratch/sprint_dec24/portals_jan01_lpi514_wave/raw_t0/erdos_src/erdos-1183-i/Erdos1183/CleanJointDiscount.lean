import Erdos1183.CleanJointOdds

/-!
All eligibility factors at complementary sites use disjoint paths
in the fresh bank. In the retained law they query a single epoch
on distinct exact-site keys.
-/
namespace Erdos1183.World.Scan
open Finset Law Near Near.Schedule Growth Growth.Time Word
open scoped Classical
noncomputable section

variable {P : World} {S H K : Finset ℕ} {A B D U i J g x y u l k : ℕ}
    {Y ι : Type*} {p : Pins ι Y} {r : Record} {a : Y} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool} {v : ι} {w : ℕ → Bool}

namespace Combined
variable (h : Combined P S H K A B D U i J g)
include h

theorem separate [DecidableEq ι] (hv : p.Valid P S A B D U U) :
    Separate (H \ K) (path p J (group J-1)) := by
  intro x hx y hy hn
  apply disjoint_left.mpr
  intro v hxv hyv
  have hx' := (mem_sdiff.mp hx).1
  have hy' := (mem_sdiff.mp hy).1
  exact hn (h.labels hx' hy'
    ((h.home_label hv hx' (Nat.sub_le _ _) hxv).symm.trans
      (h.home_label hv hy' (Nat.sub_le _ _) hyv)))

theorem conditional [Fintype ι] [DecidableEq ι] (hd : p.Decoded P S A B D U U r a b read)
    (hv : p.Valid P S A B D U U) (hp : ∀ x, 0 < p.cost x J) :
    b.law.P {f | ∀ x ∈ H, (read f).shift P g U x = w x} ≤
      (1/2:ℝ)^K.card * ∏ x ∈ H \ K,
        (1 - finalRate (budget J) J / p.cost x J * ind (p.hit x J) a) := by
  refine (h.sample hd hv).trans_eq ?_
  have hr (x) (hx : x ∈ H \ K) := h.earlier_reads hd (mem_sdiff.mp hx).1
  rw [Bank.law,factors _ hr (h.separate hv)]
  exact congrArg ((1/2:ℝ)^K.card * ·)
    (prod_congr rfl fun x hx => h.factor hd hv (mem_sdiff.mp hx).1 (hp x))

variable {Ω Ξ : Type*} {R : Ω → Record} [Fintype Ω] [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]

theorem source (q : Presentation P S A B D U U R Ξ Y ι) :
    q.source.law.P {z | ∀ x ∈ H, (R z).shift P g U x = w x} ≤
      (1/2:ℝ)^K.card * Real.exp (-(finalRate (budget J) J / 2) * (H.card-K.card:ℕ)) := by
  rw [Law.P,source_E]
  refine le_trans ?_ (q.source.outside.E_const _).le
  apply E_mono
  intro ξ
  have hs : H \ K ⊆ S := sdiff_subset.trans h.legal
  have hu : Set.InjOn (P.phase.name J 0) ↑(H \ K) :=
    fun _ hx _ hy he => h.labels (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 (P.phase.zero.mp he)
  have hp := h.valid_price
  have hz := (q.reserved ξ).rich J h.low h.bound (H \ K) hs hu _ hp.1
    (by rw [h.fixed]; exact hp.2)
  rw [card_sdiff_of_subset h.kept] at hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
  rw [← E_mul]
  apply E_mono
  intro y
  refine le_trans ?_ (h.conditional (w := w) (q.decoded ξ y) q.valid
    (fun x => (q.reserved ξ).pos x J))
  apply E_mono
  intro f
  simp only [ind,cut,Set.mem_ofPred_eq,Function.comp_apply,le_refl]

end Combined

end
end Erdos1183.World.Scan
