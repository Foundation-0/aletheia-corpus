import Erdos1183.WorldCorridor

/-! Pick any one hit time and prefix at each site. The remaining
supermask charge is a single event in the old process. -/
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

theorem all_paths [Fintype ι] [DecidableEq ι] (b : Bank ι) (q : ℕ → Finset ι)
    (hs : Separate H q) :
    b.law.P {f | ∀ x ∈ H, f ∈ passes (q x)} =
      ∏ x ∈ H, ∏ v ∈ q x, (b v).1 := by
  rw [Law.P,← show (fun f => ∏ x ∈ H, ind (passes (q x)) f) = _ from
    funext (ind_all H (fun x => passes (q x)))]
  have he := factors b.trial (f := fun x => ind (passes (q x)))
    (fun x _ => readInd (reads_passes (q x))) hs
  exact he.trans (prod_congr rfl (fun _ _ => b.passes_price _))

variable [Fintype ι] [DecidableEq ι] (hd : p.Decoded P S A B D U U r a b read)
    (hv : p.Valid P S A B D U U)
    (hs : H ⊆ S) (hu : Set.InjOn (P.refined i) ↑H)
    (sel lev : ℕ → ℕ) (ht : ∀ x ∈ H, B ≤ sel x ∧ sel x < U ∧
      16 ≤ sel x ∧ lev x ≤ group (sel x))
include hv hs hu ht

omit [Fintype ι] in
theorem private_paths : Separate H (fun x => path p (sel x) (lev x) x) := by
  intro x hx y hy hn
  apply disjoint_left.mpr
  intro v hxv hyv
  obtain ⟨hb,he,_,hl⟩ := ht x hx
  obtain ⟨hb',he',_,hl'⟩ := ht y hy
  exact hn (hu hx hy ((home hv (hs hx) hb he hl i hxv).symm.trans
    (home hv (hs hy) hb' he' hl' i hyv)))

include hd in
theorem bill (hm : ∀ x ∈ H, 0 ≤ p.cost x (sel x)) :
    b.law.P {f | ∀ x ∈ H, (read f).mask P (sel x) x (lev x) = true} *
        (∏ x ∈ H, p.cost x (sel x)) ≤
      (∏ x ∈ H, density (budget (sel x)) (sel x) (lev x)) *
        ind {y | ∀ x ∈ H, y ∈ p.hit x (sel x)} a := by
  let E := {f | ∀ x ∈ H, (read f).mask P (sel x) x (lev x) = true}
  have he (f) (hf : f ∈ E) (x) (hx : x ∈ H) :=
    ticket hd (hs hx) (ht x hx).1 (ht x hx).2.1 (ht x hx).2.2.2 (hf x hx)
  by_cases hy : ∀ x ∈ H, a ∈ p.hit x (sel x)
  · rw [ind_of_mem (show a ∈ {y | ∀ x ∈ H, y ∈ p.hit x (sel x)} from hy),mul_one]
    have hh := all_paths b _ (private_paths hv hs hu sel lev ht)
    refine (mul_le_mul_of_nonneg_right ((b.law.P_mono (A := E)
      (B := {f | ∀ x ∈ H, f ∈ passes (path p (sel x) (lev x) x)})
      (fun f hf x hx => (he f hf x hx).2)).trans_eq hh) (prod_nonneg hm)).trans ?_
    rw [← prod_mul_distrib]
    apply prod_le_prod₀
    · exact fun x hx => mul_nonneg (prod_nonneg (fun v _ => (b v).2.1)) (hm _ hx)
    intro x hx
    obtain ⟨hb,he,hu,hl⟩ := ht x hx
    exact price hd hv (hs hx) hb he hl hu
  have hz : E = ∅ := Set.eq_empty_of_forall_notMem fun f hf =>
    hy (fun x hx => (he f hf x hx).1)
  change b.law.P E * _ ≤ _
  rw [hz,empty_mass,zero_mul,ind_of_notMem (show a ∉ {y | ∀ x ∈ H, y ∈ p.hit x (sel x)} from hy),
    mul_zero]

end Scan
end World
end
end Erdos1183
