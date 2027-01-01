import Erdos1183.WorldMasked

/-!
At a physical gate path both the bit test and the nominal product
are exact. This permits pricing an absence as well as a hit.
-/
namespace Erdos1183.World.Scan
open Finset Law Near Near.Schedule Growth Growth.Time Word
open scoped Classical
noncomputable section

variable {P : World} {S H K : Finset ℕ} {A B D U i J g x y u l k : ℕ}
    {Y ι : Type*} {p : Pins ι Y} {r : Record} {a : Y} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool} {v : ι} {w : ℕ → Bool}

variable [DecidableEq ι] (hd : p.Decoded P S A B D U U r a b read)
    (hv : p.Valid P S A B D U U)
    (hx : x ∈ S) (hi : B ≤ u) (ht : u < U) (hl : l ≤ group u)
include hd hx hi ht hl

theorem exact_ticket :
    (read f).mask P u x l = true ↔ a ∈ p.hit x u ∧ f ∈ passes (path p u l x) := by
  refine ⟨ticket hd hx hi ht hl,?_⟩
  rintro ⟨ha,hf⟩
  have hc : (read f).super (epoch P.B u) x = true := by
    rw [hd.cover f _ hi ht _ hx,Pins.admits,decide_eq_true_eq]
    exact ⟨ha,fun v hv => hf v (mem_union_left _ hv)⟩
  have hk (k) (h : k ≤ l) : (read f).trial u k x = true := by
    rw [hd.trial f _ hi ht _ (h.trans hl) _ hx]
    exact hf _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le h))))
  clear hl hf
  induction l with
  | zero => rw [Record.mask,hc,hk _ le_rfl,Bool.true_and]
  | succ l ih =>
    rw [Record.mask,ih (fun _ h => hk _ (Nat.le_succ_of_le h)),hk _ le_rfl,Bool.true_and]

include hv

theorem exact_price (hu : 16 ≤ u) :
    (∏ v ∈ path p u l x, (b v).1) * p.cost x u = density (budget u) u l := by
  have hin : Set.InjOn (fun k => p.trial u k x) ↑(range (l+1)) := by
    intro k hk j hj he
    have ha := (hv.trials.tag u hi ht k ((Nat.le_of_lt_succ (mem_range.mp hk)).trans hl) x hx).1
    change p.trial u k x = p.trial u j x at he
    rw [he,(hv.trials.tag u hi ht j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hl) x hx).1] at ha
    exact (Field.trial.inj ha).2.symm
  have hh : (∏ v ∈ gates p u l x, (b v).1) = density (budget u) u l / Zrate (epoch P.B u) := by
    rw [gates,prod_image hin,← gate_product hu hl]
    exact prod_congr rfl fun k hk => hd.rate _ hi ht _ ((Nat.le_of_lt_succ
      (mem_range.mp hk)).trans hl) _ hx
  rw [path,prod_union (apart hv hx hi ht hl),hh,mul_right_comm,hd.price u hi ht x hx]
  exact mul_div_cancel₀ _ (Zrate_pos _).ne'

end
end Erdos1183.World.Scan
