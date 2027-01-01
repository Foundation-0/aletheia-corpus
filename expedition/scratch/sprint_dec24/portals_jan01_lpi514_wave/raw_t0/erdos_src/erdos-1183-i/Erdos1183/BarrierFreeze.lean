import Erdos1183.BarrierSlots

/-! Resampling all prefix trials from i onward preserves the
complete incoming value with the final sign prefix. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
namespace Barrier
variable {A B D U V g x y : ℕ} {S' L H I : Finset ℕ}
    {ι Y Ξ : Type*} {v : ι} {a : Y} {p : Pins ι Y} {r s : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {α : Type} [Fintype α] {R : α → Record} {μ : Law α}
    {c d' : ℝ} {w o q : Bool} {z : Cut}
namespace Zone
variable [DecidableEq ι] [Fintype ι]
  (h : Zone P S H A B D U i g)
  (hd : p.Decoded P S A B D U U r a b read)
  (hv : p.Valid P S A B D U U)
  (hx : x ∈ H)

def pool (p : Pins ι Y) (H : Finset ℕ) (i U : ℕ) := H.biUnion (coins p i U)

def still (p : Pins ι Y) (i : ℕ) (f f' : ι → Bool) :=
  ∀ v, (∀ t, i ≤ t → p.field v ≠ .trial t (group i)) → f v = f' v

theorem stable (f f' : ι → Bool) (h : Zone P S H A B D U i g)
    (hv : p.Valid P S A B D U U) :
    still p i (renew (κ := fun _ : ι => Bool) (pool p H i U) f f') f := by
  intro v hv'
  apply renew_outside
  intro he
  obtain ⟨x,hx,hv₀⟩ := mem_biUnion.mp he
  obtain ⟨t,ht,_,he,_⟩ := h.tag hv hx hv₀
  exact hv' t ht he

variable (he : still p i f f')
include h hd hv hx he

omit h hd hv hx he [DecidableEq ι] [Fintype ι] in
theorem across (ha : s.super (epoch P.B t) x = r.super (epoch P.B t) x)
    (hb : ∀ k ≤ l, s.trial t k x = r.trial t k x) : s.mask P t x l = r.mask P t x l := by
  induction l with
  | zero => rw [Record.mask,Record.mask,ha,hb _ le_rfl]
  | succ l ih =>
    rw [Record.mask,Record.mask,ih (fun k hk => hb k (Nat.le_succ_of_le hk)),hb _ le_rfl]

theorem fixed_mask (ht : P.B < t) (ht' : t < U) (hl : l ≤ group t)
    (hh : t < i ∨ l < group i) :
    (read f).mask P t x l = (read f').mask P t x l := by
  apply across
  · apply Pins.cover_eq hd hv (h.site hx) (i := i) _ ht ht'
    intro v hh'
    apply he
    intro j hj hq
    have ha := (mem_filter.mp hh').2
    rw [hq] at ha
    exact ((epoch_le h.high).trans hj).not_gt ha
  intro k hk
  rcases lt_or_ge t B with hb|hb
  · exact hd.old_trial hb
  rw [hd.trial _ _ hb ht' _ (hk.trans hl) _ (h.site hx),
    hd.trial _ _ hb ht' _ (hk.trans hl) _ (h.site hx)]
  apply he
  intro j hj hj'
  rw [(hv.trials.tag _ hb ht' _ (hk.trans hl) _ (h.site hx)).1] at hj'
  obtain ⟨h₀,h₁⟩ := Field.trial.inj hj'
  omega

theorem fixed_pending :
    Scan.pending P i x (read f) = Scan.pending P i x (read f') :=
  fixed_mask h hd hv hx he h.high h.young (Nat.sub_le _ _) (Or.inr
    (Nat.sub_lt (group_pos i) (by decide)))

theorem fixed_old :
    (read f).shift P g i x = (read f').shift P g i x := by
  have hb : (read f).base x = (read f').base x := by
    simpa only [Record.before] using
      congrArg (fun w : Record => w.base x) (hd.before (f := f) (f' := f'))
  refine congrArg₂ Bool.xor (congrArg₂ Bool.xor hb (blend_congr ?_)) (blend_congr ?_)
  · intro j hj
    rcases lt_or_ge j A with ha|ha
    · exact hd.old_sign ha
    have ht := (mem_Ico.mp hj).2.trans_le h.stop
    rw [hd.sign _ _ ha ht _ (h.site hx),hd.sign _ _ ha ht _ (h.site hx)]
    apply he
    intro t _
    rw [(hv.signs.tag _ ha ht _ (h.site hx)).1]
    simp
  intro u hu
  obtain ⟨hl,hr⟩ := mem_Ico.mp hu
  exact fixed_mask h hd hv hx he hl (hr.trans h.young) le_rfl (Or.inl hr)
end Zone
end Barrier
end World
end
end Erdos1183
