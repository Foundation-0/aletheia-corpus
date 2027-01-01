import Erdos1183.TerminalAnchorDefect
import Erdos1183.TerminalCosts

/-! A bound on the successful rows through any prescribed fair
letter at a single time. -/

namespace Erdos1183.Terminal.Run.Anchor
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open scoped Classical
noncomputable section

variable {P : World} {i d l u N x j t M q K : ℕ} {S A T : Finset ℕ} {v : RunRow}
variable {Ω β : Type*} [Fintype Ω] {μ : Law Ω} {B : Set Ω}
variable {X : Ω → Finset ℕ} {G : ℤ → β}

def quota (i : ℕ) (v : RunRow) :=
  v.step / (2^(v.gaps+1)*2^(budget i/128))

def label (G : ℤ → β) (v : RunRow) (t j : ℕ) :=
  G ((v.base+j+t*v.step:ℕ):ℤ)

def classAt (G : ℤ → β) (v : RunRow) (M : ℕ) (T : Finset ℕ) (t : ℕ) (z : β) :=
  (success T M [v]).filter fun j => label G v t j = z

def noCrowd (G : ℤ → β) (v : RunRow) (M b : ℕ) (T : Finset ℕ) :=
  ∀ t ≤ v.gaps, ∀ z, (classAt G v M T t z).card ≤ b

theorem mem_class {z : β} :
    j ∈ classAt G v M T t z ↔ j ≤ M ∧ v.sites j ⊆ T ∧ label G v t j = z := by
  simp [classAt,and_assoc]

def starts (G : ℤ → β) (v : RunRow) (M : ℕ) (T : Finset ℕ) (t : ℕ) (z : β) :=
  (classAt G v M T t z).image (v.base+·)

theorem starts_card (G : ℤ → β) (v : RunRow) (M : ℕ) (T : Finset ℕ) (t : ℕ) (z : β) :
    (starts G v M T t z).card = (classAt G v M T t z).card :=
  card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)

theorem starts_visible {z : β} (hx : x ∈ starts G v M T t z) :
    ∀ r < v.gaps+1, x+r*v.step ∈ T := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact row_values (mem_class.mp hj).2.1

theorem starts_winner (ha : T ⊆ A) (G : ℤ → β) (v : RunRow) (M t : ℕ) (z : β) :
    starts G v M T t z ⊆ winner (starts G v M A t z) (v.gaps+1) v.step T := by
  intro x hx
  refine mem_filter.mpr ⟨?_,starts_visible hx⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨hm,hv,he⟩ := mem_class.mp hj
  exact mem_image_of_mem _ (mem_class.mpr ⟨hm,hv.trans ha,he⟩)

theorem Field.fixed (h : Field P S A N l u) (s : Step P N l u i v.step)
    (hm : M ≤ v.step) (t : ℕ) (z) :
    FixedAt P i v.step t (starts (fair P l) v M A t z) := by
  have hi := h.active.trans_le s.lo
  refine ⟨hi,(border_gt (Nat.zero_lt_of_lt hi)).trans_le ((border_mono s.hi).trans h.top),
    s.band,?_,?_⟩
  · intro x hx y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    have := (mem_class.mp hj).1
    omega
  intro x hx y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
  exact h.refines s _ _ ((mem_class.mp hj).2.2.trans (mem_class.mp hk).2.2.symm)

theorem le_quota {y : ℕ} (hc : Cheap i v.step (v.gaps+1) y) : y ≤ quota i v := by
  unfold quota
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [← mul_assoc]
  exact hc

theorem Field.label_price (h : Field P S A N l u) (s : Step P N l u i v.step)
    (hm : M ≤ v.step) (hp : Ready P i K) (hQ : AnchorQuote μ B X P S A i q K)
    (hq : q ≤ 2^(4*i)) (ha : ∀ ω ∈ B, X ω ⊆ A) (hg : ∀ ω ∈ B, Guarded P S (X ω) l u)
    (ht : t ≤ v.gaps) (z) :
    Costs μ B q 1 (fun ω => (classAt (fair P l) v M (X ω) t z).card ≤ quota i v) := by
  let F (ω : Ω) := (classAt (fair P l) v M (X ω) t z).card ≤ quota i v
  by_cases hf : ∀ ω ∈ B, F ω
  · exact no_cost hf
  push Not at hf
  obtain ⟨ω,hω,hw⟩ := hf
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (lt_of_not_ge hw))
  have hx := (mem_class.mp hj).2.1
  have hr := h.length_lt s (hg _ hω) (ha _ hω) (Nat.succ_pos _) (row_values hx)
  have hv := h.fixed s hm t z
  have hl : v.gaps+1 ≤ pad i := hr.le.trans hv.sized.late
  unfold Costs
  rw [Nat.cast_one]
  refine hv.paid_price hp hQ hr.le hq (Nat.lt_succ_of_le ht) ?_ (fun _ hy => starts_visible hy) ?_
  · intro y hy
    have hy' := starts_visible hy 0 (Nat.succ_pos _)
    simp only [zero_mul,add_zero] at hy'
    exact h.fits s hy' (Nat.succ_pos _) hl
  rintro ω ⟨hω,he⟩
  refine ⟨hω,fun hw => he ?_⟩
  change (classAt (fair P l) v M (X ω) t z).card ≤ _
  rw [← starts_card]
  exact (card_le_card (starts_winner (ha ω hω) _ _ _ _ _)).trans (le_quota hw)

theorem Field.crowd_price (h : Field P S A N l u) (s : Step P N l u i v.step)
    (hm : M ≤ v.step) (hp : Ready P i K) (hQ : AnchorQuote μ B X P S A i q K)
    (hq : q ≤ 2^(4*i)) (ha : ∀ ω ∈ B, X ω ⊆ A) (hg : ∀ ω ∈ B, Guarded P S (X ω) l u) :
    Costs μ B q ((v.gaps+1)*A.card) (fun ω => noCrowd (fair P l) v M (quota i v) (X ω)) := by
  let T := range (v.gaps+1) ×ˢ A
  let f (p : ℕ × ℕ) (ω : Ω) :=
    (classAt (fair P l) v M (X ω) p.1 (fair P l p.2)).card ≤ quota i v
  have hcost := Costs.all T f (fun p hp' => h.label_price s hm hp hQ hq ha hg
    (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hp').1)) (fair P l p.2))
  rw [show T.card*1 = (v.gaps+1)*A.card by simp [T]] at hcost
  apply hcost.imply
  intro ω hω he t ht z
  by_contra! hc
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
  obtain ⟨_,hx,hz⟩ := mem_class.mp hj
  apply hc.not_ge
  rw [← hz]
  exact he (t,v.base+j+t*v.step) (mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht),
    ha ω hω (row_values hx t (Nat.lt_succ_of_le ht))⟩)

end
end Erdos1183.Terminal.Run.Anchor
