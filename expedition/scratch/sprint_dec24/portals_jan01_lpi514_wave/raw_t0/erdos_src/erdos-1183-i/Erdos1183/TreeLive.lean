import Erdos1183.TreePaid
import Erdos1183.TreeWindow

/-! Actual translated windows, live nodes, and the deterministic
rule covering exactly the light-carry children. -/

namespace Erdos1183.Tree.Dyadic
open Finset Terminal
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {w : ℕ → Bool} {color : Bool} {P : Node α} {wt : α → ℕ}
    {n x y B N o k : ℕ} {T : Tile}

def interval (x n : ℕ) := (range n).image (x+·)

def colour (w : ℕ → Bool) (color : Bool) (x n : ℕ) :=
  (interval x n).filter fun y => w y = color

theorem colour_sub (w : ℕ → Bool) (color : Bool) (x n : ℕ) :
    colour w color x n ⊆ interval x n := filter_subset _ _

theorem interval_card (x n : ℕ) : (interval x n).card = n := by
  rw [interval,card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),card_range]

theorem diameter (x n : ℕ) : ∀ i ∈ interval x n, ∀ j ∈ interval x n, i ≤ j+n := by
  intro i hi j hj
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  have := mem_range.mp hu
  omega

theorem hit (h : P.Feasible wt w color N) (I : Finset ↥P.active) (hi : IsIdeal I) :
    P.base + weight (P.subwt wt) I ∈ colour w color P.base (P.length wt) := by
  have hwt : weight wt (extend I) = weight (P.subwt wt) I := extend_weight wt _
  have he := (h ∅ (trace_empty _) _ (extend_ideal hi)).2
  rw [Node.start,hwt,show weight wt ∅ = 0 by simp [weight],Nat.add_zero] at he
  have hu := weight_mono wt (extend_sub I)
  rw [hwt] at hu
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hu),rfl⟩,he⟩

namespace Profile
variable {F : Profile B}

def Light (F : Profile B) (P : Node α) (wt : α → ℕ) : Prop :=
  P.copies ≤ 2^(F.cutoff (P.length wt))

def cover (F : Profile B) (P : Node α) (wt : α → ℕ) (_ _ : ℕ) (T : Tile) :=
  F.Light (P.child wt T) wt

structure Live (F : Profile B) (P : Node α) (wt : α → ℕ) (w : ℕ → Bool)
    (color : Bool) (N : ℕ) where
  large : F.Large (P.length wt)
  light : F.Light P wt
  feasible : P.Feasible wt w color N
  pos : ∀ x, 0 < wt x
  g : Local (colour w color P.base (P.length wt)) (Nat.log 2 (P.length wt))
  suitable : F.Suitable g
  tests : F.Tests (P.length wt) (colour w color P.base (P.length wt))

namespace Live
variable (h : F.Live P wt w color N)

noncomputable def site : Site P wt where
  q := h.large.params
  sites := colour w color P.base (P.length wt)
  win := Profile.window h.large h.suitable h.tests
  pos := h.pos
  hit := hit h.feasible
  carry := h.light.trans (two_mono h.large.cut_small)
  J := (extension_exists _).some

theorem count (ht : T ∈ h.site.proposed.chosen o k) (hp : P.Separated) :
    (P.child wt T).copies ^ F.c ≤ (P.child wt T).length wt :=
  h.site.proposed_copies hp ht


theorem contracts (ht : T ∈ h.site.proposed.chosen o k) :
    (P.child wt T).length wt ^ 16 ≤ P.length wt := by
  have hh := h.site.proposed_length ht
  refine (Nat.pow_le_pow_left hh.2 _).trans ?_
  rw [← pow_mul]
  exact power_low (Nat.zero_lt_succ _) (by have := h.site.q.scales.powers;omega)

theorem cutoff (ht : T ∈ h.site.proposed.chosen o k) :
    F.cutoff ((P.child wt T).length wt) < h.site.win.hcut := by
  have hb : 0 < B := h.suitable.ratio ▸ h.g.pos
  have h₀ : (P.child wt T).length wt ≤ P.length wt :=
    (Nat.le_self_pow (by decide : (16:ℕ) ≠ 0) _).trans (h.contracts ht)
  have hh := h.large.cut_low hb (Nat.log_mono_right h₀)
  change F.cutoff _ < threshold h.g.B F.R _
  rwa [h.suitable.ratio]

theorem anti_small {X : Finset α} (ha : Anti X) : 2^X.card ≤ (traces X).card := by
  rw [← card_powerset]
  apply card_le_card
  intro Y hy
  have hs := mem_powerset.mp hy
  exact mem_traces.mpr ⟨hs,fun _ _ hx hy hxy => (ha hx (hs hy) hxy).symm ▸ hy⟩

theorem no_large (hp : P.Separated) (ht : T ∈ h.site.proposed.chosen o k)
    (hl : F.Light (P.child wt T) wt)
    {X : Finset ↥P.active} (hx : X ⊆ T.fixedPart ↥P.active) (ha : Anti X) :
    X.card < h.site.win.hcut := by
  have hsize : 2^X.card ≤ (P.child wt T).copies := by
    rw [hp.child_copies]
    exact ((anti_small ha).trans (trace_card_mono hx)).trans
      (Nat.le_mul_of_pos_left _ P.copies_pos)
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hsize.trans hl)).trans_lt (h.cutoff ht)

end Live
end Profile
end Erdos1183.Tree.Dyadic

