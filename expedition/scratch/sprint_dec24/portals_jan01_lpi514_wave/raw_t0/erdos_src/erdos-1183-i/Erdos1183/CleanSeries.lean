import Erdos1183.CleanSurvive
import Erdos1183.CleanBank

/-!
The fresh portion of a repeated row after its paid sites are removed.
The initiating slot is the original last gate or the promotion trial.
A deterministic seed uses the very same scopes, ignoring its first slot.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

structure Series (s : ℕ) (K ι : Type*) where
  key : Fin s → K
  first : Fin s → ι
  later : Fin s → Finset ι
  stale : Sites s

namespace Series

variable {s m : ℕ} {K ι : Type*} [DecidableEq ι] [DecidableEq K] (a : Series s K ι)

def slots (i : Fin s) := {a.first i} ∪ a.later i

def scope := openSlots a.slots a.stale

def loss (i : Fin s) := someHit (a.later i) (fun k => ask k true)

def seed (req : Option (Word s)) (i : Fin s) : Set (ι → Bool) :=
  match req with
  | none => Set.univ
  | some w => ask (a.first i) (w i)

def saved (req : Option (Word s)) (i : Fin s) := a.seed req i \ a.loss i

structure Valid (p : Bank ι) (rate : ℝ) : Prop where
  double : Double a.key
  project : Projects a.key a.slots
  distinct : ∀ i ∉ a.stale, a.first i ∉ a.later i
  rate_nn : 0 ≤ rate
  private_rate : ∀ i ∉ a.stale, rate ≤ (p (a.first i)).1 ∧ (p (a.first i)).1 ≤ 1/2
  future : ∀ i ∉ a.stale, (∑ k ∈ a.later i, (p k).1) ≤ 1/2

omit [DecidableEq K] [DecidableEq ι] in
theorem reads_seed (req : Option (Word s)) (i : Fin s) :
    Reads (κ := fun _ : ι => Bool) {a.first i} (fun x => x ∈ a.seed req i) := by
  cases req with
  | none => exact fun _ _ _ => rfl
  | some w => exact ask_reads _ _

omit [DecidableEq K] [DecidableEq ι] in
theorem reads_loss (i : Fin s) :
    Reads (κ := fun _ : ι => Bool) (a.later i) (fun x => x ∈ a.loss i) :=
  hit_reads fun _ hk => (ask_reads _ _).mono (singleton_subset_iff.mpr hk)

omit [DecidableEq K] in
theorem open_read {i : Fin s} (hi : i ∉ a.stale) (req : Option (Word s)) (x y : ι → Bool) :
    (renew a.scope x y ∈ a.saved req i) = (y ∈ a.saved req i) :=
  redrawn (readSaved (a.reads_seed req i) (a.reads_loss i))
    (openSlots.mem (slots := a.slots) hi) _ _

variable {a} [Fintype ι] {p : Bank ι} {rate u : ℝ} {I : Sites s} {B : Set (ι → Bool)}

theorem Valid.seed_price (h : a.Valid p rate) (req : Option (Word s))
    {i : Fin s} (hi : i ∉ a.stale) :
    (if req.isSome then rate else (1:ℝ)) ≤ p.law.P (a.seed req i) := by
  cases req with
  | none => simp [seed]
  | some w => exact p.asks_min (h.private_rate i hi).1 (h.private_rate i hi).2 _

theorem Valid.loss_price (h : a.Valid p rate) {i : Fin s} (hi : i ∉ a.stale) :
    p.law.P (a.loss i) ≤ 1/2 :=
  (hit_price p.law (fun k _ => (p.asks k true).le)).trans (h.future i hi)

theorem Valid.bound (h : a.Valid p rate) (req : Option (Word s))
    (hu : u ≤ ((I.card - a.stale.card : ℕ) : ℝ) * ((if req.isSome then rate else 1)/2))
    (hm : (m:ℝ) ≤ u/2)
    (hb : ∀ y ∈ B, (select (I \ a.stale) (a.saved req) y).card ≤ m) :
    p.law.P B ≤ Real.exp (-u/32) := by
  have hr : 0 ≤ (if req.isSome then rate else (1:ℝ))/2 :=
    div_nonneg (by split <;> first | exact h.rate_nn | norm_num) (by norm_num)
  have hc : I.card - a.stale.card ≤ (I \ a.stale).card :=
    Nat.sub_le_iff_le_add.mpr cut_cost
  refine saved_lower p.trial (seed := a.seed req) (loss := a.loss)
    (start := fun i => {a.first i}) (stop := a.later)
    h.double (h.project.groups _) (fun i _ => in_group a.key a.slots i)
    ?_ (fun i _ => a.reads_seed req i) (fun i _ => a.reads_loss i)
    (fun i hi => h.seed_price req (mem_sdiff.mp hi).2)
    (fun i hi => h.loss_price (mem_sdiff.mp hi).2)
    (hu.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hr)) hm hb
  intro i hi
  exact disjoint_singleton_left.mpr (h.distinct i (mem_sdiff.mp hi).2)

theorem Valid.section (h : a.Valid p rate) (req : Option (Word s)) (x : ι → Bool)
    (hu : u ≤ ((I.card - a.stale.card : ℕ) : ℝ) * ((if req.isSome then rate else 1)/2))
    (hm : (m:ℝ) ≤ u/2)
    (hb : ∀ y ∈ sectionAt B a.scope x,
      (select I (a.saved req) (renew a.scope x y)).card ≤ m) :
    p.law.P (sectionAt B a.scope x) ≤ Real.exp (-u/32) := by
  apply h.bound req hu hm
  intro y hy
  refine le_trans (card_le_card ?_) (hb _ hy)
  intro i hi
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  exact mem_filter.mpr ⟨hi,(a.open_read hn req x y).mpr hg⟩



/-- Eligibility can be completely arbitrary. Only nonempty sections of
the bad event need to yield a fixed support and request. -/
theorem Valid.charge (h : a.Valid p rate) {f : (ι → Bool) → ℝ} {old : Finset ι}
    (hf : Reads old f) (hn : ∀ x, 0 ≤ f x) (ha : Avoids a.slots a.stale old)
    (hm : (m:ℝ) ≤ u/2)
    (trigger : ∀ x, 0 < f x → (sectionAt B a.scope x).Nonempty →
      ∃ (I : Sites s) (req : Option (Word s)),
        u ≤ ((I.card - a.stale.card : ℕ) : ℝ) * ((if req.isSome then rate else 1)/2) ∧
        ∀ y ∈ sectionAt B a.scope x, (select I (a.saved req) (renew a.scope x y)).card ≤ m) :
    p.law.E (fun x => f x * ind B x) ≤ Real.exp (-u/32) * p.law.E f := by
  refine slice_flat p.trial hf ha.fresh hn ?_
  intro x hx
  by_cases he : (sectionAt B a.scope x).Nonempty
  · obtain ⟨I,req,hu,hb⟩ := trigger x hx he
    exact h.section req x hu hm hb
  · change p.law.P (sectionAt B a.scope x) ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp he]
    simpa [P,Law.E,ind,cut] using (Real.exp_pos (-u/32)).le

end Series
end
end Erdos1183.Near
