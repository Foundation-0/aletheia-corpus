import Erdos1183.CleanZFrame

/-!
A full list uses one prior source. Every independent-mask surrogate
can be integrated at its own occurrence, including repeated rows.
-/
namespace Erdos1183.Near.Opening.Grid
open Finset Law Schedule
open scoped Classical
noncomputable section

variable {Ω W M ι τ A : Type*} {κ : ι → Type*} {J : ℕ}
  [∀ i, Fintype (κ i)] [DecidableEq M] [DecidableEq W]
  {v : Grid Ω τ W M ι κ J} {k : W} {h l : List τ} {j : τ}

def bill (v : Grid Ω τ W M ι κ J) (l : List τ) (x : Ω) :=
  (l.map (fun j => (v.gate j).quoteAt x)).prod

omit [DecidableEq M] [DecidableEq W] in
theorem bill_cons (j : τ) (l : List τ) (x : Ω) :
    v.bill (j::l) x = v.bill l x * (v.gate j).quoteAt x := by
  rw [bill,bill,List.map_cons,List.prod_cons,mul_comm]

omit [DecidableEq M] [DecidableEq W] in
theorem bill_nn (l : List τ) (x : Ω) : 0 ≤ v.bill l x := by
  induction l with
  | nil => exact zero_le_one
  | cons j l ih => rw [bill_cons]; exact mul_nonneg ih ((v.gate j).quote_nn x)

namespace Frame

variable {p : Bank A} {decode : (A → Bool) → Ω} (a : v.Frame h p decode)
  [DecidableEq A]

omit [DecidableEq M] [DecidableEq W] in
theorem sees (hh : ∀ j ∈ l, j ∈ h) : Reads (a.prior l) (v.bill l ∘ decode) := by
  induction l with
  | nil => exact fun _ _ _ => rfl
  | cons j l ih =>
    have hi := ih fun m hm => hh _ (List.mem_cons_of_mem _ hm)
    have hj := (a.reads j (hh _ List.mem_cons_self)).comp
      (fun z => quoteZ (rate J) (v.gate j).part (v.gate j).bound (v.gate j).loss z.1 z.2)
    intro x y he
    simp only [Function.comp_apply,bill_cons]
    exact hi.mul hj x y he

variable [Fintype A]

include a

theorem step (ho : Occurs h l j) (ha : v.active k j) :
    p.law.E (v.bill (j::l) ∘ decode) ≤ v.price k l j * p.law.E (v.bill l ∘ decode) := by
  have hs : ∀ m ∈ l, m ∈ h := by
    obtain ⟨L,rfl⟩ := ho
    exact fun _ hm => List.mem_append_right _ (List.mem_cons_of_mem _ hm)
  have hr := a.sees hs
  have hn : ∀ x, 0 ≤ (v.bill l ∘ decode) x := fun x => bill_nn _ _
  unfold active at ha
  rw [price,ite_eq_left ha]
  by_cases hf : v.fresh l j
  · rw [ite_eq_left hf]
    obtain ⟨he,hp⟩ := a.separate ho
    have hh := (a.valid ho hf).quote_price (v.gate j).positive le_rfl hr hn hp
      (a.base_reads _ ho.member) (a.target _ ho.member) he
      (rate J) (v.gate j).double (v.gate j).enough (v.gate j).loss
    refine le_trans (le_of_eq ?_) hh
    apply p.law.E_congr
    intro x
    simp only [Function.comp_apply,bill_cons,Gate.quoteAt,a.word _ ho.member]
    rfl
  rw [ite_eq_right hf,← Law.E_mul]
  apply p.law.E_mono
  intro x
  rw [Function.comp_apply,bill_cons,mul_comm]
  exact mul_le_mul_of_nonneg_right ((v.gate j).fallback _) (bill_nn _ _)

theorem paid (hh : v.present k h) : p.law.E (v.bill h ∘ decode) ≤ ledger (v.price k) h := by
  have aux : ∀ l : List τ, (∃ r, h = r ++ l) → p.law.E (v.bill l ∘ decode) ≤ ledger (v.price k) l := by
    intro l
    induction l with
    | nil => intro _; exact (p.law.E_const 1).le
    | cons j l ih =>
       intro h₁
       have ho : Occurs h l j := h₁
       rw [ledger]
       refine (a.step ho (hh _ ho.member)).trans
          (mul_le_mul_of_nonneg_left (ih ?_) (v.price_nn _ _ _))
       obtain ⟨r,hr⟩ := h₁
       exact ⟨r++[j],by simpa using hr⟩
  exact aux _ ⟨[],rfl⟩
end Frame
end
end Erdos1183.Near.Opening.Grid
