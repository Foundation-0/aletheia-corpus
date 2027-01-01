import Erdos1183.TreeHealthy

/-! Local window tests and the decision to stop. A single bad copy
closes the whole vertex at its own cost. All copies of every unpaid
vertex thus obey the same tests, without conditioning the word law on
any tree choice. -/

namespace Erdos1183.Tree
open Finset Defect Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

variable {α β κ Ω ι : Type} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ}
    {N n x B L : ℕ} {F : Profile B} {e₀ : ℕ → ℕ}
    {w : ℕ → Bool} {b : Bool} {f g : ℕ → ℕ → ℝ} {K : ℝ}

namespace Dyadic.Profile

def Native (F : Profile B) (e₀ : ℕ → ℕ) (n : ℕ) (S : Finset ℕ) :=
  ∃ q : Local S (Nat.log 2 n), F.Suitable q ∧ F.NoTiny n (e₀ n) S

def Charged (F : Profile B) (e₀ : ℕ → ℕ) (N L : ℕ)
    (w : ℕ → Bool) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ n, L ≤ n → ∀ x, x+n ≤ N+1 → ∀ b,
    ∀ (α : Type) [PartialOrder α] [Fintype α] [DecidableEq α] (wt : α → ℕ),
      (∀ i, 0 < wt i) → weight wt univ + 1 = n →
      (∀ I, IsIdeal I → x + weight wt I ∈ colour w b x n) →
      F.Native e₀ n (colour w b x n) ∨ (n:ℝ)^3 * (ideals α).card ≤ f x n

def Covers (F : Profile B) (e₀ : ℕ → ℕ) (N L : ℕ)
    (w : ℕ → Bool) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ n, L ≤ n → ∀ x, x+n ≤ N+1 → ∀ b,
    ∀ (α : Type) [PartialOrder α] [Fintype α] [DecidableEq α] (wt : α → ℕ),
      (∀ i, 0 < wt i) → weight wt univ + 1 = n →
      (∀ I, IsIdeal I → x + weight wt I ∈ colour w b x n) →
      (F.Native e₀ n (colour w b x n) ∧ F.Tests n (colour w b x n)) ∨
      (n:ℝ)^3 * (ideals α).card ≤ f x n

theorem Charged.covers {word : Ω → ℕ → Bool} {ω : Ω}
    (h : F.Charged e₀ N L (word ω) f)
    (hf : ∀ x n, 0 ≤ f x n)
    (hg : ∀ x n, f x n + F.extra e₀ N L (exponent B) word ω x n ≤ g x n) :
    F.Covers e₀ N L (word ω) g := by
  intro n hn x hx b α _ _ _ wt hw he hs
  rcases h n hn x hx b α wt hw he hs with ⟨q,hq,ht⟩ | hp
  · by_cases hl : F.Tests n (colour (word ω) b x n)
    · exact .inl ⟨⟨q,hq,ht⟩,hl⟩
    have hb := q.healthy hw he hs rfl hq.loss
    rw [hq.ratio] at hb
    have hm : ω ∈ F.Fails e₀ N L word b x n := ⟨hn,hx,ht,hl⟩
    right
    refine le_trans ?_ (hg x n)
    refine le_trans ?_ (le_add_of_nonneg_left (hf _ _))
    have hp : (n:ℝ)^3 * (ideals α).card ≤
        penalty n (exponent B) (F.Fails e₀ N L word b x n) ω := by
      rw [penalty,Law.ind_of_mem hm,mul_one,exponent,
        show 1024*B+2+2 = 3+(1024*B+1) by omega,pow_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity)
    refine hp.trans ?_
    cases b with
    | false => exact le_add_of_nonneg_right (penalty_nn _ _ _ _)
    | true => exact le_add_of_nonneg_left (penalty_nn _ _ _ _)
  · exact .inr (hp.trans ((le_add_of_nonneg_right (F.extra_nn _ _ _ _ _ _ _ _)).trans (hg x n)))

end Dyadic.Profile

namespace Node

theorem short_score (hw : ∀ i, 0 < wt i) (hc : P.copies ≤ P.length wt)
    (hs : P.length wt ≤ L) :
    P.score ≤ 2^L * P.length wt := by
  have hp : (traces P.active).card ≤ 2^P.active.card := by
    rw [← card_powerset]
    exact card_le_card fun _ hi => mem_powerset.mpr (mem_traces.mp hi).1
  rw [score,Nat.mul_comm]
  exact Nat.mul_le_mul (hp.trans (two_mono ((weight_card hw _).trans
    ((Nat.le_succ _).trans hs)))) hc

theorem low_fee (h : 0 ≤ K) (hf : 0 ≤ P.cost wt (bill N f))
    (hs : (P.score:ℝ) ≤ P.cost wt (bill N f)) :
    (P.score:ℝ) ≤ (K+1) * ((P.length wt:ℝ) + P.cost wt (bill N f)) :=
  hs.trans ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
    (le_mul_of_one_le_left (add_nonneg (Nat.cast_nonneg _) hf) (by linarith)))

theorem active_window (hw : ∀ i, 0 < wt i) (hc : P.copies ≤ P.length wt)
    (hp : P.Feasible wt w b N) (hf : ∀ x n, 0 ≤ f x n)
    (h : F.Covers e₀ N L w f) (hn : L ≤ P.length wt)
    (hu : ¬ (P.score:ℝ) ≤ P.cost wt (bill N f))
    (hx : x ∈ P.shifts wt) :
    let S := colour w b (P.base+x) (P.length wt)
    F.Native e₀ (P.length wt) S ∧ F.Tests (P.length wt) S := by
  rcases h _ hn _ (hp.shift_length hx) b ↥P.active (P.subwt wt)
    (P.subwt_pos hw) Site.sub (hp.all_shifts hx) with hl|hb
  · exact hl
  exfalso
  apply hu
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hx
  refine Defect.paid hf hp hv (le_trans ?_ hb)
  rw [score,card_traces_ideals,Nat.cast_mul,← mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast hc) _) (Nat.cast_nonneg _)

theorem close_or (hw : ∀ i, 0 < wt i) (hc : P.copies ≤ P.length wt)
    (hp : P.Feasible wt w b N) (hf : ∀ x n, 0 ≤ f x n)
    (h : F.Covers e₀ N L w f) (hk : (2:ℝ)^L ≤ K) :
    (P.score:ℝ) ≤ (K+1) * ((P.length wt:ℝ) + P.cost wt (bill N f)) ∨
    (L ≤ P.length wt ∧ P.score ≤ P.length wt ^ exponent B ∧
       ∀ x ∈ P.shifts wt, let S := colour w b (P.base+x) (P.length wt)
       F.Native e₀ (P.length wt) S ∧ F.Tests (P.length wt) S) := by
  have hnn := P.cost_nn wt (nonneg hf N)
  have ha := le_trans (by positivity : (0:ℝ) ≤ 2^L) hk
  by_cases hu : (P.score:ℝ) ≤ P.cost wt (bill N f)
  · exact .inl (low_fee ha hnn hu)
  rcases le_total (P.length wt) L with hs | hn
  · left
    have hh : (P.score:ℝ) ≤ 2^L * (P.length wt:ℝ) := by
      exact_mod_cast short_score hw hc hs
    exact hh.trans (mul_le_mul (hk.trans (by linarith)) (le_add_of_nonneg_right hnn)
      (Nat.cast_nonneg _) (by linarith))
  have ht (x : ℕ) := active_window (x := x) hw hc hp hf h hn hu
  obtain ⟨q,hq,_⟩ := (ht 0 (P.shift_zero wt)).1
  exact .inr ⟨hn,hq.score rfl hw hc (hp.all_shifts (P.shift_zero wt)),ht⟩

end Node
end Erdos1183.Tree

