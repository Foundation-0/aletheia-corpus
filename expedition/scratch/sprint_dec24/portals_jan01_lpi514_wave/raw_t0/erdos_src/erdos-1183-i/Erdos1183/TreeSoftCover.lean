import Erdos1183.TreeSoftPanel

/-! Exact old-window charge. A clean panel supplies Native. A dirty
AP or square invokes the disjoint packing rate. With neither defect
present, a failed grid can be paid at the intermediate rate once. -/

namespace Erdos1183.Tree.Compare.Clock.Setup
open Finset Terminal Terminal.Run Growth Growth.Design Word Defect
open Erdos1183.Tree.Dyadic Filter
open scoped Classical BigOperators
noncomputable section

variable {Ω Θ : Type} [Fintype Ω] [Fintype Θ]
    {μ : Law Ω} {ν : Law Θ} {law : Θ → Law Ω} {word : Θ → Ω → ℕ → Bool}
    {w : Ω → ℕ → Bool} {B H n m τ x N L : ℕ} {F : Profile B} {A : Setup F}
    {v : Kit H} {b : Bool} {ω : Ω} {e₀ : ℕ → ℕ}
    {r : Address} {f : ℕ → ℕ → ℝ}

def charge (A : Setup F) (N L : ℕ) (w : Ω → ℕ → Bool) (ω : Ω) (x n : ℕ) :=
  Pieces.account A.dirty N L (Pieces.power B) w ω x n + panels N L B w ω x n

omit [Fintype Ω] in
theorem charge_nn (A : Setup F) (N L : ℕ) (w : Ω → ℕ → Bool) (ω : Ω) (x n : ℕ) :
    0 ≤ A.charge N L w ω x n :=
  add_nonneg (Pieces.account_nn ..) (panels_nn ..)

omit [Fintype Ω] in
theorem charged (h : ∀ n ≥ L, A.Open H τ n) (he : ∀ n ≥ L, e₀ n ≤ 2^(A.lower n)) :
    F.Charged e₀ N L (w ω) (A.charge N L w ω) := by
  intro n hn x hx b α _ _ _ wt hw hu hr
  let S := colour (w ω) b x n
  have ho := h n hn
  have hs : S ⊆ interval x n := colour_sub .. 
  have hc : Pieces.Control (A.dirty n) wt S (n^(1024*Pieces.power B n+1)) := by
    refine Pieces.capped hw hs (A.denom_pos.trans_le ho.room.gaps) ho.room.size ?_
    intro Y hy hY
    obtain ⟨_,hh,hf⟩ := Pieces.clean hY
    exact ⟨hf,ho.room.ceiling (hy.trans hs) hh⟩
  by_cases hy : A.dirty n S
  · obtain ⟨k,hk,hk',hp,hb⟩ := Pieces.soft_bill hw ho.long hu hc hr hy
    right
    exact le_trans (by exact_mod_cast hb)
      ((Pieces.amount_le hn hx hp hk hk' (Pieces.power B)).trans
        (le_add_of_nonneg_right (panels_nn ..)))
  by_cases hg : panel n S
  · exact .inl (ho.native hy hg hs (he n hn))
  right
  obtain ⟨_,h₁,h₂⟩ := Pieces.clean hy
  have hi := Pieces.few hw hu.le hr (A.denom_pos.trans_le ho.room.gaps)
    ho.room.size h₂ (ho.room.ceiling hs h₁)
  have hm : (ideals α).card ≤ (4*n^(1024*Pieces.power B n+1))^(1+1) := by
    apply hi.trans
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < (4:ℕ))).trans
      (Nat.le_self_pow (by decide) _)
  have ha := (Nat.mul_le_mul_left (n^3) hm).trans (Pieces.later ho.long
    (by decide : 0 < (1:ℕ)) (Pieces.power B n))
  exact le_trans (by exact_mod_cast ha)
    ((panels_cover hn hx hg B).trans (le_add_of_nonneg_left (Pieces.account_nn ..)))



omit [Fintype Ω] in
theorem brief (h : ∀ n ≥ L, A.Open H τ n)
    (ha : Address.Eligible F e₀ N L (w ω) b f r)
    (hf : ∀ x n, A.charge N L w ω x n ≤ f x n) :
    ∀ y ∈ r.shifts, A.Brief r.n (colour (w ω) b (r.x+y) r.n) := by
  intro y hy
  have ho := h _ ha.enough
  apply ho.brief
  intro hd
  have hb : B ≤ Pieces.power B r.n :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have hh : r.n^(exponent B+2) ≤ Pieces.amount r.n (Pieces.power B r.n) 1 :=
    (Nat.pow_le_pow_right (by have := ho.long;omega : 0 < r.n)
      (show exponent B+2 ≤ exponent (Pieces.power B r.n)+2 by unfold exponent;omega)).trans
      (Pieces.first ho.long _)
  apply (ha.cheap y hy).not_ge
  apply le_trans _ (hf _ _)
  apply le_trans _ (le_add_of_nonneg_right (panels_nn ..))
  exact le_trans (by exact_mod_cast hh)
    (Pieces.amount_le ha.enough (ha.inside _ hy) (Pieces.single hd)
      (by decide) (by have := ho.long;omega) _)

theorem budget (h : ∀ n ≥ L, A.Open H τ n)
    (hp : ∀ θ, DisjointTail (law θ) (word θ) A.denomPeak N L)
    (hq : ∀ θ, Pieces.LocalSets (law θ) (word θ) N L)
    (hv : ∀ θ, Panels v m τ B N L (law θ) (word θ)) :
    Budget ν law (fun θ => A.charge N L (word θ)) N 8 := by
  rw [show (8:ℝ) = 4+4 by norm_num]
  exact (Pieces.budget (fun θ => Pieces.priced (fun n hn => (h n hn).room) (h L le_rfl).long
    (hp θ) (hq θ))).plus (panel_budget h hv)

end
end Erdos1183.Tree.Compare.Clock.Setup

