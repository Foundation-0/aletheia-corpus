import Erdos1183.TerminalGainWindow

/-! The symbol together with the sign of its normalized coordinate
recovers every site. Thus all three columns together have total
symbol multiplicity at most two in the flat case. -/

namespace Erdos1183.Terminal.Conic
open Finset Angle
open scoped Classical

variable {γ : Type*} {s a x d : ℕ} {key : ℤ → γ} {Q : Form}

theorem Firm.two (h : Firm (grid a x d) key s Q)
    (hs : 2 ≤ s) (hx : 0 < x) (hd : 2*x < d)
    (hc : Q.C ≠ 0) (h₁ : Q.price 0 = Q.price 1) (h₂ : Q.price 1 = Q.price 2) :
    3*(s+1) ≤ 2*((range 3).biUnion (symbols key a x d s)).card := by
  let V := range 3 ×ˢ range (s+1)
  let W := (range 3).biUnion (symbols key a x d s)
  let f : ℕ × ℕ → γ × Bool :=
    fun (i,t) => (key ((a+i*x+t*d:ℕ):ℤ),decide (0 ≤ Q.norm i t))
  have hb {i t : ℕ} (hi : i ≤ 2) (ht : t ≤ s) : Bounded s (i,t) := by
    simp [Bounded,hi.trans hs,ht]
  have hh : V.card ≤ (W ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨i,t⟩ hz
      obtain ⟨hi,ht⟩ := mem_product.mp hz
      exact mem_product.mpr
        ⟨mem_biUnion.mpr ⟨i,hi,symbol_mem (Nat.le_of_lt_succ (mem_range.mp ht))⟩,mem_univ _⟩
    · rintro ⟨i,t⟩ hu ⟨j,v⟩ hv he
      obtain ⟨hi,ht⟩ := mem_product.mp hu
      obtain ⟨hj,hv'⟩ := mem_product.mp hv
      have hi' : i ≤ 2 := Nat.le_of_lt_succ (mem_range.mp hi)
      have hj' : j ≤ 2 := Nat.le_of_lt_succ (mem_range.mp hj)
      have hm : (grid a x d).Match s key ((i,t),(j,v)) := by
        refine ⟨hb hi' (Nat.le_of_lt_succ (mem_range.mp ht)),
          hb hj' (Nat.le_of_lt_succ (mem_range.mp hv')),?_⟩
        simp only [grid_site]
        exact congrArg Prod.fst he
      by_contra hn
      have hn' : (grid a x d).site (i,t) ≠ (grid a x d).site (j,v) := by
        rw [grid_site,grid_site]
        intro hq
        obtain ⟨rfl,rfl⟩ := site_injective hx hd hi' hj' (Int.ofNat_injective hq)
        exact hn rfl
      have hp : Q.val i t = Q.val j v := h.level _ hm
      obtain ⟨hz,hne⟩ := Form.separated hc h₁ h₂ hp (h.charged _ hm hn')
      have hsign : decide (0 ≤ Q.norm i t) = decide (0 ≤ Q.norm j v) := congrArg Prod.snd he
      by_cases ht' : 0 ≤ Q.norm i t
      · have := of_decide_eq_true ((hsign.symm).trans (decide_eq_true ht'))
        omega
      have : ¬ 0 ≤ Q.norm j v := by
        intro hv''
        exact ht' (of_decide_eq_true (hsign.trans (decide_eq_true hv'')))
      omega
  simpa only [V,W,card_product,card_range,card_univ,Fintype.card_bool,Nat.mul_comm 2] using hh

end Erdos1183.Terminal.Conic
