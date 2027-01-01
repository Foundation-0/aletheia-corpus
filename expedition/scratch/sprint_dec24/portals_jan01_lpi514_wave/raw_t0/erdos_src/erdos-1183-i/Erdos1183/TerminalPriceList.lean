import Erdos1183.TerminalComparisons

/-! Summing the fixed comparison costs. Every nonvacuous trial
specifies at most three rows, one window width, and one band. -/

namespace Erdos1183.World
open Finset Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open Terminal Terminal.Run Terminal.Giant
open scoped Classical
noncomputable section

variable {B n i d k j M N c q : ℕ} {F : Profile B} {A : Tree.Compare.Clock.Setup F}
variable {Ω γ : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
variable {S U : Finset ℕ} {v p u : RunRow} {ω : Ω} {R : Recipe} {W : ℤ → γ}

def jointPrice (n L : ℕ) := L*L*(4*(n^2+2))+L*(4*(n^2+2))
def bandPrice (n L : ℕ) := L*((n^2+1)*jointPrice n L)

theorem joint_price (hn : 32 ≤ n) (hL : U.card ≤ n^c) :
    jointPrice n (listRows U n).card ≤ n^(4*c+16) := by
  have ht : 4*(n^2+2) ≤ n^3 := by
    have hh := Nat.mul_le_mul_right (n^2) hn
    rw [pow_succ' n 2]
    have : 0 < n^2 := by positivity
    omega
  let e := (c+c)+(3+3)
  have hp := listRows.polynomial (by omega) hL
  have hg : (listRows U n).card ≤ n^e*n^e := hp.trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  have hi := Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul hp hp) ht) (Nat.mul_le_mul hg ht)
  refine hi.trans ?_
  change n^e*n^e*n^3+n^e*n^e*n^3 ≤ _
  rw [← _root_.two_mul (n^e*n^e*n^3),← pow_add,← pow_add]
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ n)).trans_eq
    (by rw [← pow_succ'];congr 1;unfold e;omega)

theorem band_price (a : LocalQuery A n R) (hn : 32 ≤ n) (hL : U.card ≤ n^c) :
    R.bands.card*bandPrice n (listRows U n).card ≤ n^(6*c+32) := by
  have hb : R.bands.card ≤ n^2+1 := by
    rw [← card_range (n^2+1)]
    exact card_le_card (fun i hi => mem_range.mpr
      (Nat.lt_succ_of_le (Nat.lt_two_pow_self.le.trans (a.band_bound hi))))
  have hk := square_add (by omega : 2 ≤ n)
  refine (Nat.mul_le_mul (hb.trans hk)
    (Nat.mul_le_mul (listRows.polynomial (by omega) hL)
      (Nat.mul_le_mul hk (joint_price hn hL)))).trans ?_
  rw [← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

structure Prices (μ : Law Ω) (E : Set Ω) (X : Ω → Finset ℕ) (q : ℕ)
    (P : Plan) (v : RunRow) (M : ℕ) (W : ℤ → γ) : Prop where
  pair : ∀ p u, Eligible P v p u →
    Costs μ E q (4*(M+2)) (fun ω => Paired P v p u M W (X ω))
  cross : ∀ p, P.ratio*P.d ≤ p.step ∧ p.gaps = 2*P.b →
    Costs μ E q (4*(M+2)) (fun ω => Across P v p M (X ω))

variable {P : Plan}

theorem Prices.unit (hh : Prices μ E X q P v M W) (ha : ∀ ω ∈ E, X ω ⊆ U)
    (hb : 0 < P.b) (hv : P.Main v) (hg : v.gaps ≤ n^2) (hm : M ≤ n^2) :
    Costs μ E q (jointPrice n (listRows U n).card) (fun ω => Comparisons P v M W (X ω)) := by
  let L := listRows U n
  let Q := fun (x : RunRow × RunRow) ω =>
    Eligible P v x.1 x.2 → Paired P v x.1 x.2 M W (X ω)
  let R := fun (p : RunRow) ω =>
    P.ratio*P.d ≤ p.step ∧ p.gaps = 2*P.b → Across P v p M (X ω)
  have hz := Nat.mul_le_mul_left 4 (Nat.add_le_add_right hm 2)
  have hQ : Costs μ E q ((L ×ˢ L).card*(4*(n^2+2))) (fun ω => ∀ x, Q x ω) := by
    refine Costs.cover _ Q (fun x _ => Costs.conditional (fun hx => (hh.pair x.1 x.2 hx).raise hz)) ?_
    intro ω hω x hn hx
    refine Paired.vacant _ _ ?_
    intro j hj
    obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := hx
    exact hn (mem_product.mpr
      ⟨listRows.successful (ha ω hω) hm hj (by simp) h₁ (h₃.trans hg),
       listRows.successful (ha ω hω) hm hj (by simp) h₂ (h₄.trans hg)⟩)
  have hR : Costs μ E q (L.card*(4*(n^2+2))) (fun ω => ∀ p, R p ω) := by
    refine Costs.cover _ R (fun p _ => Costs.conditional (fun hx => (hh.cross p hx).raise hz)) ?_
    intro ω hω p hn hx
    refine Across.vacant _ ?_
    intro j hj
    have he := hx.2
    exact hn (listRows.successful (ha ω hω) hm hj (by simp) (by omega)
      (he.le.trans (hv.2.1.trans hg)))
  rw [card_product] at hQ
  exact (hQ.both hR).imply (fun _ _ h => ⟨fun p u => h.1 (p,u),h.2⟩)

end
end Erdos1183.World
