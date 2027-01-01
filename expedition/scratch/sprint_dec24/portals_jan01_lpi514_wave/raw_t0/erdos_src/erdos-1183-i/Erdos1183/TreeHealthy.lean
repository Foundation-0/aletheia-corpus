import Erdos1183.TreeTransfer
import Erdos1183.TreeSurcharge

/-! A polynomial envelope on every window with the local product and
rectangle inputs. Increase the target flat threshold past the full
width and take the slice at its first dyadic level. This estimate is
independent of all later primitive-test exponents. -/

namespace Erdos1183.Tree.Dyadic
open Finset Terminal
open scoped Classical BigOperators

variable {S : Finset ℕ} {m n B j Z L a : ℕ}
    {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {P : Node α}

theorem all_bits (hB : 0 < B) (hl : L ≤ B*m)
    (hz : (j+1)^2*(Z+1) ≤ m) :
    sliceBits (2*L) (5*L+2) L Z 0 j ≤ (1024*B)*m := by
  have ht := slice_tail_bound (k := 0) hz
  have h₁ : 1 ≤ m :=
    (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)).trans_le hz
  have h₂ : m ≤ B*m := Nat.le_mul_of_pos_left _ hB
  simp only [sliceBits,maskPotential,pow_zero,Nat.div_one]
  rw [Nat.mul_assoc 1024]
  omega

theorem all_ideals (hw : ∀ x, 0 < wt x)
    (hlen : weight wt univ + 1 = n)
    (hl : ∀ t, (lowTime (HighFamily wt B) t).card ≤ n^j)
    (hno : ∀ I, ¬HighFamily wt B I) :
    (ideals α).card ≤ n^(j+1) := by
  have hs : ideals α ⊆ (range n).biUnion (lowTime (HighFamily wt B)) := by
    intro I hi
    have hc := (card_le_univ I).trans ((card_univ).ge.trans (weight_card hw _))
    refine mem_biUnion.mpr ⟨I.card,mem_range.mpr (by omega),?_⟩
    exact mem_filter.mpr ⟨hi,rfl,hno _⟩
  refine (card_le_card hs).trans ((union_cost _ _ (fun t _ => hl t)).trans ?_)
  rw [card_range,pow_succ']

namespace Local
variable (g : Local S m)

theorem full_scale : SliceScale (2*g.L) g.K g.q g.M g.T g.L g.B' g.i g.D 0 (2*g.j)
    (5*g.L+2) 1 (2*g.L+1) := by
  have := g.loss
  exact ⟨g.grid,by omega,g.prod,g.chains,Nat.zero_le _,by decide,by omega,by omega⟩

theorem healthy (hw : ∀ x, 0 < wt x) (hlen : weight wt univ+1 = n)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) (hm : m = Nat.log 2 n)
    (hz : (g.j+1)^2*(gridLoss g.i g.D g.T+1) ≤ m) :
    (ideals α).card ≤ n^(1024*g.B+1) := by
  refine all_ideals (B := 2*g.L+1) hw hlen ?_ ?_
  · intro t
    have hb := g.full_scale.low_time_bits (k := 0) g.tests g.free hw hs t
    have hp : 2^m ≤ n := by rw [hm];exact Nat.pow_log_le_self 2 (by omega)
    refine hb.trans ((two_mono (all_bits g.pos g.bound hz)).trans ?_)
    rw [Nat.mul_comm (1024*g.B),pow_mul]
    exact Nat.pow_le_pow_left hp _
  · rintro I ⟨e,_,X,hx,hsize⟩
    have := g.full_scale.width_le g.tests hw hs X hx.flat.anti
    omega

end Local

def exponent (B : ℕ) := 1024*B+2

namespace Profile
variable {F : Profile B} {g : Local S m}

theorem Suitable.loss (s : F.Suitable g) :
    (g.j+1)^2*(gridLoss g.i g.D g.T+1) ≤ m := by
  have hb : 0 < B := s.ratio ▸ g.pos
  have hv := (slice_base_bounds hb F.positive.2.2.2.2.2.1 rfl rfl).2.1
  exact (Nat.le_mul_of_pos_right _ hv).trans s.slow

theorem Suitable.score (s : F.Suitable g) (hm : m = Nat.log 2 (P.length wt))
    (hw : ∀ x, 0 < wt x) (hc : P.copies ≤ P.length wt)
    (hs : ∀ I, IsIdeal I → a+weight (P.subwt wt) I ∈ S) :
    P.score ≤ P.length wt ^ exponent B := by
  have hh := g.healthy (P.subwt_pos hw) Site.sub hs hm s.loss
  rw [Node.score,card_traces_ideals,exponent,← s.ratio,pow_succ']
  exact Nat.mul_le_mul hc hh

end Profile
end Erdos1183.Tree.Dyadic

