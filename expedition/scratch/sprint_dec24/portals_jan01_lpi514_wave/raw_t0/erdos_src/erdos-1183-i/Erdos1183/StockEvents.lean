import Erdos1183.StockBound
import Erdos1183.StockMoment
import Erdos1183.WorldMasked

/-! Only queries on the physical sites of a retained list enter the
likelihood ratio for its simultaneous probability. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Law Near.Schedule
namespace Stock
open Erdos1183.Row
variable {α : Type} [Fintype α] {R : α → Record} {μ : Law α} {G : Finset Ray} {A B D U e w h q Q g : ℕ} {c : ℝ}
    {M : Finset ℕ} {r : Ray}

def reads (P : World) (i U : ℕ) (M : Finset ℕ) (z : Cut) (r : Ray) (b : Record) :=
  ∀ j ∈ M, b.bandWord P i U (r.point j) = cutBit z j ∨
    ∃ t ∈ Scan.late i U, b.mask P t (r.point j) (group i) = true

def success (P : World) (i U : ℕ) (M : Finset ℕ) (z : Cut) (R : α → Record) (r : Ray) :=
  {a | reads P i U M z r (R a)}

variable {z : Cut} (v : Slice P S (fun r : Ray => (r,z)) G i (exacted J) m w k (group i+1))
    (hm : M ⊆ range m) (he : m ≤ M.card+(h+1))
    (hs : Scan.Span P i (assign (epoch P.B i)) A B D)
    (v₀ : P.Model S A B D U U R μ c)
    (hp : (c+Scan.premium i U)*M.card ≤ 1+(budget i:ℝ))

include v hm he hs v₀ hp

theorem simultaneous {l : List Ray} (hq : l.length = Q)
    (hv : Sieve.Valid (Sieve.next G (P.coarse i) Ray.point M) l) :
    μ.P {x | ∀ r ∈ l, x ∈ success P i U M z R r} ≤ price i m h ^ Q := by
  obtain ⟨hu,hc⟩ := Sieve.exact_area hv
  have ht := Sieve.inside hv (S := S) (by
    intro r hr j hj
    have hh := (mem_range.mp (hm hj)).le.trans v.bound
    have hr' : r.i = i := v.height _ hr
    exact (v.full r hr).legal _ (hr'.symm ▸ hh))
  obtain ⟨q,hg⟩ := Sieve.label hv (fun _ => cutBit z)
  refine le_trans (μ.P_mono ?_) ((Scan.cover (w := q) hs ht
    (fun _ ha _ hb hh => hu ha hb (Layout.plus_V hh)) v₀).trans ?_)
  · intro x hx a ha
    obtain ⟨r,hr,j,hj,rfl,hb⟩ := hg a ha
    rw [hb]
    exact hx r hr j hj
  rw [hc,hq,Nat.cast_mul,← mul_assoc,mul_comm _ (Q:ℝ),Real.exp_nat_mul,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (price_ok hp he) _

theorem rare (h₀ : Rates i) (hi : i ≤ 2*J) (hj : J ≤ horizon i)
    (hk : k ∉ M) :
    μ.P {x | 2^(threshold i h+1) ≤
      (G.filter fun r => x ∈ success P i U M z R r).card} ≤
      Real.exp (-((2*moment J:ℕ):ℝ)) :=
  moment_tail (book_size v h₀ hi hj) (fun _ _ => filter_subset _ _)
    (discard v h₀ hi hj hm hk) (fun _ h => h)
    (fun _ hq hv => simultaneous v hm he hs v₀ hp hq hv)
end Stock
end World
end
end Erdos1183
