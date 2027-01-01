import Erdos1183.CleanWitnessCost
import Erdos1183.CleanRemotePins

/-!
Charge the early auxiliary witness layer using only the repeated
list through one current W entry. No previous mask or moment
inspection enters this bound.
-/
namespace Erdos1183.Near.Remote
open Finset Filter Law Erdos1183.Growth Erdos1183.Growth.Time Erdos1183.Growth.Design
open Schedule
open scoped Classical
noncomputable section

variable {K τ ι : Type*} [DecidableEq K] [Fintype τ] {J n : ℕ}

def byBand (height : τ → ℕ) (i : ℕ) := univ.filter fun j => height j = i

structure Witnesses (r : τ → Restriction K) (J n : ℕ) where
  height : τ → ℕ
  window : ∀ j, Window (height j) J n
  cardinal : (assign J:ℝ) ≤ Real.exp J
  pos : ∀ j, 0 < (r j).length
  length : ∀ j, (r j).length ≤ 256*stretch (height j)
  double : ∀ j, Double (r j).key
  damage : ∀ j, (r j).cap = quota (witnessBudget (height j)) n
  through : ∀ i, ∀ k, (incident r (byBand height i) k).card ≤ 2^(12*stretch i)

namespace Witnesses
variable {r : τ → Restriction K} (a : Witnesses r J n)

def invoice : Invoice r (witnessRate J) (Levy.depth J) ℕ where
  classes := range (assign J)
  rows := byBand a.height
  cost i := 12*(stretch i:ℝ)
  tags := J
  cover j := ⟨a.height j,mem_range.mpr (a.window j).up,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  heads := by rw [card_range]; exact a.cardinal
  count i _ k := by
    have hc : ((incident r (byBand a.height i) k).card:ℝ) ≤ (2:ℝ)^(12*stretch i) :=
      by exact_mod_cast a.through i k
    exact hc.trans (by simpa using Levy.two (12*stretch i))
  pay i _ j hj := by
    rw [← (mem_filter.mp hj).2,a.damage]
    exact (a.window j).pays

include a

theorem fits (j : τ) :
    (r j).Fit (witnessRate J) (Levy.charge J) :=
  (a.window j).fits (a.pos j) (a.length j) (a.double j) (a.damage j)

variable {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
  {P : ∀ i, Law (κ i)}

theorem scope (q : Pins P (witnessRate J) K) (j : τ) :
    ((q.stage r).scope j).Nonempty ∧
      Levy.charge J * ((q.stage r).scope j).card ≤ 1/2 :=
  q.small_scope (B := Levy.depth J) a.fits j

variable [DecidableEq τ]

theorem load (q : Pins P (witnessRate J) K) :
    Load univ (q.stage r).scope (q.stage r).price (Levy.charge J/8) :=
  q.load a.invoice a.fits

end Witnesses
end
end Erdos1183.Near.Remote
