import Erdos1183.WorldPatchReserve
import Erdos1183.WorldMatrix
import Erdos1183.WorldProduct
import Erdos1183.WorldModel

/-! Merge type-varying reference models with the physical record.
All observed price, field labels and old-hit data are retained. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {K : Type} {q : Ray} {r : Record}
namespace Partition
variable (a : P.Partition S b K) {k' : K}
variable [Fintype K] [DecidableEq K] {α : K → Type} [∀ k, Fintype (α k)]
    {μ ν : ∀ k, Law (α k)} {R : ∀ k, α k → Record} {c : ℝ}
variable {ι Ξ Y : K → Type} [∀ k, Fintype (Ξ k)] [∀ k, Fintype (Y k)]
  [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

variable (z : ∀ k, Presentation P (a.part k) A B D U V (R k) (Ξ k) (Y k) (ι k))

def combine (hi : P.B < A) (hc : P.CoversSigns b D) :
    Presentation P S A B D U V (a.join R) (∀ k, Ξ k) (∀ k, Y k) (Sigma ι) where
  source := Source.matrix fun k => (z k).source
  pins := a.patch (fun k => (z k).pins)
  frozen ξ := a.stitch (fun k => (z k).frozen (ξ k))
  valid := a.valid _ hi hc (fun k => (z k).valid)
  reserved ξ := a.reserved _ (fun k => (z k).reserved (ξ k))
  decoded := by
    intro ξ y
    have h := fun k => (z k).decoded (ξ k) (y k)
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro f
      exact a.frozen (fun k => (h k).earlier (Bank.split f k))
    · exact fun f i hl hu x hx => (h _).sign (Bank.split f _) _ hl hu _ (a.intro_site hx)
    · exact fun i hl hu x hx => (h _).fair _ hl hu _ (a.intro_site hx)
    · exact fun f u hl hu l hm x hx => (h _).trial (Bank.split f _) _ hl hu _ hm _ (a.intro_site hx)
    · exact fun u hl hu l hm x hx => (h _).rate _ hl hu _ hm _ (a.intro_site hx)
    · intro f u hl hu x hx
      refine ((h _).cover (Bank.split f _) _ hl hu _ (a.intro_site hx)).trans ?_
      simp only [Pins.admits,patch,Set.mem_preimage,pass_map]
      rfl
    intro u hl hu x hx
    simp only [patch,prod_map]
    exact (h _).price _ hl hu _ (a.intro_site hx)

def merge (hi : P.B < A) (hc : P.CoversSigns b D) (hb : slab B ≤ b)
    (m : ∀ k, P.Model (a.part k) A B D U V (R k) (μ k) c) :
    P.Model S A B D U V (a.join R) (product μ) c where
  ext := ∀ k, (m k).ext
  old := ∀ k, (m k).old
  addr := Σ k, (m k).addr
  display := a.combine (fun k => (m k).display) hi hc
  against := by
    have h := a.product_bound hb (fun k => (m k).against)
    rw [← Source.matrix_law (fun k => (m k).display.source)] at h
    exact h

end Partition
end World
end
end Erdos1183
