import Erdos1183.WitnessPrice

/-! Simultaneous auxiliary tables on actual mixed-base books.
The target inventory has room for all earlier fast residues. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word
namespace Kit
variable {H : ℕ} (v : Kit H)
open Auxiliary Near Row

def defect (i : ℕ) := 128*stretch i
def damage (i : ℕ) := stretch i/64

theorem stretch_top : Tendsto stretch atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  filter_upwards [stretch_large c 0] with i h
  simpa only [pow_zero,mul_one] using h

structure CanPost (v : Kit H) (i : ℕ) : Prop where
  variation : ∀ a, 8*(4*(v.book.variation a i+1)) ≤ defect i
  small : 4*defect i ≤ 2^stretch i
  cost : ∀ {a e g M n}, Mark i → Heights a e i g M → Bits n (stretch i) →
    4*(Layout.Lines.charge v.book a e i g M * n)*2^stretch i ≤ 2^(3*defect i/8)

theorem funded : ∀ᶠ i in atTop, v.CanPost i := by
  filter_upwards [variation_small v,stretch_top.eventually (pow_small 512 1),
    v.witness_price] with i h ht hp
  rw [pow_one] at ht
  refine ⟨h,by unfold defect;omega,?_⟩
  intro a e g M n hi hg hn
  have hv := hp hi hg
  have hl := stretch_pos i
  exact (((Bits.nat 4).mul (hv.mul hn)).mul (Bits.refl _)).mono (by unfold defect;omega)

variable {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset α} {X Y : α → ℤ} {I : α → Finset ℕ}
    {K : α → ℕ → ι} {T : α → ℕ → Bool} {top g M : ℕ}

theorem CanPost.assign {v : Kit H} (h : v.CanPost i) (hi : Mark i) (he : e ≤ i)
    (hv : Heights a e i g M) (w : v.book.Posted top a i g M (defect i) s X Y I K)
    (p : Bank ι) (hp : ∀ x ∈ s, ∀ j ∈ I x, (p (K x j)).1 = 1/2)
    (hn : Bits n (stretch i))
    (ht : ∀ r ⊆ s, Fixed r (fun x => Layout.line (v.book.W top e) M (X x) (Y x)) →
      Few r (fun x => (I x,T x)) n) :
    ∃ μ : Law (ι → Bool),
      (∀ y, 0 < μ.mass y → ∀ x ∈ s, y ∉ (v.book.post top a i M X Y I K T x).bad
        (defect i) (damage i)) ∧ Law.Priced μ p.law (1/2^stretch i) := by
  have := stretch_pos i
  exact w.assign he p hp ht (h.variation a) (by unfold damage defect;omega)
    (by unfold defect;omega) h.small (h.cost hi hv hn)
end Kit
end Design
end
end Erdos1183.Growth
