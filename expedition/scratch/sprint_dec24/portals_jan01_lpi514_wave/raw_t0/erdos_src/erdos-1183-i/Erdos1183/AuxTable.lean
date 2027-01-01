import Erdos1183.AuxBits
import Erdos1183.BitRisk

/-! One draw for an arbitrary finite set of different requests.
The target word is fixed at the time the table is drawn. -/
namespace Erdos1183.Auxiliary
open Finset Law Near
open scoped Classical
noncomputable section

variable {B ι : Type*} [DecidableEq B] [DecidableEq ι]
    {l b c e u : ℕ}

structure Request (B ι : Type*) where
  times : Finset ℕ
  main : ℕ → B
  key : ℕ → ι
  target : ℕ → Bool

namespace Request

def scope (r : Request B ι) (b : ℕ) :=
  (pick r.times r.main b).image r.key

def bad (r : Request B ι) (b e : ℕ) :=
  failure (pick r.times r.main b) r.main r.key r.target e

structure Valid (r : Request B ι) (b c : ℕ) : Prop where
  deficit : (r.times.image r.main).card + b ≤ r.times.card
  gain : ∀ S ⊆ r.times, (S.image r.main).card + b ≤ S.card →
    2*(S.image r.main).card+b ≤ 2*(S.image r.key).card+c

variable {r : Request B ι}

theorem Valid.chosen (h : r.Valid b c) :
    Witness r.times (pick r.times r.main b) r.main b := picked h.deficit

theorem Valid.small (h : r.Valid b c) : (r.scope b).card ≤ 2*b :=
  card_image_le.trans h.chosen.size

variable [Fintype ι] {p : Bank ι}

theorem Valid.prob (h : r.Valid b c)
    (hp : ∀ i ∈ r.times, (p (r.key i)).1 = 1/2)
    (h1 : 8*c ≤ b) (h2 : 8192*e ≤ b) (h3 : 32 ≤ b) :
    p.law.P (r.bad b e) * 2^(3*b/8) ≤ 1 :=
  short_price (fun i hi => hp i (h.chosen.sub hi)) h.chosen.size
    (h.gain _ h.chosen.sub h.chosen.gain) h1 h2 h3 r.target

theorem solve (p : Bank ι) (R : Finset (Request B ι))
    (hr : ∀ r ∈ R, r.Valid b c)
    (hp : ∀ r ∈ R, ∀ i ∈ r.times, (p (r.key i)).1 = 1/2)
    (h1 : 8*c ≤ b) (h2 : 8192*e ≤ b) (h3 : 32 ≤ b)
    (hc : ∀ k, (R.filter fun r => k ∈ r.scope b).card ≤ u)
    (hl : 4*b ≤ 2^l) (hu : 4*u*2^l ≤ 2^(3*b/8)) :
    ∃ μ : Law (ι → Bool),
      (∀ x, 0 < μ.mass x → ∀ r ∈ R, x ∉ r.bad b e) ∧
      Priced μ p.law (1/2^l) := by
  refine Law.bits (p := p.trial) (B := fun r : Request B ι => r.bad b e)
    (read := fun r => r.scope b) (fun r _ => reads (pick r.times r.main b) r.main r.key r.target e)
    (fun r h => (hr r h).prob (hp r h) h1 h2 h3) hc ?_ hu (by omega)
  intro r h
  have := (hr r h).small
  omega

end Request
end
end Erdos1183.Auxiliary
