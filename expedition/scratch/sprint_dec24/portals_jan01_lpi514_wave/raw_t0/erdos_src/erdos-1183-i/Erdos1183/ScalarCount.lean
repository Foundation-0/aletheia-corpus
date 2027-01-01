import Erdos1183.QuadThree

/-! Counting the two scalar words jointly, retaining the fine information
at the supplied anchor and charging only the three unknown coefficients. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} {s r : Finset α} {k l : ℕ} {F : α → β} {G : α → γ}

variable {ι : Type*} {M : ℕ}


namespace Chart
variable {U V : α → ℤ} {r : Chart ι M} {P : ℕ} {W J : ℤ}


def scalar (r : Chart ι M) (P : ℕ) (W J : ℤ) (U V : α → ℤ) (x : α) :=
  (r.lin P W J U V x, r.quad P W J U V x)

def scalarCost (n M a b : ℕ) := a*(b*(b*(linCost n M * quadCost n M)))

variable [Fintype ι]

theorem scalar_box (r : Chart ι M) (hw : 0 < W) (hl : W ≤ P)
    (hu : Fixed s (fun x => modBin P W (J*U x)))
    (huu : Fixed s (fun x => modBin P W (J*U x^2)))
    (hv : Few s (fun x => modBin P W (J*V x)) k)
    (hvv : ∀ t ⊆ s, Fixed t (fun x => modBin P W (J*V x)) →
        Few t (fun x => modBin P W (slQuad J V x)) l)
    (huv : ∀ t ⊆ s, Fixed t (fun x => modBin P W (J*V x)) →
        Fixed t (fun x => modBin P W (slQuad J V x)) →
        Few t (fun x => modBin P W (slMixed J U V x)) l) :
    Few s (r.scalar P W J U V) (scalarCost (Fintype.card ι) M k l) := by
  refine hv.after ?_
  intro t ht h1
  refine (hvv t ht h1).after ?_
  intro t' ht' h2
  refine (huv t' (ht'.trans ht) (h1.restrict ht') h2).after ?_
  intro t'' ht'' h3
  have hs := ht''.trans (ht'.trans ht)
  have hx := h1.restrict (ht''.trans ht')
  exact (r.linear hw hl (hu.restrict hs) hx).pair
    (r.quadratic hw hl (huu.restrict hs) h3 (h2.restrict ht'') (hu.restrict hs) hx)

theorem scalar_anchor (r : Chart ι M) (hw : 0 < W) (hl : W ≤ P)
    (hu : Fixed s (fun x => modBin P W (J*U x)))
    (huu : Fixed s (fun x => modBin P W (J*U x^2))) (V : α → ℤ) :
    Few s (r.scalar P W J U V)
      (scalarCost (Fintype.card ι) M (P/W.toNat+1) (P/W.toNat+1)) := by
  have hp : 0 < P := by omega
  exact r.scalar_box hw hl hu huu (few_bin _ hp hw) (fun _ _ _ => few_bin _ hp hw)
    (fun _ _ _ _ => few_bin _ hp hw)


theorem scalar_repeat (hw : 0 < W) (hl : W ≤ P) {i j : ι} (ht : r.t i ≠ r.t j)
    (hu : Fixed s (fun x => modBin P W (J*U x)))
    (huu : Fixed s (fun x => modBin P W (J*U x^2)))
    (he : ∀ x ∈ s, r.lin P W J U V x i = r.lin P W J U V x j)
    {R : ℕ} (hg : ∀ x ∈ s, ShortMod P (R*W) (J*(r.atSite U V x i-r.atSite U V x j)^2))
    (hq : ∀ x ∈ s, ShortMod P (R*W) (J*r.atSite U V x i^2-J*r.atSite U V x j^2)) :
    Few s (r.scalar P W J U V)
      (scalarCost (Fintype.card ι) M (slopeCost M) (quadDivCost M R)) :=
  r.scalar_box hw hl hu huu (slope_from_pair hw hl ht he)
    (fun _ hs hv => pair_vv hw hl ht hv (fun x hx => hg x (hs hx)))
    (fun _ hs hv hvv => pair_uv hw hl ht (hu.restrict hs) hv hvv (fun x hx => hq x (hs hx)))

theorem scalar_three (hw : 0 < W) (hl : W ≤ P) {i j : ι}
    (hi : r.t i ≠ 0) (hj : r.t j ≠ 0) (ht : r.t i ≠ r.t j)
    (hu : Fixed s (fun x => modBin P W (J*U x)))
    (huu : Fixed s (fun x => modBin P W (J*U x^2)))
    (he : Fixed s (fun x => r.lin P W J U V x i))
    (hei : Fixed s (fun x => r.quad P W J U V x i))
    (hej : Fixed s (fun x => r.quad P W J U V x j)) :
    Few s (r.scalar P W J U V)
      (scalarCost (Fintype.card ι) M (slopeCost M) (threeCost M)) :=
  r.scalar_box hw hl hu huu (slope_from_next hw hl hu hi he)
    (fun _ hs hv => (three_coefficients hw hl hi hj ht (hu.restrict hs) (huu.restrict hs) hv
      (hei.restrict hs) (hej.restrict hs)).1)
    (fun _ hs hv _ => (three_coefficients hw hl hi hj ht (hu.restrict hs) (huu.restrict hs) hv
      (hei.restrict hs) (hej.restrict hs)).2)

end Chart

end
end Erdos1183.Row
