module

public import AbcConjecture.Foundations.Spectral.Flats
import AbcConjecture.Foundations.Spectral.Blowup.HalfPlane

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

namespace GeoPFun
variable {P : Type} (G : GeoPFun P)

theorem d_geo_geo (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geo p q r) (G.geo p q s) = |r - s| * G.d p q :=
  Blowup.d_geo_geo G p q hr hs
theorem d_geo_le (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.geo p q r) (G.geo p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' :=
  Blowup.d_geo_le G p q p' q' hr
theorem convexOn_d_geo (a b q : P) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.geo a b s) :=
  Blowup.convexOn_d_geo G a b q
theorem exists_differentiableAt (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁) (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.geo a b s)) r :=
  Blowup.exists_differentiableAt G a b q h0 h h1

theorem halfPlane (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.geo a b r))
    (hd : HasDerivAt (fun s => G.d q (G.geo a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : E2) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.geo a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.Homog ∧ (∀ O, G.Mod O → F'.Mod O) ∧
      ∀ (x : Placed P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.NatsLe N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N :=
  Blowup.halfPlane G a b q r θ hr hθ hab hq hd A B Q c hA hB hQ hc

end GeoPFun

end AbcFoundations
