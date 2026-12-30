import GaussianModel.Foundations.CodesAndCurves.Length
import GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations
open Filter Topology Set
variable {Z : Flow} {L : Lin} [World L]

namespace Probe

structure Window (L : Lin) [World L] (K : Set Z) where
  part : Set Z → L.Div
  nonneg (S) : 0 ≤ part S
  union {S T} : Disjoint S T → part (S ∪ T) = part S + part T
  inf {S T} : Disjoint S T → part S ⊓ part T = 0
  compl : part Kᶜ = 0
  divisorDegree_part_univ : ddeg (part univ) = 1

def Window.Crosses {K : Set Z} (J : Window L K) (t : ℝ) (X : L.Sub Unit) (Y : Z → L.Sub Unit) (ε : ℝ) : Prop :=
  ∀ (q : Z → Z) (s : Finset Z) (r : ℝ), (∀ σ ∈ K, dist (Y σ) (Y (q σ)) ≤ r) →
    ∑ τ ∈ s, lenDist (t • J.part (q ⁻¹' {τ})) X (Y τ) ≤ t * (ε + r * ddeg (J.part (q ⁻¹' s)))

structure Shape (Z : Flow) where
  sites : Set Site
  countable : sites.Countable
  rank : ℝ
  gap : Z → ℝ
  tendsto_gap : Tendsto gap (𝓝 1) (𝓝 0)

structure Shape.Fits (b : Shape Z) (C : ℝ) (A : Z → L.Sub Unit) : Prop where
  on (z) : On b.sites (A z)
  rk_eq (z) : rk (A z) = b.rank
  dist_eq (z z') : dist (A z) (A z') = b.gap (z / z')
  bdl (z) : Bdl (A z)
  ht_le (z) : ht (A z) ≤ C * Z.exp z

structure Bounds (Z : Flow) extends Shape Z where
  height : ℝ
  offsets : Set Z
  isCompact : IsCompact offsets
  depth : ℝ → ℝ
  depth_pos {ε} : 0 < ε → 0 < depth ε

def Bounds.Lipschitz (b : Bounds Z) : Prop := ∃ C > 0, ∀ ε, b.depth ε = ε / C

end Probe
open Probe

structure Probe (b : Bounds Z) (A : Z → L.Sub Unit) extends Window L b.offsets where
  Y : Z → L.Sub Unit
  fits : b.Fits 0 Y
  crosses {ε} : 0 < ε → ∀ z, toWindow.Crosses (b.depth ε * Z.exp z) (A z) (fun σ => Y (z * σ)) ε

namespace Probe

structure Rich (b : Bounds Z) (P : Class L) (A : Z → L.Sub Unit) : Prop extends b.Fits b.height A where
  probes : ∃ p : ℝ → Probe b A, (∀ i z, P ((p i).Y z)) ∧ Separate fun i => (p i).part univ

def Congruences (S : Set Site) (A : Z → L.Sub Unit) : Prop :=
  ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, ∃ (V : Fin n → L.Div) (Y : Fin n → Z → L.Sub Unit), Pairwise (fun i j => V i ⊓ V j = 0) ∧
    ∀ i, 0 ≤ V i ∧ c ≤ ddeg (V i) ∧
      ∀ z, Neutral (Y i z) ∧ On S (Y i z) ∧ rk (Y i z) = rk (A z) ∧ distAt (Z.exp z • V i) (A z) (Y i z) ≤ ε

end Probe
end GaussianFoundations
