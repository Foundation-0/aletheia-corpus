import Erdos1183.Slope

/-! Coefficient costs for a pair of equal main observations. The rough
width R·W is spent only once on each of two scalar coefficients. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} {s r : Finset α} {k l : ℕ} {F : α → β} {G : α → γ}

variable {ι : Type*} {M : ℕ}


namespace Chart
variable {U V : α → ℤ} {r : Chart ι M} {P : ℕ} {W J : ℤ}

variable {R : ℕ} {i j : ι}

def slQuad (J : ℤ) (V : α → ℤ) (x : α) := J*V x^2
def slMixed (J : ℤ) (U V : α → ℤ) (x : α) := 2*J*U x*V x
def quadDivCost (M R : ℕ) := divCost (4*M^2) (2*R+12*M^2)

theorem pair_scale (r : Chart ι M) (i j : ι) :
    |r.t i-r.t j| ≤ (↑(4*M^2:ℕ):ℤ) ∧
    |(r.t i-r.t j)^2| ≤ (↑(4*M^2:ℕ):ℤ) ∧
    |2*(r.t i-r.t j)*(r.c i-r.c j)| ≤ (↑(8*M^2:ℕ):ℤ) := by
  have h1 := r.tdiff i j
  have h2 := r.cdiff i j
  have ht := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hc := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hm : (M:ℤ) ≤ (M:ℤ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) M
  rw [abs_pow,abs_mul,abs_mul,abs_of_pos (by decide : 0 < (2:ℤ))]
  push_cast at *
  exact ⟨by linarith,by linarith,by linarith⟩

theorem pair_vv (hw : 0 < W) (hl : W ≤ P) (ht : r.t i ≠ r.t j)
    (hv : Fixed s (fun x => modBin P W (J*V x)))
    (hg : ∀ x ∈ s, ShortMod P (R*W) (J*(r.atSite U V x i-r.atSite U V x j)^2)) :
    Few s (fun x => modBin P W (slQuad J V x)) (quadDivCost M R) := by
  obtain ⟨_,h1,h2⟩ := r.pair_scale i j
  apply few_divide hw hl (pow_ne_zero 2 (sub_ne_zero.mpr ht)) h1
  intro x hx y hy
  have hh := ((hg x hx).sub (hg y hy)).sub ((ShortMod.of_bin hw (hv x hx y hy)).mul h2)
  have e : (r.t i-r.t j)^2*(slQuad J V x-slQuad J V y) =
      J*(r.atSite U V x i-r.atSite U V x j)^2-J*(r.atSite U V y i-r.atSite U V y j)^2 -
        2*(r.t i-r.t j)*(r.c i-r.c j)*(J*V x-J*V y) := by
    unfold atSite slQuad; ring
  rw [e]
  exact hh.mono (by push_cast; linarith only [show 0 ≤ (M:ℤ)^2*W by positivity])

theorem pair_matrix (r : Chart ι M) (i j : ι) :
    |r.t i^2-r.t j^2| ≤ (↑(4*M^2:ℕ):ℤ) ∧
    |2*(r.c i-r.c j)| ≤ (↑(4*M^2:ℕ):ℤ) ∧
    |2*(r.t i*r.c i-r.t j*r.c j)| ≤ (↑(4*M^2:ℕ):ℤ) := by
  have h1 := r.matrixQuad_le 2 i
  have h2 := r.matrixQuad_le 2 j
  have h3 := r.matrixQuad_le 3 i
  have h4 := r.matrixQuad_le 3 j
  have h5 := r.matrixQuad_le 4 i
  have h6 := r.matrixQuad_le 4 j
  have bound {x y : ℤ} (hx : |x| ≤ (↑(2*M^2:ℕ):ℤ))
      (hy : |y| ≤ (↑(2*M^2:ℕ):ℤ)) : |x-y| ≤ (↑(4*M^2:ℕ):ℤ) := by
    exact (abs_sub _ _).trans (by push_cast at *; linarith only [hx,hy])
  refine ⟨bound h1 h2,?_,?_⟩
  · rw [mul_sub]; exact bound h3 h4
  · rw [mul_sub,← mul_assoc,← mul_assoc]; exact bound h5 h6


theorem pair_uv (hw : 0 < W) (hl : W ≤ P) (ht : r.t i ≠ r.t j)
    (hu : Fixed s (fun x => modBin P W (J*U x)))
    (hv : Fixed s (fun x => modBin P W (J*V x)))
    (hvv : Fixed s (fun x => modBin P W (slQuad J V x)))
    (he : ∀ x ∈ s, ShortMod P (R*W)
      (J*r.atSite U V x i^2-J*r.atSite U V x j^2)) :
    Few s (fun x => modBin P W (slMixed J U V x)) (quadDivCost M R) := by
  obtain ⟨h1,h2,h3⟩ := r.pair_matrix i j
  apply few_divide hw hl (sub_ne_zero.mpr ht) (r.pair_scale i j).1
  intro x hx y hy
  have hs := ((he x hx).sub (he y hy)).sub ((ShortMod.of_bin hw (hvv x hx y hy)).mul h1)
  have hh := (hs.sub ((ShortMod.of_bin hw (hu x hx y hy)).mul h2)).sub
    ((ShortMod.of_bin hw (hv x hx y hy)).mul h3)
  have e : (r.t i-r.t j)*(slMixed J U V x-slMixed J U V y) =
      J*r.atSite U V x i^2-J*r.atSite U V x j^2 -
      (J*r.atSite U V y i^2-J*r.atSite U V y j^2) -
      (r.t i^2-r.t j^2)*(slQuad J V x-slQuad J V y) -
      2*(r.c i-r.c j)*(J*U x-J*U y) -
      2*(r.t i*r.c i-r.t j*r.c j)*(J*V x-J*V y) := by
    unfold atSite slQuad slMixed; ring
  rw [e]
  exact hh.mono (by push_cast; apply le_of_eq; ring)

end Chart

end
end Erdos1183.Row
