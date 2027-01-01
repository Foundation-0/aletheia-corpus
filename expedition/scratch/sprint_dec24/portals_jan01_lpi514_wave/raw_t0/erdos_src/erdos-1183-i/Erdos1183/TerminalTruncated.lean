import Erdos1183.ThreeMatches

/-! Truncating physical slots at an arbitrary local place B.
No colour coordinate for the vertical step or absolute reference
quotients is needed. The discarded top quotient contributes a
single *low* error of radius 2M+1 after recentering the references. -/

namespace Erdos1183.Trajectory
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Terminal Erdos1183.Terminal.Correction
open Erdos1183.Digits

variable {S : Finset ℕ} {k N M D m B n x : ℕ}
variable {I J : Type*} [Fintype I] [Fintype J]
variable {β : Type*} {F : ℤ → β} {d : ℤ} {ref : Fin k → ℤ}

namespace Match

variable (A : Match S k M)

def reduced (B : ℕ) (z : ℤ) :=
  linearForm (A.d-(B:ℤ)*(A.d/(B:ℤ)))
    (fun i => A.ref i-(B:ℤ)*(A.ref i/(B:ℤ)-z))

def carry (B : ℕ) (z : ℤ) (x : ℕ) :=
  A.error B x + ((x:ℤ)/(B:ℤ)-z)

theorem corrected (B : ℕ) (z : ℤ) (x : ℕ) :
    (x:ℤ) = A.reduced B z ⬝ᵥ A.code x +
      A.here x - A.there x -
      (B:ℤ)*(A.here x/(B:ℤ) - A.there x/(B:ℤ)) +
      (B:ℤ)*A.carry B z x := by
  unfold reduced carry error offset
  rw [A.evaluate,A.evaluate]
  unfold here there
  ring

theorem center_bound {z : ℕ} (hb : 0 < B) (hx : x ∈ S)
    (hd : ((x:ℤ)-z).natAbs ≤ B) : |A.carry B ((z:ℤ)/(B:ℤ)) x| ≤ ((2*M+1:ℕ):ℤ) := by
  have hh : (0:ℤ) < B := by exact_mod_cast hb
  have h1 := Int.emod_add_mul_ediv (x:ℤ) (B:ℤ)
  have h2 := Int.emod_add_mul_ediv (z:ℤ) (B:ℤ)
  have h3 := Int.emod_nonneg (x:ℤ) hh.ne'
  have h4 := Int.emod_nonneg (z:ℤ) hh.ne'
  have h5 := Int.emod_lt_of_pos (x:ℤ) hh
  have h6 := Int.emod_lt_of_pos (z:ℤ) hh
  have h7 : (x:ℤ)/B - (z:ℤ)/B < 2 := by
    apply lt_of_mul_lt_mul_left _ hh.le
    rw [mul_sub]
    omega
  have h8 : (z:ℤ)/B - (x:ℤ)/B < 2 := by
    apply lt_of_mul_lt_mul_left _ hh.le
    rw [mul_sub]
    omega
  unfold carry
  apply le_trans (abs_add_le _ _)
  have h := A.error_bound hb x hx
  have hu : |(x:ℤ)/B - (z:ℤ)/B| ≤ 1 := by rw [abs_le]; omega
  push_cast
  omega

def low (D₀ r₀ : I → ℕ) (B : ℕ) (z : ℤ) : I ⊕ Unit → ℕ → ℤ :=
  Sum.elim (fun i => A.changeAt (D₀ i) (r₀ i)) (fun _ => A.carry B z)

end Match

namespace Family
variable (H : Family J I M N) {A : Match S k M}

def lowPlace (B : ℕ) : I ⊕ Unit → ℕ := Sum.elim H.D₀ (fun _ => B)
def lowRadix : I ⊕ Unit → ℕ := Sum.elim H.r₀ (fun _ => 2*M+1)

def remoteLow := H.low * (2*N*(2*M+1)+1)

def remoteCount (k : ℕ) := paletteCount N M H.remoteLow (Fintype.card J)
  (∏ j, Match.supportCost M N k (H.dim j))

omit [Fintype J] in
theorem remoteLow_eq : ∏ i, (2*N*H.lowRadix i+1) = H.remoteLow := by
  rw [Fintype.prod_sum_type]
  simp [remoteLow,low,lowRadix]

structure Cut (F : ℤ → β) (B : ℕ) where
  pos : 0 < B
  flanks : ∀ j, Flanks N (H.D j)
  readout : ∀ x y, F x = F y → ∀ j, H.observe j x = H.observe j y
  unchanged : ∀ x y, F x = F y → ∀ j, (flanks j).equal (H.r j) x y
  remainder : ∀ x y, F x = F y → x-y =
    (∑ j, (H.D j:ℤ)*change (H.D j) (H.r j) x y) +
      (∑ i, (H.D₀ i:ℤ)*change (H.D₀ i) (H.r₀ i) x y) +
      (B:ℤ)*(x/(B:ℤ)-y/(B:ℤ))

namespace Cut
variable {H : Family J I M N} (Z : H.Cut F B)
include Z

theorem split (he : ∀ x ∈ S, F (A.here x) = F (A.there x))
    (z : ℤ) (x : ℕ) (hx : x ∈ S) :
    (x:ℤ) = A.reduced B z ⬝ᵥ A.code x +
      (∑ j, (H.D j:ℤ)*A.changeAt (H.D j) (H.r j) x) +
      ∑ i, (H.lowPlace B i:ℤ)*A.low H.D₀ H.r₀ B z i x := by
  rw [Fintype.sum_sum_type]
  simp only [lowPlace,Match.low,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
  have hh := Z.remainder _ _ (he x hx)
  have ht := A.corrected B z x
  unfold Match.changeAt
  unfold change Digits.read at hh
  omega

theorem low_bound (x₀ : ℕ) (hw : ∀ x ∈ S, ((x:ℤ)-x₀).natAbs ≤ B)
    (A : Match S k M) (i : I ⊕ Unit) (x : ℕ) (hx : x ∈ S) :
    |A.low H.D₀ H.r₀ B ((x₀:ℤ)/B) i x| ≤ (H.lowRadix i:ℤ) := by
  rcases i with i | _
  · exact A.change_bound (H.pos i) _ x
  · exact A.center_bound Z.pos hx (hw _ hx)

end Cut
end Family
end
end Erdos1183.Trajectory
