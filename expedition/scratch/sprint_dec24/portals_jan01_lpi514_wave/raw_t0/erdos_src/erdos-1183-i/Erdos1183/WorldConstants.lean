import Erdos1183.TreeStation
/-! Choose the profile, denominator, search size and collar in
order. All of these choices precede the ambient length. -/
namespace Erdos1183.World
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open scoped Classical
noncomputable section

variable {H B τ C L N U i n t : ℕ} {v : Kit H} {F : Profile B} {A : Setup F}

open Terminal Terminal.Neighbourhood Tree.Incoming
variable {C₀ D : ℕ}

def demand (F : Profile B) (D : ℕ) := D+256*(F.c+3)+256

structure Calibrated (A : Setup F) (D C₀ : ℕ) : Prop where
  legal : A.legal
  degree : 4*F.c+20 ≤ D
  heavy : 64*demand F D ≤ A.heavy.B
  width : 1024*demand F D*(F.stop+A.light.A+A.heavy.A+A.denom+1) ≤ A.k
  price : 256 ≤ A.C
  lightBase : A.C*(fibreCost A.k 1+1) ≤ A.light.base
  heavyBase : A.C*(fibreCost A.k 1+1) ≤ A.heavy.base
  reach : 64 ≤ C₀
  space : 1024*A.denom ≤ 2^C₀

theorem calibrate (F : Profile B) (hB : 64 ≤ B) (hd : 4*F.c+20 ≤ D) :
    ∃ (A : Setup F) (C₀ : ℕ), Calibrated A D C₀ := by
  let T := demand F D
  let V := 64*T
  have hp : 0 < V := by unfold V T demand; positivity
  let a := sliceBase B F.R
  let b := sliceBase V (stopRate F.stop)
  let d := 64*max a b + 2
  let k := 1024*T*(F.stop+a+b+d+1)
  let base := 256*(fibreCost k 1+1)
  let c := 1024*d+64
  let A := setup F (by omega) hp (show 2 ≤ d from Nat.le_add_left ..) k 256 base
  refine ⟨A,c,⟨hB,?_⟩,hd,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,Nat.le_add_left ..,?_⟩
  · exact Nat.le_add_right (64*max a b) 2
  exact (Nat.le_add_right (1024*d) 64).trans Nat.lt_two_pow_self.le

theorem Calibrated.ratio (h : Calibrated A D C₀) :
    2*(4*F.c+20+32) ≤ A.heavy.B := by
  refine le_trans ?_ h.heavy
  have := h.degree
  unfold demand
  omega

end
end Erdos1183.World
