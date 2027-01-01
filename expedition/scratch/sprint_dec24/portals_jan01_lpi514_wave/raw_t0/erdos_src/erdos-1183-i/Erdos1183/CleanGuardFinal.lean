import Erdos1183.CleanGuardPrice
import Erdos1183.BarrierGuarded
import Erdos1183.WorldInspection
import Erdos1183.TreeGuards

/-! A guard can fail on the full address only if one of its
translated copies already incurs the local guard charge. -/

namespace Erdos1183.World.Scan
open Finset Filter Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {B H a i j r D R N L m n t C x τ : ℕ} {F : Profile B}
    {A : Setup F} {v : Kit H} {P : World} {S : Finset ℕ}

open Erdos1183.Tree.Defect Law
variable {C₀ : ℕ} {r : Address}

theorem guard_window (z : P.State S C (t+1)) (h : P.Conditions C) (hc : 65 ≤ C)
    {ω : z.sample} (hω : 0 < z.law.mass ω) (hL : Address.Legal F N L r)
    (hp : ∀ j ∈ r.shifts, guardBill z N L B C₀ ω (r.x+j) r.n <
      (r.n:ℝ)^(exponent B+2)) :
    Lid.Window P S r.region t (idx r.n-C₀) (z.read ω) := by
  apply Lid.Endpoint.window z h.ready (by omega : 2*(4+1)+1 ≤ C) hω
  rintro ⟨y,hy,he⟩
  obtain ⟨j,hj,k,hk,rfl⟩ := Address.region_mem.mp hy
  have ha : ω ∈ guardHit z N L C₀ (r.x+j) r.n :=
    ⟨hL.enough,hL.inside j hj,r.x+j+k,mem_image.mpr ⟨k,mem_range.mpr hk,rfl⟩,he⟩
  have hh := hp j hj
  rw [guardBill,penalty,Law.ind_of_mem ha,mul_one] at hh
  exact lt_irrefl _ hh

theorem guards (z : P.State S C (t+1)) (h : P.Conditions C) (hc : 65 ≤ C)
    (hs : range (N+1) ⊆ S) (ht : idx (N+1)+3 < P.day (t+1))
    (hr : ∀ n ≥ L, GuardRoom B C₀ n) (A : Setup F) :
    A.Guards P S C₀ N L z.law (fun q => (z.read q).output P (P.day t))
      (guardBill z N L B C₀) := by
  refine ⟨guard_nn z N L B C₀,guard_fixed z hs hr,?_⟩
  intro ω hω r hL hp b
  have hi : idx r.n ≤ idx (N+1) := lg_mono (lg_mono hL.size)
  have hh : Terminal.Run.upper N r.n < P.day (t+1) := by
    unfold Terminal.Run.upper
    omega
  exact Barrier.guarded (guard_window z h hc hω hL hp) hh (filter_subset _ _)
    (fun _ hx => (mem_filter.mp hx).2)

end
end Erdos1183.World.Scan
