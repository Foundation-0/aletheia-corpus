import Erdos1183.TerminalFlavor

/-! Assembly of the three vote outcomes at the actual address. -/

namespace Erdos1183.Terminal.Run
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {B H N C l n : ℕ} {F : Profile B} {A : Tree.Compare.Clock.Setup F}
variable {P : World} {r : Address} {S X : Finset ℕ} {w : ℕ → Bool} {b : Bool}

theorem TinyFree.actual (h : A.Scales H r.n)
    (hb : ∀ y ∈ r.shifts, A.Brief r.n (colour w b (r.x+y) r.n)) :
    TinyFree A r.n (r.sites w b) := by
  intro d hd a ha
  let k := lg r.n / A.heavy.A
  by_contra! hl
  have hs : 2*k*d ≤ r.n := (Nat.mul_le_mul_left (2*k) hl.le).trans h.heavy.tiny
  have hx : a+k*d ∈ r.sites w b := ha (mem_row.mpr ⟨k,by omega,rfl⟩)
  obtain ⟨y,hy,j,hj,he⟩ := Address.region_mem.mp (mem_filter.mp hx).1
  obtain ⟨z,hz⟩ := midpoint (a := a) (z := r.x+y)
    (fun _ h => (mem_filter.mp (ha h)).2) hs (by unfold k at he; omega) (by unfold k at he; omega)
  exact hl.not_ge (Many.SmallFree.mono (hb y hy) (A.peakSize_stop _) d hd z hz)

theorem Lines.actual (h : Lines A P l r.n X) :
    ∃ J, ∃ t : A.Moment P.H r.n J, Tree.Compare.Clock.Setup.Rows
      (r := r) t P.kit P.top X := by
  obtain ⟨t,h⟩ := h
  exact ⟨_,t,h.active,h.stop,h.extra,h.grid,h.far⟩

theorem lines_of_pass (hg : Anchor.Guarded P S X (idx n-C) (upper N n))
    (ht : TinyFree A n X)
    (hp : ∀ f i, ValidFlavor P C f i n → ¬ Bad A P S N C b f i n X) :
    Lines A P (idx n-C) n X := by
  have hs : Plots A P (idx n-C) n X := by
    by_contra h
    exact hp .seed _ rfl h
  have hc : ∀ i, idx n-C ≤ i → i ≤ idx n+3 → Crowds P (idx n-C) i n X := by
    intro i hi hu
    by_contra h
    exact hp .anchor i ⟨hi,hu⟩ ⟨hg,h⟩
  by_contra h
  exact hp .mixed _ rfl ⟨hg,ht,hs,hc,h⟩

end
end Erdos1183.Terminal.Run
