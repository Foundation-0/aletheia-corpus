import Erdos1183.TerminalBandNormal

/-! Reversed high case. Only the selected source ideals carry a
high-weight requirement. All independent active ideals are counted. -/

namespace Erdos1183.Terminal.Run
open Finset Giant
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {σ : Scope} {R : Plan} {S : Finset ℕ}
variable {a h i A k loss : ℕ} {C : Cuts} {W : Finset (Finset β)}

def sourceBands (W : Finset (Finset β)) (cw : β → ℕ) (h i : ℕ) :=
  W.filter (High cw (2^i) h)

theorem BandInputs.source_bill (H : BandInputs R σ C i h wt cw U S a A)
    (hk : 3*R.base ≤ k) (hl : R.err ≤ loss)
    (hr : ((σ.N+weight cw univ:ℕ):ℤ) ≤ M*σ.N) (J : Tree.Extension α)
    (hh : 0 < h) (hi : i ∈ C.bands) (W : Finset (Finset β)) :
    C.incomingBill J wt (sourceBands W cw h) k loss i ≤
      σ.bill (R.charge σ) (Fintype.card ι) R.gain :=
  H.incoming_normal hk hl hr J hh hi (fun _ _ _ hv => (mem_filter.mp hv).2)

omit [Fintype β] in
theorem source_cover (hc : ∀ I ∈ W, ∃ d, 0 < d ∧ Rich cw d h I ∧ Nat.log 2 d ∈ C.bands) :
    W ⊆ C.bands.biUnion (sourceBands W cw h) := by
  intro I hi
  obtain ⟨d,hd,hr,hb⟩ := hc I hi
  exact mem_biUnion.mpr ⟨_,hb,mem_filter.mpr ⟨hi,d,(band_log hd).1,(band_log hd).2,hr⟩⟩

omit [Fintype β] in
theorem incoming_of_bands (J : Tree.Extension α) (wt : α → ℕ)
    (err price : ℕ → ℕ)
    (hc : ∀ I ∈ W, ∃ d, 0 < d ∧ Rich cw d h I ∧ Nat.log 2 d ∈ C.bands)
    (hp : ∀ i ∈ C.bands, C.incomingBill J wt (sourceBands W cw h) k (err i) i ≤ price i) :
    W.card*(ideals α).card ≤ (∑ i ∈ C.bands, price i) +
      (∑ i ∈ C.bands, C.size (weight wt univ) i*err i) + (C.gap+1)*(k*weight wt univ) := by
  exact (C.incoming_total J wt _ k err (source_cover hc)).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (sum_le_sum hp) _) _)

end
end Erdos1183.Terminal.Run
