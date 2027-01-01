import Erdos1183.TreeLocalBase

/-! The data supplied on an unpriced carry stop. A single set of
band tests suffices for every induced incoming interval. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Giant Terminal.Run Remote Incoming
open scoped Classical BigOperators
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
    {U : Erdos1183.Angle.Frame ι M key}
variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {Q : Node α} {wt : α → ℕ} {P : Recipe}
    {h g j k s A d a : ℕ} {I : Finset ↥Q.carry}

structure Evidence (H : P.Valid) (Q : Node α) (wt : α → ℕ)
    (U : Erdos1183.Angle.Frame ι M key) (A : ℕ) : Prop where
  node : P.N = Q.length wt
  gap : P.gap ≤ P.w
  geometry : P.Geometry U
  pos : ∀ x, 0 < wt x
  shifts : (Q.shifts wt).card ≤ P.F
  lower : ∀ d, 0 < d → d ≤ P.Q*Q.length wt → ∀ b,
    row b d (2*P.b) ⊆ Q.places wt → 2^P.lower ≤ d
  inputs : ∀ i, ∀ hi : i ∈ P.bands, BandInputs (P.plan i) (H.scope hi) H.cuts i (2*P.b)
    (Q.subwt wt) (Q.carrywt wt) U (Q.places wt) Q.base A
  cross : ∀ i, ∀ hi : i ∈ P.bands, CrossTests (P.plan i) (H.scope hi) (Q.places wt) key

namespace Evidence
variable {H : P.Valid} (E : Evidence H Q wt U A)
include E

theorem items : Fintype.card ↥Q.carry ≤ P.F :=
  (Nat.le_succ _).trans ((Q.carry_le E.pos).trans E.shifts)

theorem norm : P.N = weight (Q.subwt wt) univ + 1 := by
  rw [E.node,Q.subwt_full]
  rfl

theorem reversal : Reversal Q wt P.Q P.b (diameter P) P.coefficient := by
  refine ⟨H.checked E.norm (by rw [E.node]) (span_room E.items) E.lower ?_⟩
  exact fun i hi _ _ D hr => H.permitted E.geometry hi (E.inputs i hi) D hr

theorem contains (hd : 0 < d) (hs : d ≤ P.Q*Q.length wt)
    (hp : Rich (Q.carrywt wt) d (2*P.b) I) : Nat.log 2 d ∈ P.bands := by
  have hr (K : Finset ↥Q.carry) (hk : IsIdeal K) :
      Q.base + weight (Q.carrywt wt) K ∈ Q.places wt := by
    simpa only [weight,sum_empty,Nat.add_zero] using
      (Q.placed wt ∅ K (fun _ _ _ hy => (notMem_empty _ hy).elim) hk)
  obtain ⟨G,hG,hg⟩ := hp
  exact H.include_band (E.lower d hd hs _ (hG.cube.row_shift hr hg)) (by rw [E.node];exact hs)

theorem budget (hh : h ≤ P.F) : h*Q.length wt ≤ diameter P := by
  rw [← E.node]
  exact Nat.mul_le_mul_right _ (hh.trans (Nat.le_self_pow (by decide : 5 ≠ 0) _))

theorem interim (u : ShortShare Q wt P.Q h P.b g j s k)
    (hh : h ≤ P.F) (hr : 2^(bits g j+2) ≤ P.F) : Q.score ≤ P.F^4*Q.length wt := by
  refine (u.crude E.reversal (E.budget hh)).1.trans ?_
  rw [pow_succ' P.F 3]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hr (coefficient_bound H E.gap))

end Evidence

theorem distant_row (H : P.Valid) (u : ShortShare Q wt P.Q h P.b g j s k)
    (hn : ¬ ShortShare.Clustered Q wt P.Q h P.b s (diameter P)) (a : ℕ) :
    ∃ y e, 0 < e ∧ row y e (2*P.b) ⊆ bases Q wt ∧ Far P a (y+2*P.b*e) := by
  have hv : ∃ I ∈ Incoming.all (Q.carrywt wt) P.Q h P.b s,
      Far P a (Q.base + weight (Q.carrywt wt) I) := by
    by_contra! hf
    apply hn
    intro I hi J hj
    have h₁ := hf I hi
    have h₂ := hf J hj
    have h₃ := twice H
    unfold Far at h₁ h₂
    omega
  obtain ⟨K,hK,hf⟩ := hv
  obtain ⟨_,e,he,_,hp⟩ := mem_targets.mp (u.toBatch.toLimits.included hK)
  obtain ⟨y,hy,hy'⟩ := peaks_row hp (named Q wt)
  exact ⟨y,e,he,hy,hy'.symm ▸ hf⟩

end
end Erdos1183.Tree.Compare
