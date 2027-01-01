import Erdos1183.TerminalLocalTariff
import Erdos1183.TerminalBoxBounds
import Erdos1183.TerminalShortSingle

/-! A single tariff for a vertical row supplies both the ordinary
bound and the three-run centre bound. The square law selects the
short fibre on each successful outcome. -/

namespace Erdos1183.Terminal.Run.LocalTariff
open Finset Angle Conic Giant Growth Growth.Time Word Neighbourhood
open scoped Classical
noncomputable section

variable {Ω β γ ι : Type*} [Fintype Ω] [Fintype ι] {μ : Law Ω} {E : Set Ω}
    {X : Ω → Finset ℕ} {G : ℤ → β} {W : ℤ → γ} {v : RunRow}
    {A : Finset ℕ} {R : Plan} {σ : Scope} {U : Layout}
    {M J L q F T B V d N k c a m b l r C : ℕ} {s : ℤ}

theorem short_one (h : LocalTariff μ E X A G W v M J L q F T B V d)
    (hb : B ≤ 2*max M σ.L) (hc : 34 ≤ C) (hf : C*(fibreCost k 1+1) ≤ R.base)
    (hp : R.rank ≤ F) (hd : 5*d ≤ 2*(v.gaps+1)) (hm : M < v.step)
    (hs : 2^64 ≤ v.gaps) (hw : Broad v.gaps N s) (frame : Angle.Frame ι s W)
    (he : BoxBounds U m l r k c b a) (hv : Bits v.gaps b)
    (ht : T = Layout.trialCost b c) (hu : V = Layout.poolCost b c)
    (h₀ : Costs μ E q 1 (fun ω => ∃ D : ShortFibre U (X ω) M m (back r) r k v,
      D.centers = boxCenters U r k c M v (X ω))) :
    Costs μ E q (1+(2*(M+2)+2*(M+2))) (fun ω =>
      Nonempty (ShortSingle U (X ω) M m (back r) r k C v R σ)) := by
  subst T V
  obtain ⟨h₁,h₂⟩ := he.options hv M
  have hr := h.rare hw frame hs hm h₂ h₁ hd
  apply (h₀.both (h.primary.both hr)).imply
  rintro ω _ ⟨⟨D,hD⟩,ho,hr⟩
  refine ⟨⟨D,?_,?_,hf⟩⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right (max M σ.L) hc)
    have hu := Nat.mul_le_mul_left (success (X ω) M [v]).card
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_succ v.gaps))
    exact hu.trans (ho.trans (by omega))
  · rw [hD,mul_assoc]
    have hw' : 2^v.gaps*R.rank ≤ strongCost v F :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_succ v.gaps))
        (hp.trans (Nat.le_self_pow (by decide) _))
    exact (Nat.mul_le_mul_left _ hw').trans
      (hr.trans (le_trans (by omega) (Nat.mul_le_mul_right (max M σ.L) hc)))

end
end Erdos1183.Terminal.Run.LocalTariff
