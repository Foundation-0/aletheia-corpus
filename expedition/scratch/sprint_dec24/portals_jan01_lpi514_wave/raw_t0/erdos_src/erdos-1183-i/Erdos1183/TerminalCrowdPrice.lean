import Erdos1183.TerminalAllowance
import Erdos1183.TerminalNamedRows

/-! Uniform reserve for the common-letter crowd tests. -/

namespace Erdos1183.Terminal.Run
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {Ω : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
variable {U S : Finset ℕ} {P : World} {c D C k n i N l : ℕ}

theorem square_add (hn : 2 ≤ n) : n^2+1 ≤ n^3 := by
  have : 0 < n^2 := pow_pos (by omega) _
  have hh := Nat.mul_le_mul_left (n^2) hn
  rw [pow_succ n 2]
  omega

theorem namedRows.polynomial (hn : 2 ≤ n) (hu : U.card ≤ n^c) :
    (namedRows U n).card ≤ n^(c+9) := by
  refine (namedRows.card U n).trans ?_
  rw [pow_add,show n^9 = (n^3)^3 by ring]
  exact Nat.mul_le_mul hu (Nat.pow_le_pow_left (square_add hn) _)

structure AnchorRoom (H τ C D c n : ℕ) : Prop where
  large : 32 ≤ n
  late : τ < idx n-C
  exponent : bill D c n ≤ 2^(4*(idx n-C))
  ready : ∀ i, idx n-C ≤ i → ∀ P : World, P.H = H → Anchor.Ready P i 32

theorem anchor_room (H τ C D c : ℕ) : ∀ᶠ n in atTop, AnchorRoom H τ C D c n := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (Anchor.ready H (by decide : 0 < 32))
  have ht : Tendsto idx atTop atTop := lg_large.comp lg_large
  filter_upwards [eventually_ge_atTop 32,
    ht.eventually (eventually_ge_atTop (τ+a+4*C+D+256*c+257))] with n hn hi
  refine ⟨hn,by omega,?_,fun i h => ha i (by omega)⟩
  have hh : D+256*c+256 ≤ 2^idx n :=
    le_trans (by omega : D+256*c+256 ≤ idx n) (Nat.lt_two_pow_self).le
  rw [bill.expand]
  refine (Nat.mul_le_mul hh (Nat.succ_le_of_lt (lg_hi (lg n)))).trans ?_
  rw [← pow_add]
  change 2^(idx n+(idx n+1)) ≤ _
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem anchor_price (h : AnchorRoom P.H P.B C D c n)
    (hf : Anchor.Field P S U n (idx n-C) (idx n+3))
    (hi : idx n-C ≤ i) (hi' : i ≤ idx n+3)
    (hu : U.card ≤ n^c) (hx : ∀ ω ∈ E, X ω ⊆ U)
    (hp : ∀ a : FixedAnchor P S i, μ.P {ω | ω ∈ E ∧ a.sites ⊆ X ω} ≤ a.price)
    (hg : ∀ ω ∈ E, Anchor.Guarded P S (X ω) (idx n-C) (upper N n))
    (hb : ∀ ω ∈ E, ¬ Crowds P (idx n-C) i n (X ω)) :
    μ.P E ≤ 1/(n:ℝ)^D := by
  have hn := h.large
  have hh := hf.crowds hi hi' (local_pad hn hi') (h.ready i hi P rfl)
    (FixedAnchor.quote hp hf.collar.inside)
    (h.exponent.trans (Nat.pow_le_pow_right (by decide) (by omega))) hx
    (fun ω hω => (hg _ hω).restrict (le_max_left ..))
  refine hh.conclude hb (by omega) (k := (c+9)+(3+c)) ?_ (by omega)
  rw [pow_add,pow_add n 3 c]
  exact Nat.mul_le_mul (namedRows.polynomial (by omega) hu) (Nat.mul_le_mul (square_add (by omega)) hu)

end
end Erdos1183.Terminal.Run
