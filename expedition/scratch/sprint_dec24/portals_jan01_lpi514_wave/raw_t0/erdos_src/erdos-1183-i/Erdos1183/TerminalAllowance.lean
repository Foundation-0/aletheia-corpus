import Erdos1183.TerminalFlavor

/-! Quantitative reserves for polynomial lists of tests and the direct
quote on the fair and full keys. -/

namespace Erdos1183.Terminal.Run
open Finset Growth Growth.Time Growth.Design Word Near.Schedule Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {Ω : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
variable {U S : Finset ℕ} {P : World} {c D k n i l : ℕ}

theorem FixedMixed.samples (hp : P.shift = 0) (hu : U ⊆ S) (hl : idx n ≤ 2*l)
    (h : ∀ a : FixedMixed P S l, μ.P {ω | ω ∈ E ∧ a.Y ⊆ X ω} ≤ a.price) :
    Samples μ E X U (Anchor.fair P l) (fullRead P l) (epoch P.B l) (rowLimit n) := by
  refine ⟨fun _ _ e => Layout.w_plus e _ _,?_⟩
  intro Y hy hw hv Z hz hg
  have he : P.phase.slow (epoch P.B l) = fun x : ℕ => fullRead P l x := by
    funext x
    simp only [Phase.slow,Phase.exacted,Phase.place,World.phase,epoch_idem,
      hp,zero_add,fullRead,World.book]
  have hf : P.refined l = fun x : ℕ => Anchor.fair P l x := by
    funext x
    simp only [World.refined,World.atPos,Phase.place,World.phase,hp,zero_add,Anchor.fair]
  exact h ⟨Y,Z,hy.trans hu,hw.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    he.symm ▸ hv,hz,hf.symm ▸ hg⟩

def rowTax (D c : ℕ) := D+256*c
def bill (D c n : ℕ) := rowExponent (rowTax D c) n

theorem bill.expand (D c n : ℕ) : bill D c n = (D+256*c+256)*(lg n+1) := rfl

theorem bill.cover (hk : k ≤ 256*c+256) (D n : ℕ) :
    n^k*n^D ≤ 2^bill D c n := by
  rw [← pow_add,bill.expand,mul_comm, pow_mul]
  exact (Nat.pow_le_pow_left (lg_hi n).le _).trans (Nat.pow_le_pow_right (by positivity) (by omega))

theorem Costs.conclude {T : Ω → Prop} {a : ℕ}
    (h : Costs μ E (bill D c n) a T) (he : ∀ ω ∈ E, ¬ T ω)
    (hn : 0 < n) (ha : a ≤ n^k) (hk : k ≤ 256*c+256) :
    μ.P E ≤ 1/(n:ℝ)^D := by
  have hμ : μ.P E*2^bill D c n ≤ (a:ℝ) :=
    (mul_le_mul_of_nonneg_right
      (μ.P_mono (B := {ω | ω ∈ E ∧ ¬ T ω}) (fun ω hx => ⟨hx,he ω hx⟩))
      (by positivity)).trans h
  have hcover : a*n^D ≤ 2^bill D c n := (Nat.mul_le_mul_right _ ha).trans (bill.cover hk D n)
  generalize bill D c n = q at hμ hcover
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos (by norm_num : (0:ℝ) < 2) q)
  rw [one_mul,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hμ (by positivity)).trans ?_
  exact_mod_cast hcover

theorem local_pad (hn : 32 ≤ n) (hi : i ≤ idx n+3) : Time.pad i ≤ n^2 := by
  have hL : 0 < lg n := lt_of_lt_of_le (by decide : 0 < lg 32) (lg_mono hn)
  have hh : 2^idx n ≤ n := (lg_lo hL).trans (Nat.log_le_self 2 n)
  unfold Time.pad
  calc
    _ ≤ 4*2^(idx n+3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)
    _ = 32*2^idx n := by rw [pow_add]; ring
    _ ≤ n^2 := (Nat.mul_le_mul hn hh).trans_eq (by rw [sq])

end
end Erdos1183.Terminal.Run
