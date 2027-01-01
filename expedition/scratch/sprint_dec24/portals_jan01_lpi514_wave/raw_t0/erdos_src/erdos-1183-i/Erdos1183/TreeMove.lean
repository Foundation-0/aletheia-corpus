import Erdos1183.TreeAngles

/-! A physical joint-reading match has a signed slope and a canonical
displacement. Its lifted strip is stable under small movements and
under integer coefficients from the source lines. -/

namespace Erdos1183.Tree.Angle
open Finset Row Slot
open scoped Classical BigOperators

structure Motion where
  g : ℤ
  d : ℤ
  deriving DecidableEq

namespace Motion
variable {r r' : Motion} {P D T : ℕ} {B E W H τ A b : ℤ}

def key (r : Motion) (D : ℕ) (τ : ℤ) : Key :=
  ⟨2*r.d,2*r.d*τ + D*r.d*r.g⟩

def test (r : Motion) (D : ℕ) (τ b A : ℤ) := ((r.key D τ).shifted A).scale b

structure Valid (r : Motion) (D T P : ℕ) (B : ℤ) : Prop where
  dpos : 0 < D
  ppos : 0 < P
  width : |r.d| ≤ B
  gap : (D : ℤ)*P ≤ |r.d| * T

theorem Valid.slope (hr : r.Valid D T P B) (hb : b ≠ 0) (hh : |b| ≤ H) (τ A : ℤ) :
    |r.d| ≤ |(r.test D τ b A).slope| ∧ |(r.test D τ b A).slope| ≤ H*(2*B) := by
  change |r.d| ≤ |b*(2*r.d)| ∧ |b*(2*r.d)| ≤ _
  rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
  have h1 : 1 ≤ |b| := by have := abs_pos.mpr hb; omega
  have h2 := hr.width
  constructor
  · exact (by linarith [abs_nonneg r.d] : |r.d| ≤ 2*|r.d|).trans
      (le_mul_of_one_le_left (by positivity) h1)
  · exact mul_le_mul hh (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity) (by omega)

theorem Valid.good (hr : r.Valid D T P B) (hb : b ≠ 0) (hh : |b| ≤ H)
    (hE : 0 ≤ E) (hgap : E + H*(2*B)*D ≤ W) (hw : W ≤ (D : ℤ)*P) (τ A : ℤ) :
    (r.test D τ b A).Good ((D:ℤ)*P) E W T D := by
  obtain ⟨h1,h2⟩ := hr.slope hb hh τ A
  have hd : 0 < (D : ℤ) := by exact_mod_cast hr.dpos
  have hp : 0 < (P : ℤ) := by exact_mod_cast hr.ppos
  have hu := mul_le_mul_of_nonneg_right h2 hd.le
  have hm := le_mul_of_one_le_right (abs_nonneg (r.test D τ b A).slope) (show 1 ≤ (D:ℤ) by omega)
  exact ⟨mul_pos hd hp,hr.gap.trans (mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg _)),
    by linarith only [hu,hm,hgap,hE],hw,by linarith only [hu,hgap]⟩

variable {m a L w R : ℕ} [NeZero R] {banned : Finset ℕ}
    {U : Data a m L w R banned} {x y x' y' : ℤ}

structure Witness (U : Data a m L w R banned) (D : ℕ) (B τ x y : ℤ) (r : Motion) : Prop where
  joint : Slot.joint U.choice L B ((x+τ)/D) = Slot.joint U.choice L B ((y+τ)/D)
  travel : r.g = (x+τ)/D - (y+τ)/D
  phase : (r.d : ZMod (radix U.prime)) = (phaseNum U.choice : ZMod (radix U.prime))*r.g
  small : |r.d| ≤ B
  large : gapSize (radix U.prime) U.q w m < r.d.natAbs
  away : gapSize (radix U.prime) U.q w m < r.g.natAbs
  hit : (r.key D τ).Fits ((D:ℤ)*radix U.prime) (3*D*B) y

theorem witness (hL : 0 < L) (hw : L ≤ w) (hb : 0 < B)
    (hp : 2*B < (radix U.prime : ℤ)) (hD : 0 < D)
    (he : joint U.choice L B ((x+τ)/D) = joint U.choice L B ((y+τ)/D))
    (hg : ¬(radix U.prime : ℤ) ∣ (x+τ)/D - (y+τ)/D) :
    ∃ r, Witness U D B τ x y r := by
  obtain ⟨d,hd,hs,hl,ha,hu⟩ := U.phase_gap hL hw hb hp he hg
  let g := (x+τ)/D - (y+τ)/D
  refine ⟨⟨g,d⟩,he,rfl,hd,hs,hl,ha,?_⟩
  have h1 : (y+τ)/D + g = (x+τ)/D := by unfold g; omega
  exact drift_lift (x := y) (A := τ) (g := g) hd hs
    (by exact_mod_cast hD) (by rw [h1]; exact hu)

theorem Witness.valid (h : Witness U D B τ x y r) (hD : 0 < D)
    (hs : D*radix U.prime ≤ (gapSize (radix U.prime) U.q w m + 1)*T) :
    r.Valid D T (radix U.prime) B := by
  refine ⟨hD,radix_pos U.isPrime,h.small,?_⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast hs.trans (Nat.mul_le_mul_right T h.large)

theorem Witness.unique (h : Witness U D B τ x y r)
    (h' : Witness U D B τ x' y' r') (hL : 0 < L) (hw : 2*L ≤ w)
    (hp : 2*B < (radix U.prime : ℤ))
    (hg : (r.g - r'.g).natAbs ≤ gapSize (radix U.prime) U.q w m) : r = r' := by
  rw [h.travel,h'.travel] at hg
  have he : r.g = r'.g := by
    rw [h.travel,h'.travel]
    exact U.gap_unique hL hw h.joint h'.joint hg
  have hd : r.d - r'.d = 0 := by
    apply cast_zero_small (P := radix U.prime)
    · rw [Int.cast_sub,h.phase,h'.phase,he,sub_self]
    · exact (abs_sub _ _).trans_lt ((add_le_add h.small h'.small).trans_lt
        (by rw [← two_mul]; exact hp))
  have hde := sub_eq_zero.mp hd
  cases r
  cases r'
  congr

end Motion
end Erdos1183.Tree.Angle
