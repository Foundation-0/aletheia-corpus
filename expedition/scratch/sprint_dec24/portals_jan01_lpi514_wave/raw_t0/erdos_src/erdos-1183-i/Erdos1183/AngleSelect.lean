import Erdos1183.AngleMargin

/-! Construct an angular regime from a selected slow block. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}

open Erdos1183.Row

variable {a M L w R z : ℕ} [NeZero R] {banned : Finset ℕ}

open Erdos1183.Angle

theorem Data.regime (U : Data a m L w R banned)
    (ha : 4 ≤ a) (hm : 6 ≤ m) (hL : 0 < L)
    (hmz : 12*M^4 < z) (hza : z ≤ a) (hM : 0 < M) (hl : 2*m*L^2 ≤ z)
    (hw : (4*w)^4 ≤ U.q) (hwide : 3*M*L ≤ w)
    {Z : ℕ} (hZ : 6*M^2*(1+2*M*Z) < z) :
    Regime U.choice M U.q L (U.B z) (U.C z) ((Z:ℤ)*U.B z) w
      (gapSize (radix U.prime) U.q w m) := by
  have hq := (Nat.le_self_pow (by decide : 100 ≠ 0) a).trans U.qlow
  have hq' : 4 ≤ U.q := ha.trans hq
  have ht := U.regular (by omega) (by omega) hL hmz hza hM hl
  have hp := U.estimate (by omega) (by omega) (by omega) hza
  have h2 : z^2 ≤ U.q := (Nat.pow_le_pow_left hza 2).trans
    ((Nat.pow_le_pow_right (by omega : 0 < a) (by decide : 2 ≤ 100)).trans U.qlow)
  have hh := angle_margins (z := z) (Z := Z) ht (by exact_mod_cast hp.wide)
    (by exact_mod_cast h2) (by exact_mod_cast hp.fine_bound) (by exact_mod_cast hZ)
  obtain ⟨h1,h2',h3⟩ := hh
  have hwe : L ≤ w := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3*M)).trans hwide
  have hw' := hL.trans_le hwe
  have hk : 0 < U.q*(4*w)^m := by positivity
  have hs := gap_square hk (wide_room hq' hm hw (fun i => (U.narrow i).1))
  refine ⟨ht.toTame,by exact_mod_cast hwide,?_,?_,Nat.div_le_self _ _,
    h3.trans (by exact_mod_cast hs),h1,h2'⟩
  · intro x hx hu
    have hn := U.certified.wide x hx (hu.to_short (by exact_mod_cast hwide))
    rw [← Int.natCast_natAbs]
    exact_mod_cast hn
  · intro x y he hn
    have hf : 2*(U.B z:ℤ) < radix U.prime := by
      nlinarith only [ht.fine,ht.mpos,ht.bpos]
    obtain ⟨d,hd,hb,hd',_⟩ := Data.phase_gap hL hwe ht.bpos hf he hn
    let v := delta (radix U.prime) (phaseNum U.choice*x) (phaseNum U.choice*y)
    have hv : |v| ≤ (U.B z : ℤ) := delta_bound ht.bpos (same_phase he)
    have hv' : d = v := by
      apply sub_eq_zero.mp
      apply cast_zero_small (P := radix U.prime)
      · unfold v
        rw [Int.cast_sub,hd,delta_cast]
        push_cast; ring
      · exact (abs_sub _ _).trans_lt ((add_le_add hb hv).trans_lt (by omega))
    change _ < |v|
    rw [← hv',← Int.natCast_natAbs]
    exact_mod_cast hd'

end
end Erdos1183.Slot
