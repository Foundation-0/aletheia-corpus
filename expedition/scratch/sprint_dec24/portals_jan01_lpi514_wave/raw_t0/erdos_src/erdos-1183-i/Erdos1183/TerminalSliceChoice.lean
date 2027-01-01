import Erdos1183.TerminalSliceBits
import Mathlib.Tactic.Ring

/-! Explicit numerical choices making the clean fixed-time cost
smaller than an arbitrary prescribed positive fraction of log size. -/

namespace Erdos1183.Terminal

def sliceStart (B c : ℕ) := 512*c*B
def sliceRate (B c : ℕ) := 20*c*(3*sliceStart B c+25)
def sliceFactor (B c : ℕ) := 2*B*sliceRate B c
def sliceBase (B c : ℕ) := sliceRate B c * sliceFactor B c

variable {k c B C u v n Z d L r m b : ℕ}

theorem square_le_two_pow (h : 4 ≤ k) : k*k ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have := Nat.mul_le_mul_right k hk
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    omega

theorem slice_start_large (hc : 0 < c) (hB : 0 < B) (hk : k = sliceStart B c) :
    2*c*((2+4*(2*k+4)*6)*B) ≤ 2^k := by
  have h1 : 4 ≤ k := by
    have h' := Nat.le_mul_of_pos_right (512*c) hB
    have h'' := Nat.le_mul_of_pos_right 512 hc
    rw [hk,sliceStart]
    omega
  calc
    _ = (2*(2+4*(2*k+4)*6))*(c*B) := by ring
    _ ≤ (512*k)*(c*B) := Nat.mul_le_mul_right _ (by omega)
    _ = k*k := by
      conv_rhs => rhs; rw [hk,sliceStart]
      ring
    _ ≤ 2^k := square_le_two_pow h1

theorem slice_tail_bound (hb : (n+1)^2*(Z+1) ≤ d) :
    1+4*((n-k)*maskLoss Z n) ≤ 21*d := by
  have hs : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hn : n ≤ (n+1)^2 := by
    rw [sq]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have he : (n-k)*maskLoss Z n ≤ (n+1)^2*(2*Z)+3*n := by
    rw [maskLoss,Nat.mul_add]
    exact Nat.add_le_add (by rw [← Nat.mul_assoc,sq]
                             exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      (by rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_right _ (by omega))
  rw [Nat.mul_add,mul_one] at hb
  rw [show (n+1)^2*(2*Z) = 2*((n+1)^2*Z) by ring] at he
  omega

theorem slice_mask_bound (hd : d ≤ m) (hB : 0 < B) (hl : L ≤ B*m)
    (hk : 2*c*((2+4*(2*k+4)*6)*B) ≤ 2^k) :
    2*c*((2*L)/2^k+4*maskPotential d L k) ≤ m := by
  have hm : m ≤ B*m := Nat.le_mul_of_pos_left _ hB
  have hh : 4*d+2*L ≤ 6*(B*m) := by omega
  have hn : 2^k*((2*L)/2^k+4*maskPotential d L k) ≤ (2+4*(2*k+4)*6)*B*m := by
    unfold maskPotential
    rw [Nat.mul_add,mul_left_comm (2^k) 4]
    calc
      _ ≤ 2*L+4*((2*k+4)*(4*d+2*L)) := Nat.add_le_add (Nat.mul_div_le _ _)
        (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
      _ ≤ 2*(B*m)+4*((2*k+4)*(6*(B*m))) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hl)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh))
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < (2:ℕ)) (n := k))
  rw [mul_left_comm _ (2*c)]
  exact (Nat.mul_le_mul_left _ hn).trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hk)

theorem slice_bits_bound (hb : (n+1)^2*(Z+1) ≤ d)
    (hd : 2*c*(3*k+25)*d ≤ m) (hc : 0 < c) (hB : 0 < B)
    (hl : L ≤ B*m) (hk : k = sliceStart B c) (hr : m ≤ c*r) :
    sliceBits (2*L) d L Z k n ≤ r := by
  have hd' : d ≤ m := (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.mul_pos (by decide) hc) (by omega))).trans hd
  have hm := slice_mask_bound hd' hB hl (slice_start_large hc hB hk)
  have he : sliceBits (2*L) d L Z k n ≤
      (3*k+25)*d+((2*L)/2^k+4*maskPotential d L k) := by
    have := slice_tail_bound (k := k) hb
    unfold sliceBits
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 k,Nat.mul_assoc 3 k]
    omega
  refine he.trans (Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (by decide : 0 < (2:ℕ)) hc))
  rw [Nat.mul_add,← Nat.mul_assoc (2*c)]
  exact (Nat.add_le_add hd hm).trans (by rw [Nat.mul_assoc]; omega)


theorem slice_base_bounds (hB : 0 < B) (hc : 0 < c)
    (hC : C = sliceFactor B c) (hv : v = sliceBase B c) :
    1 ≤ C ∧ 0 < v ∧ B*v*2 ≤ C*C ∧
      2*(2*c*(3*sliceStart B c+25))*(4*C+1) ≤ v := by
  have hr : 0 < sliceRate B c :=
    Nat.mul_pos (Nat.mul_pos (by decide) hc) (by unfold sliceStart; omega)
  have hC1 : 1 ≤ C := by
    rw [hC,sliceFactor]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hB) hr
  have he : v = sliceRate B c * C := by rw [hC,hv,sliceBase]
  refine ⟨hC1,he.symm ▸ Nat.mul_pos hr hC1,?_,?_⟩
  · rw [he,hC,sliceFactor]
    exact le_of_eq (by ring)
  · calc
      _ ≤ 2*(2*c*(3*sliceStart B c+25))*(5*C) := Nat.mul_le_mul_left _ (by omega)
      _ = v := by rw [he,sliceRate]; ring

theorem slice_aux (hv : 0 < v) (hm : v ≤ m) :
    ∃ b, m ≤ v*b ∧ v*b ≤ 2*m := by
  refine ⟨m/v+1,?_,?_⟩
  · exact (Nat.lt_mul_div_succ m hv).le
  · rw [Nat.mul_succ]
    have := Nat.mul_div_le m v
    omega

variable {K p M T B' i D : ℕ}

theorem slice_scale (hB : 0 < B) (hc : 0 < c) (hr : m ≤ c*r)
    (hg : GridScale M T L B' i) (hl : L ≤ B*m)
    (hz : gridLoss i D T ≤ L)
    (hslow : (n+1)^2*(gridLoss i D T+1)*sliceBase B c ≤ m)
    (hn : sliceStart B c ≤ n) (hK : K ≤ spanAt (2*n))
    (hprod : ProductBound (splitGap (2*n)+1) (2*L+1) p D) :
    ∃ d C b, SliceScale (2*L) K p M T L B' i D (2*sliceStart B c) (2*n) d C (2*b) ∧
      m ≤ sliceBase B c*b ∧ sliceCost (2*L) d i D T L (2*sliceStart B c) (2*n) ≤ 2^r := by
  let v := sliceBase B c
  let C := sliceFactor B c
  let Z := gridLoss i D T
  obtain ⟨hC,hv,hv1,hv2⟩ := slice_base_bounds hB hc (C := C) (v := v) rfl rfl
  have hp : 0 < (n+1)^2*(Z+1) := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)
  obtain ⟨b,hb,hb'⟩ := slice_aux hv ((Nat.le_mul_of_pos_left _ hp).trans hslow)
  have hZ : (n+1)^2*(Z+1) ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ hv
    exact hslow.trans (by rw [Nat.mul_comm]; exact hb)
  have hle : Z ≤ b :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))).trans hZ)
  let d := (4*C+1)*b
  have hd : 4*C*b+b = d := by unfold d; ring
  have hroom : 2*L ≤ (d-Z)*C := by
    calc
      _ ≤ 2*(B*(v*b)) := Nat.mul_le_mul_left _ (hl.trans (Nat.mul_le_mul_left _ hb))
      _ = B*v*2*b := by ring
      _ ≤ C*C*b := Nat.mul_le_mul_right _ hv1
      _ = C*b*C := by ring
      _ ≤ (d-Z)*C := Nat.mul_le_mul_right _ (by rw [Nat.mul_assoc] at hd; omega)
  have hpeaks : 2*(C*(2*b))+Z ≤ d := by
    rw [show 2*(C*(2*b)) = 4*C*b by ring]
    omega
  have hd' : 2*c*(3*sliceStart B c+25)*d ≤ m := by
    have hh := (Nat.mul_le_mul_right b hv2).trans hb'
    unfold d
    rw [Nat.mul_assoc (2*(2*c*(3*sliceStart B c+25))), Nat.mul_assoc 2 (2*c*(3*sliceStart B c+25))] at hh
    exact Nat.le_of_mul_le_mul_left hh (by decide)
  refine ⟨d,C,b,⟨hg,by omega,hprod,hK,Nat.mul_le_mul_left _ hn,hC,hroom,hpeaks⟩,hb,?_⟩
  exact (slice_cost_bits _ _ _ _ _ _ hn).trans (Nat.pow_le_pow_right (by decide)
    (slice_bits_bound (hZ.trans (by omega : b ≤ d)) hd' hc hB hl rfl hr))

end Erdos1183.Terminal
