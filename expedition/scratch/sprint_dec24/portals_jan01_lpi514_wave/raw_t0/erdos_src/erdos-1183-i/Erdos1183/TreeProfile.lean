import Erdos1183.TreeParams

/-! Choose reciprocals once, in the order dictated by the two
independent overlap and omission estimates. No limit comparison
between variable exponents is used. -/

namespace Erdos1183.Tree.Dyadic
open Terminal

variable {m n B d e k t : ℕ}

def units (m d : ℕ) := m/d+1

theorem units_pos (m d : ℕ) : 0 < units m d := Nat.zero_lt_succ _

theorem units_low (hd : 0 < d) (m : ℕ) : m+1 ≤ d * units m d :=
  Nat.lt_mul_div_succ m hd

theorem units_high (hm : d ≤ m) (t : ℕ) : d * (units m d + t) ≤ (2+t)*m := by
  unfold units
  rw [Nat.mul_add,Nat.mul_succ,Nat.add_mul,Nat.mul_comm t]
  exact Nat.add_le_add (by have := Nat.mul_div_le m d;omega) (Nat.mul_le_mul_right _ hm)

theorem units_pay (hd : 0 < d) (hm : d ≤ m) (hk : k*(2+t) ≤ d) :
    k * (units m d + t) ≤ m := by
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left k (units_high hm t)).trans
    (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ hk)

theorem units_fit (hd : 0 < d) (he : 0 < e) (hm : d ≤ m) (hk : e*k*(2+t) ≤ d) :
    k * (units m d + t) ≤ units m e := by
  apply Nat.le_of_mul_le_mul_left _ he
  rw [← Nat.mul_assoc]
  exact (units_pay hd hm hk).trans ((Nat.le_succ _).trans (units_low he _))

theorem units_lt (hd : 0 < d) (he : 0 < e) (hm : d ≤ m) (hk : e*k*2 ≤ d) :
    k * units m d ≤ units m e :=
  units_fit (t := 0) hd he hm hk

theorem units_mono (hd : 0 < d) (h : d ≤ e) (m : ℕ) : units m e ≤ units m d :=
  Nat.succ_le_succ (Nat.div_le_div_left h hd)

theorem units_many (hd : 0 < d) (hm : k*d ≤ m) : k ≤ units m d :=
  ((Nat.le_div_iff_mul_le hd).mpr hm).trans (Nat.le_succ _)

theorem units_power (hd : 0 < d) (hm : (4*d)*d ≤ m) :
    2*m+1 ≤ 2^(units m d) := by
  have h := units_many hd hm
  have h' : 4 ≤ units m d := by omega
  refine le_trans ?_ (square_le_two_pow h')
  have hh := (Nat.mul_le_mul_left 2 (units_low hd m))
  rw [← Nat.mul_assoc] at hh
  exact le_trans (by omega : 2*m+1 ≤ 2*d*units m d)
    (Nat.mul_le_mul_right _ (by omega))

structure Profile (B : ℕ) where
  U : ℕ
  G : ℕ
  c : ℕ
  X : ℕ
  Y : ℕ
  R : ℕ
  stop : ℕ
  chain : 144 ≤ U ∧ U ≤ G ∧ G ≤ c ∧ c ≤ X ∧ X ≤ Y ∧ Y ≤ R ∧ R ≤ stop
  outer : 144*2^17*2 ≤ U
  gain : 144*2^20*14 ≤ G
  row : 24*sliceBase B U*3 ≤ G
  ratio : G*1024*2 ≤ c
  inner : c*2^17*2 ≤ X
  carry : c*c*2 ≤ X
  reject : c*2^20*14 ≤ Y
  starts : 24*sliceBase B X*3 ≤ Y
  slack : Y*4*2 ≤ R
  cut : 16*sliceBase B R ≤ stop

theorem profile_exists (B : ℕ) : Nonempty (Profile B) := by
  let U := 144*2^17*2
  let G := max U (max (144*2^20*14) (24*sliceBase B U*3))
  let c := max G (G*1024*2)
  let X := max c (max (c*2^17*2) (c*c*2))
  let Y := max X (max (c*2^20*14) (24*sliceBase B X*3))
  let R := max Y (Y*4*2)
  let stop := max R (16*sliceBase B R)
  exact ⟨⟨U,G,c,X,Y,R,stop,⟨by decide,le_max_left _ _,le_max_left _ _,
    le_max_left _ _,le_max_left _ _,le_max_left _ _,le_max_left _ _⟩,
    le_rfl,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),le_max_right _ _,
    (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _),
    le_max_right _ _,le_max_right _ _⟩⟩

end Erdos1183.Tree.Dyadic

