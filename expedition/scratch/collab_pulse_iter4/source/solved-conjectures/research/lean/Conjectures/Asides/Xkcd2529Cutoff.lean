import Conjectures.Asides.Xkcd2529Incidence
import Conjectures.Asides.Xkcd2529Log

/-! # A uniform cutoff for the moment calculation -/

namespace MarbleWalk.Approx
open Filter
noncomputable section

def root (n : ℕ) := Real.sqrt (Real.sqrt (Real.sqrt (Real.log n)))

def cutoff (n N : ℕ) := ⌊Real.log n / (4*Real.log 3*N)⌋₊

def order (z : ℝ) (k h : ℕ) := degree (cap k h) z (h+1)

structure Parameters (N k m : ℕ) (z : ℝ) : Prop where
  Npos : 0 < N
  kpos : 0 < k
  large : 2 ≤ z
  power : z^8 = Real.log (N*k:ℕ)
  room : 100000*(z^8)^2 ≤ Real.sqrt (N*k:ℕ)
  small : (N:ℝ) ≤ z^2
  upper : 4*Real.log 3*N*m ≤ z^8
  lower : z^8 ≤ 16*N*m

variable {N k m n : ℕ} {z : ℝ}

theorem root_power (hn : 0 < n) : (root n)^8 = Real.log n := by
  rw [show 8 = 2*2*2 by decide,pow_mul,pow_mul,root,
    Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast hn))]

theorem root_top : Tendsto root atTop atTop :=
  Real.tendsto_sqrt_atTop.comp <| Real.tendsto_sqrt_atTop.comp <|
    Real.tendsto_sqrt_atTop.comp log_nat_top

theorem ample : ∀ᶠ n : ℕ in atTop, 100000*((root n)^8)^2 ≤ Real.sqrt n := by
  filter_upwards [log_nat_top.eventually (eventually_ge_atTop 5000000),
    eventually_gt_atTop (0:ℕ)] with n hl hn
  change 5000000 ≤ Real.log n at hl
  have e := Real.pow_div_factorial_le_exp (Real.log n / 2) (by linarith) 3
  rw [Real.exp_half,Real.exp_log (by positivity)] at e
  norm_num [Nat.factorial] at e
  rw [root_power hn]
  linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (Real.log n)),sq_nonneg (Real.log n)]

theorem log_three : 1 ≤ 4*Real.log 3 ∧ 4*Real.log 3 ≤ 8 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<3 by norm_num)
  have e := Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)
  constructor <;> linarith

theorem eventually_parameters : ∀ᶠ n : ℕ in atTop, ∀ N k : ℕ, 0 < N → N*k = n →
    (N:ℝ) ≤ (root n)^2 → Parameters N k (cutoff n N) (root n) := by
  filter_upwards [ample,root_top.eventually (eventually_ge_atTop 2),eventually_gt_atTop (0:ℕ)]
    with n hr hz hn
  intro N k hN he hs
  subst n
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  let z := root (N*k)
  let c := 4*Real.log 3*N
  let m := cutoff (N*k) N
  have hc : 0 < c := mul_pos (lt_of_lt_of_le zero_lt_one log_three.1) (by positivity)
  have hp : z^8 = Real.log (N*k:ℕ) := root_power hn
  refine ⟨hN,hk,hz,hp,hr,hs,?_,?_⟩
  · have h : (m:ℝ) ≤ Real.log (N*k:ℕ) / c :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hc.le)
    rw [le_div_iff₀ hc] at h
    rw [hp,mul_comm (4*Real.log 3*N:ℝ)]
    exact h
  have hf : Real.log (N*k:ℕ) / c < m+1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hc,← hp] at hf
  have he : c ≤ 8*N := mul_le_mul_of_nonneg_right log_three.2 (by positivity)
  have hu : z^8 ≤ (m+1)*(8*N) := hf.le.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have h₁ : (2:ℝ) ≤ z := hz
  have hb : 16*(N:ℝ) ≤ z^8 := by
    have h₂ : (2:ℝ)^6 ≤ z^6 := pow_le_pow_left₀ (by norm_num) h₁ _
    have h₃ : 16 ≤ z^6 := by linarith
    exact (mul_le_mul h₃ hs (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  change z^8 ≤ 16*N*m
  linarith

namespace Parameters
variable (p : Parameters N k m z)
include p

theorem z_pos : 0 < z := by linarith [p.large]

theorem z_one : 1 ≤ z := by linarith [p.large]

theorem root_le : z^8 ≤ Real.sqrt (N*k:ℕ) := by
  have h := one_le_pow₀ p.z_one (n := 8)
  linarith [p.room,le_self_pow₀ h (by decide : 2 ≠ 0)]

theorem root_le_n : z^8 ≤ (N*k:ℕ) := by
  rw [p.power]
  exact (Real.log_le_sub_one_of_pos (by exact_mod_cast Nat.mul_pos p.Npos p.kpos)).trans
    (sub_le_self _ zero_le_one)

theorem m_le : (N:ℝ)*m ≤ z^8 := by
  have h := p.upper
  rw [mul_assoc (4*Real.log 3)] at h
  exact (le_mul_of_one_le_left (by positivity) log_three.1).trans h

theorem m_large : z^6 ≤ 16*m := by
  apply le_of_mul_le_mul_left _ (pow_pos p.z_pos 2)
  have h := mul_le_mul_of_nonneg_right p.small (Nat.cast_nonneg (α := ℝ) m)
  linarith [p.lower]

theorem m_two : 2 ≤ m := by
  have e := (pow_le_pow_left₀ (by norm_num) p.large 6).trans p.m_large
  exact_mod_cast (show 2 ≤ (m:ℝ) by linarith)

theorem m_le_k : m ≤ k := by
  have h := p.m_le.trans p.root_le_n
  exact Nat.le_of_mul_le_mul_left (by exact_mod_cast h : N*m ≤ N*k) p.Npos

end Parameters
end
end MarbleWalk.Approx
