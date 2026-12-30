module

public import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabelInvariance
public import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.FrobeniusPullback
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone
namespace HarderNarasimhan
namespace FrobeniusContact
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k q : ℕ}

theorem Gam_eq_flag (D : Data M k) (e : ℕ) :
    D.Gam e = ⨅ v, flag (D.g v) (fun j => (D.z v).step (D.R v - j)) e := rfl

theorem frobPow_lev (Λ : Lev K) : FrobPow K Λ.q := by
  refine ⟨Λ.q_pos, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | h
  · simp [Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, mul_sub, ← C_mul, ← Λ.φ_eq, ← Λ.φ_eq, ← map_mul, mul_div_cancel₀ _ h, map_neg,
      C_neg, sub_neg_eq_add]

theorem frobPow_char (P i : ℕ) [Fact P.Prime] [CharP K P] : FrobPow K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X, add_pow_char_pow, mul_pow, ← C_pow]

theorem step_smul_sub (hq : 0 < q) {z : M.F} {R : ℕ} (hz : IsIntegerLabel z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hj : (j : ℝ) = q * (j / q : ℕ) + (j % q : ℕ) := by exact_mod_cast (Nat.div_add_mod j q).symm
  have hr : ((j % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt j hq
  have hr' : (0 : ℝ) ≤ (j % q : ℕ) := Nat.cast_nonneg _
  rw [Fil.smul_step (by exact_mod_cast hq.ne'), hz.1]
  have : ⌈(((q * R : ℕ) : ℝ) - j) / ((q : ℝ≥0) : ℝ)⌉ = (R : ℤ) - (j / q : ℕ) := by
    rw [Int.ceil_eq_iff, NNReal.coe_natCast, lt_div_iff₀ hq', div_le_iff₀ hq', Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Nat.cast_mul]
    constructor <;> linarith
  rw [this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

theorem Gam_pull (hq : FrobPow K q) (D D' : Data M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.Gam e = Fam.pull q D.Gam e := by
  have node : ∀ v, flag (D'.g v) (fun j => (D'.z v).step (D'.R v - j)) e =
      Fam.pull q (flag (D.g v) fun j => (D.z v).step (D.R v - j)) e := fun v => by
    rw [← flag_pull hq.1 (D.det v) (D'.det v) (by rw [rowLinearForm, rowLinearForm, hg, hg, hq.2])
      fun i j h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)]
    simp only [hz, hR, step_smul_sub hq.1 (D.int v)]
  have comap : ∀ (n : ℕ) (t : Matrix (Fin n) (Fin e) K) (B : Fin k → M.Sub (Fin n)),
      (⨅ v, B v).comap t = ⨅ v, (B v).comap t := fun n t B =>
    GaloisConnection.u_iInf (l := PP.Sub.map t) (u := PP.Sub.comap t) fun _ _ => PP.Sub.map_le_iff
  simp only [Gam_eq_flag, node, Fam.pull, comap]
  exact iInf_comm

theorem idx_le (hq : 0 < q) (D D' : Data M k) (hR : D'.RR = q * D.RR) (a : ℝ) : D'.idx a ≤ q * D.idx (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h₁ : (q : ℤ) * (⌈a / q⌉ - 1) < ⌈a⌉ := by
    have := Int.ceil_lt_add_one (a / q)
    rw [Int.lt_ceil]
    push_cast
    rw [← lt_div_iff₀' hq']
    linarith
  have h₂ : (q : ℤ) * ((D.RR : ℤ) - ⌈a / q⌉ + 1) ≤ q * D.idx (a / q) :=
    mul_le_mul_of_nonneg_left (Int.self_le_toNat _) (Nat.cast_nonneg q)
  rw [Data.idx, Int.toNat_le, hR]
  push_cast
  linarith

variable [Infinite K]
theorem fib_frob_of_range (hq : FrobPow K q) (D D' : Data M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.hn.fib p = (q : ℝ≥0) • D.hn.fib (p.1 ^ q, p.2 ^ q) := by
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := fun h0 => hp (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  refine Fil.eq_of_step_le_of_mean (fun a => ?_) ?_
  · rw [Fil.smul_step (by exact_mod_cast hq.1.ne'), Data.hnCurve_fiber_step, Data.hnCurve_fiber_step, NNReal.coe_natCast]
    have idx := idx_le hq.1 D D' (by simp only [Data.RR, hR, Finset.mul_sum]) a
    let 𝔟 : Subbundle₂ M := ⟨Fam.pull q (D.hFam (D.idx (a / q))), sat_pull hq (D.hFam_sat _) (D.hFam_sat _).mul⟩
    have le : D'.labelWordSubbundle (D'.idx a) ≤ 𝔟 := by
      refine D'.labelWordSubbundle_le ((Gam_pull hq D D' hg hz hR _).trans_le (pull_mono fun r hr => D.Gam_le_hFam ?_))
      exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun h => by have := (lt_idx_iff hr _ _).1 h; omega)
    exact (Subbundle₂.fib_mono le p).trans (iSup_le fun e => pull_map_evRow hq.1 p e fun n =>
      le_iSup (fun n => ((D.labelWordSubbundle (D.idx (a / q))).b n).map (evRow (p.1 ^ q, p.2 ^ q) n)) n)
  · simp only [Fil.mean_smul, D.mean_fib hp', D'.mean_fib hp, hz, Finset.mul_sum, le_refl]

theorem fib_frob (hq : FrobPow K q) (D D' : Data M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.hn.fib p = (q : ℝ≥0) • D.hn.fib (p.1 ^ q, p.2 ^ q) := by
  let E : Data M k := ⟨D'.g, D'.det, D'.apart, D'.z, fun v => q * D.R v, fun v => hz v ▸ (D.int v).smul q⟩
  have := hnCurve_fiber_congr E D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp [E])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
  rw [← fib_frob_of_range hq D E hg hz (fun _ => rfl) hp]
  simpa using this

end FrobeniusContact
end HarderNarasimhan
end AbcFoundations
