import Erdos1183.TreeScales
import Erdos1183.TreeRisk

/-! Explicit rates for many-start tests on either scale. At level
count a the start cutoff is 2^(2a), permitting a cost of 2^(2^a)
in the denominator after packing and encoding. -/

namespace Erdos1183.Tree.Dyadic
open Finset Nest Many Terminal
open scoped Classical BigOperators

variable {Ω β : Type*} [Fintype Ω] [DecidableEq β]
    {μ : Law Ω} {key : ℕ → β} {S : Ω → Finset ℕ} {W : Finset ℕ}
    {N e₀ h D a p n k : ℕ}

theorem many_risk (hd : ∀ x ∈ W, ∀ y ∈ W, x ≤ y+N)
    (hw : Loads key W D) (hr : ∀ e, 0 < e → e₀ ≤ e → ∀ b, row b e h ⊆ W → Loads key (row b e h) 2)
    (hh : 24*(p+1) ≤ h+1) (hl : h+1 ≤ 2^p) (hD : D ≤ 2^p) (hp : 3*p ≤ a)
    (hS : ∀ ω, S ω ⊆ W) (hμ : Exposure μ key W S) :
    μ.P (failure S e₀ h (block a) (ratio p)) * 2^(2^a) ≤
      ((N:ℝ)+1) * (W.card * ((W.card:ℝ)+1)) * 2 := by
  have c : Conditions key W N e₀ h (4*(p+1)) D :=
    ⟨hd,by omega,by omega,hw,hr⟩
  have hwidth : width h D ≤ 2^(3*p) :=
    (two_mul hl (two_mul hl hD)).trans (two_mono (by omega))
  have hj := two_mul (le_rfl : ratio p ≤ 2^(p+1)) hwidth
  have hc : 2^a * width h D ≤ block a :=
    (two_mul le_rfl hwidth).trans (two_mono (by omega))
  simpa only [one_mul] using risk c hS hμ hj (g := 1) (by omega) hc


theorem polynomial {q : ℝ} (hn : 0 < n) (hw : W.card ≤ n) (hq : 0 ≤ q)
    (hs : (k+4) * (Nat.log 2 n+1) ≤ 2^a)
    (hr : q * 2^(2^a) ≤ ((n:ℝ)+1) * (W.card * ((W.card:ℝ)+1)) * 2) :
    q * n^k ≤ 1 := by
  let L := Nat.log 2 n+1
  have hbase : n+1 ≤ 2^L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hb : (n:ℝ)+1 ≤ 2^L := by exact_mod_cast hbase
  have hc : (W.card:ℝ)+1 ≤ 2^L := by
    exact_mod_cast (Nat.succ_le_succ hw).trans hbase
  have he : (2:ℝ) ≤ 2^L := by exact_mod_cast (show 2 ≤ n+1 by omega).trans hbase
  have h₀ : 0 ≤ (2:ℝ)^L := by positivity
  have h1 : ((n:ℝ)+1) * (W.card * ((W.card:ℝ)+1)) * 2 ≤ 2^(4*L) := by
    rw [Nat.mul_comm 4,pow_mul]
    refine (mul_le_mul (mul_le_mul hb (mul_le_mul (le_trans (by linarith : (W.card:ℝ) ≤ W.card+1)
      hc) hc (by positivity) h₀) (by positivity) h₀) he (by norm_num) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^(4*L))
  rw [one_mul,mul_assoc]
  refine le_trans ?_ (hr.trans h1)
  apply mul_le_mul_of_nonneg_left _ hq
  have hnk := pow_le_pow_left₀ (Nat.cast_nonneg n)
    (le_trans (by linarith : (n:ℝ) ≤ n+1) hb) k
  refine le_trans (mul_le_mul_of_nonneg_right hnk (by positivity)) ?_
  rw [← pow_mul,← pow_add,Nat.mul_comm L k,← Nat.add_mul]
  exact pow_le_pow_right₀ (by norm_num) hs

end Erdos1183.Tree.Dyadic

