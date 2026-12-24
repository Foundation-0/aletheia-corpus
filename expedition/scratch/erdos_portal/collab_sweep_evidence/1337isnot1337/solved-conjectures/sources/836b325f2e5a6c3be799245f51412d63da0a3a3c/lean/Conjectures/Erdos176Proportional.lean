import Conjectures.Erdos176Words
import Conjectures.Erdos176Quadratic
import Conjectures.Erdos176Moments
import Conjectures.Erdos176Threshold

/-!
Erdős 176, proportional thresholds. For every sufficiently large length,
one signing controls all integer starts and all steps up to the indicated
superexponential bound. The signing here can depend on the length.
-/
namespace E176
open Finset Filter Real
open scoped Classical
noncomputable section

theorem rebase (a : ℤ) (d i j : ℕ) (h : i ≤ j) :
    pt (pt a d i) d (j-i) = pt a d j := by
  unfold pt
  rw [Int.ofNat_sub h]
  ring

private theorem sparse_word {B D : ℕ} (hb : 10 ≤ B) (hd : 0 < D) (hdb : D ≤ B)
    (a : ℤ) (d : ℕ) (hdp : 0 < d) (hstep : 2*(B*d) < (Q B D)^D) :
    Sparse (word B (theta B D) a d) := by
  intro i j k hij hjk hj hk
  change i.val < j.val at hij
  change j.val < k.val at hjk
  apply distinct hb hd hdb (a:=pt a d i.val) (d:=d) (p:=j.val-i.val) (q:=k.val-i.val)
    (by omega) (by omega) (by omega) _ _ hdp hstep
  · rw [rebase a d _ _ hij.le]
    exact hj
  rw [rebase a d _ _ (hij.trans hjk).le]
  exact hk

/-- Discrepancy on the whole integer line, simultaneously in the
starting point and the step, at each sufficiently large length. -/
theorem fixed_length (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      ∃ X : ℤ → ℝ, (∀ n, X n = 1 ∨ X n = -1) ∧
      ∀ (a : ℤ) (d : ℕ), 0 < d →
        (d:ℝ) ≤ exp (c*k*Real.sqrt ((k:ℝ)/log k)) →
        |∑ i : Fin k, X (a + (i.val:ℤ)*d)| < ε*k := by
  obtain ⟨c,hc,h⟩ := thresholds he he1
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with B hB
  obtain ⟨D,hb,hd,hdb,hsize,hstep⟩ := hB
  have hd0 : 0 < D := by omega
  obtain ⟨W,hw,hm⟩ := words hb hd0 hdb (theta B D)
  let M := W.filter Sparse
  have hn : (M.card:ℝ) ≤ (B:ℝ)^(484*D^2) := by
    exact_mod_cast (show M.card ≤ B^(484*D^2) from (card_filter_le W Sparse).trans hw)
  obtain ⟨σ,hσ⟩ := signing M (fun _ h => (mem_filter.mp h).2) he
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn (by norm_num)) hsize)
  refine ⟨fun n => E176.sign (σ (lab B (theta B D) n)), fun n => ?_, fun a d hd hbound => ?_⟩
  · have H (b : Bool) : E176.sign b = 1 ∨ E176.sign b = -1 := by cases b <;> simp [E176.sign]
    exact H _
  exact hσ _ (mem_filter.mpr ⟨hm a d, sparse_word hb hd0 hdb a d hd (hstep d hd hbound)⟩)

/-- Forcing at length N with step positive and both endpoints in [1,N].
Only the values of the signing on that interval are inspected. -/
def Forces (k N : ℕ) (ε : ℝ) : Prop :=
  ∀ X : ℤ → ℝ, (∀ n, X n = 1 ∨ X n = -1) →
    ∃ (a d : ℕ), 0 < a ∧ 0 < d ∧ a + (k-1)*d ≤ N ∧
      ε*k ≤ |∑ i : Fin k, X ((a:ℤ) + (i.val:ℤ)*d)|

/-- Every forcing length eventually exceeds every fixed exponential. -/
theorem superexponential (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Forces k N ε → C^k < (N:ℝ) := by
  obtain ⟨c,hc,h⟩ := fixed_length ε he he1
  filter_upwards [h, R_atTop.eventually (eventually_ge_atTop (log C / c)),
    eventually_ge_atTop 2] with k hk hR hk2
  intro N hN
  obtain ⟨X,hX,havoid⟩ := hk
  obtain ⟨a,d,_,hd,hend,hlarge⟩ := hN X hX
  have hdn : d ≤ N := by
    have hmul := Nat.mul_le_mul_right d (show 1 ≤ k-1 by omega)
    omega
  by_contra! hn
  have hbound : (d:ℝ) ≤ exp (c*k*R k) := by
    have hstep : log C ≤ R k * c := (div_le_iff₀ hc).mp hR
    refine le_trans (by exact_mod_cast hdn : (d:ℝ) ≤ N) (hn.trans ?_)
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow]
    linarith [mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg k)]
  exact (havoid a d hd hbound).not_ge hlarge

end
end E176
