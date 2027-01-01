import Erdos1183.CleanPhaseCount
import Erdos1183.CleanRow

/-!
Four fixed polynomial coefficients and one fixed residue modulo Q
leave few positions in the full period Q*P².
-/
namespace Erdos1183.Fast
open Finset

variable {P Q M s d n m : ℕ}

def period (P Q : ℕ) := Q*P^2

theorem phase0_congr (h : n ≡ m [MOD P^2]) : phase0 P n ≡ phase0 P m [MOD P^2] :=
  ((h.pow 3).mul_left P).add (h.pow 2)

theorem phase1_congr (d : ℕ) (h : n ≡ m [MOD P^2]) :
    phase1 P d n ≡ phase1 P d m [MOD P^2] :=
  (((h.pow 2).mul_left (3*P)).mul_right d).add ((h.mul_left 2).mul_right d)

theorem phase2_congr (d : ℕ) (h : n ≡ m [MOD P^2]) :
    phase2 P d n ≡ phase2 P d m [MOD P^2] :=
  ((h.mul_left (3*P)).mul_right (d^2)).add_right (d^2)

theorem phaseIdx_congr (Q : ℕ) (h : n ≡ m [MOD P^2]) :
    phaseIdx P Q n = phaseIdx P Q m := by
  rw [phaseIdx_eq_bin, phaseIdx_eq_bin, bin, bin, show n%P^2 = m%P^2 from h]

theorem row_period (h : n ≡ m [MOD period P Q]) (M s d : ℕ) :
    row P Q M s n d = row P Q M s m d := by
  funext i
  have h₀ := (h.of_dvd (show Q ∣ period P Q from dvd_mul_right _ _)).add_right (i.val*d)
  have h₁ := (h.of_dvd (show P^2 ∣ period P Q from dvd_mul_left _ _)).add_right (i.val*d)
  apply Prod.ext
  · unfold row
    dsimp only
    apply congrArg₂ (· + ·)
    · rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h₀]
    · exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (phaseIdx_congr Q (phase0_congr h₁))
  · exact stepBin_congr h₀

theorem coeff_bins (h : n ≡ m [MOD Q]) (he : coeff P Q d n = coeff P Q d m) :
    phaseIdx P Q (phase0 P n) = phaseIdx P Q (phase0 P m) ∧
    phaseIdx P Q (phase1 P d n) = phaseIdx P Q (phase1 P d m) ∧
    phaseIdx P Q (phase2 P d n) = phaseIdx P Q (phase2 P d m) := by
  have hq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have h₀ := congrFun he 0
  have h₁ := congrFun he 1
  have h₂ := congrFun he 2
  rw [coeff_zero, coeff_zero, hq] at h₀
  rw [coeff_one, coeff_one, hq] at h₁
  rw [coeff_two, coeff_two, hq] at h₂
  exact ⟨(ZMod.natCast_eq_natCast_iff' _ _ _).mp (add_left_cancel h₀),
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp (add_left_cancel h₁),
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp (add_left_cancel h₂)⟩

theorem phase_fiber [Fact P.Prime] (hp : 3 < P) (hq : 0 < Q)
    (hb : Q^4 ≤ P) (hc : Q.Coprime P) (d : ℕ) (T : Finset ℕ)
    (hr : ∀ n ∈ T, n < period P Q)
    (he : ∀ n ∈ T, ∀ m ∈ T, n ≡ m [MOD Q] ∧ coeff P Q d n = coeff P Q d m) :
    Q^(level P d) * T.card ≤ 53 * P^2 := by
  let X := T.image (· % P^2)
  have hi : X.card = T.card := by
    apply card_image_of_injOn
    intro n hn m hm hnm
    have hm' := (Nat.modEq_and_modEq_iff_modEq_mul (hc.pow_right 2)).mp
      ⟨(he n hn m hm).1, hnm⟩
    have hn' := hr n hn
    have hk := hr m hm
    unfold period at hn' hk
    unfold Nat.ModEq at hm'
    rwa [Nat.mod_eq_of_lt hn', Nat.mod_eq_of_lt hk] at hm'
  have hX : ∀ n ∈ X, n < P^2 := by
    intro n hn
    obtain ⟨a,_,rfl⟩ := mem_image.mp hn
    exact Nat.mod_lt _ (by positivity)
  have ha : ∀ n ∈ X, ∀ m ∈ X,
      phaseIdx P Q (phase0 P n) = phaseIdx P Q (phase0 P m) ∧
      phaseIdx P Q (phase1 P d n) = phaseIdx P Q (phase1 P d m) ∧
      phaseIdx P Q (phase2 P d n) = phaseIdx P Q (phase2 P d m) := by
    intro n hn m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    have hx' := Nat.mod_modEq x (P^2)
    have hy' := Nat.mod_modEq y (P^2)
    rw [phaseIdx_congr Q (phase0_congr hx'), phaseIdx_congr Q (phase0_congr hy'),
      phaseIdx_congr Q (phase1_congr d hx'), phaseIdx_congr Q (phase1_congr d hy'),
      phaseIdx_congr Q (phase2_congr d hx'), phaseIdx_congr Q (phase2_congr d hy')]
    exact coeff_bins (he x hx y hy).1 (he x hx y hy).2
  rw [← hi]
  exact phase_count hp hq hb d X hX (fun n hn m hm => (ha n hn m hm).1)
    (fun n hn m hm => (ha n hn m hm).2.1) (fun n hn m hm => (ha n hn m hm).2.2)

end Erdos1183.Fast
