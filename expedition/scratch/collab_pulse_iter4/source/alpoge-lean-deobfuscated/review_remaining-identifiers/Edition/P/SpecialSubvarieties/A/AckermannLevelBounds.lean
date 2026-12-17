/- Reading edition
Records Ackermann-function bookkeeping lemmas controlling iterated growth bounds, and
shows the congruence level grows divisibly with genus and forces large moduli, feeding an
assembly of the top-level vanishing result.
-/

import P.AdditionalResults.U.UnlikelyIntersectionStatements
import P.AdditionalResults.T.TowerAndAckermannComparisons

set_option autoImplicit false
namespace GrowthBounds.U
open Siegel2

theorem ack_le_ack_succ_of_le (m : ℕ) {a y : ℕ} (h : a ≤ ack (m + 1) y) : ack m a ≤ ack (m + 1) (y + 1) := by
  rw [ack_succ_succ]; exact ack_le_ack le_rfl h
theorem E_le_ack_five2 (k R : ℕ) : E k R ≤ ack 5 (R + 2 * k) := iterate_le_ack_five (lt_ack_right 5 R).le k
def A (m x k a : ℕ) : Prop := a ≤ ack (m + 6) (x + k)
namespace A
variable {m x k a : ℕ}
theorem mono {k' : ℕ} (h : A m x k a) (hk : k ≤ k' := by norm_num) : A m x k' a :=
  h.trans (ack_le_ack le_rfl (Nat.add_le_add_left hk x))
theorem pairSub (h : a ≤ x) : A m x k a := h.trans ((Nat.le_add_right x k).trans (lt_ack_right _ _).le)
theorem ack_step {r : ℕ} (h : A m x k a) (hr : r ≤ m + 5 := by norm_num) : A m x (k + 1) (ack r a) :=
  (ack_le_ack hr le_rfl).trans (ack_le_ack_succ_of_le (m + 5) h)
theorem of_le_E_ack (boxFinset : ScaleAtLeast65536 x) (h : a ≤ E 1 (_root_.ack (m + 6) (x + k))) : A m x (k + 2) a := by
  have h1 : A m x (k + 1) (_root_.ack (m + 6) (x + k) + 2 * 1) := by
    refine le_trans ?_ (ack_step (r := 2) (show A m x k _ from le_rfl) (by omega))
    rw [ack_two]; omega
  exact (h.trans (E_le_ack_five2 1 _)).trans (h1.ack_step (by omega))
theorem hundred_le_lam (boxFinset : ScaleAtLeast65536 x) : ScaleAtLeast65536 (_root_.ack (m + 6) (x + k)) := boxFinset.mono (pairSub le_rfl)
theorem toSubmodule2 (boxFinset : ScaleAtLeast65536 x) (h : Le 99 (_root_.ack (m + 6) (x + k)) a) : A m x (k + 2) a := of_le_E_ack boxFinset (le_E_one_of_Le (hundred_le_lam boxFinset) h)
theorem slotDegree {n : ℕ} (boxFinset : ScaleAtLeast65536 x) (hn : A m x k n) (h : A m x k a) : A m x (k + 2) (slotDegree n a) :=
  of_le_E_ack boxFinset ((tower_mono_height hn _).trans (tower_mono_base _ h))
theorem hKPow (boxFinset : ScaleAtLeast65536 x) (h : A m x k a) : A m x (k + 2) (E 1 a) := of_le_E_ack boxFinset (E_mono 1 h)
end A

theorem level_dvd_level_of_le {g g' : ℕ} (h : g ≤ g') : level2 g ∣ level2 g' :=
  Nat.factorial_dvd_factorial (ack_le_ack le_rfl (Nat.add_le_add_right h 99))
theorem large_and_ge_of_level_dvd {g M : ℕ} (hM : 0 < M) (hd : level2 g ∣ M) : ScaleAtLeast65536 M ∧ g ≤ M := by
  have h := (Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd)
  refine ⟨le_trans ?_ h, (Nat.le_add_right g 99).trans ((lt_ack_right 5 _).le.trans h)⟩
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) (show 14 ≤ g + 99 by omega))
  rw [ack_three]; norm_num

theorem VanishingWitness.mono {g M D D' : ℕ} {V : Set (CoordinateFamily g)} (h : VanishingWitness M D V) (hD : D ≤ D') : VanishingWitness M D' V :=
  let ⟨Θ, ⟨⟨k, h1, h2⟩, h3⟩, h4⟩ := h; ⟨Θ, ⟨⟨k, h1.trans hD, h2⟩, h3⟩, h4⟩

theorem vanishing_witness_ack_bound (key : KeyVanishingStatement) (lv : uniformGeneralTypeBound) (par : ProductEquationBound) (down : DescentVanishing) (baseSquaring2 : BaseCaseAndSquaring) {g M : ℕ} (hM : 0 < M) (hd : level2 g ∣ M) (e : ℕ)
    (V : Set (CoordinateFamily g)) (hV : Sub M V) (he : HasBoundedThetaRelations Set.univ M (complexDimension2 M V) (e : ℕ) V) : VanishingWitness M (ack 6 (e + M + 40)) V := by
  obtain ⟨bM, hGenusLe3⟩ := large_and_ge_of_level_dvd hM hd
  have boxFinset : ScaleAtLeast65536 (e + M) := bM.mono (Nat.le_add_left _ _)
  have hEBound : ∀ {k}, A 0 (e + M) k e := A.pairSub (Nat.le_add_right _ _)
  have xM : ∀ {k}, A 0 (e + M) k M := A.pairSub (Nat.le_add_left _ _)
  have hGBound : ∀ {k}, A 0 (e + M) k g := A.pairSub (hGenusLe3.trans (Nat.le_add_left _ _))
  have hInitialBound5 : A 0 (e + M) 2 (segmentProfile g M e) := A.toSubmodule2 boxFinset (Le.mul (Le.pow (Le.pairSub xM) (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub hGBound)))
    (Le.pow (Le.add (Le.pairSub hEBound) Le.discriminant_estimates_le_bound) (Le.add (Le.pow (Le.pairSub xM) (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub hGBound))) Le.discriminant_estimates_le_bound)))
  generalize hμ : segmentProfile g M e = μ at hInitialBound5
  obtain ⟨j, hj⟩ : ∃ j, j = μ + 4 * g ^ 2 + 1 := ⟨_, rfl⟩
  have xj : A 0 (e + M) 4 j := hj ▸ A.toSubmodule2 boxFinset (Le.add (Le.add (Le.pairSub hInitialBound5) (Le.mul Le.discriminant_estimates_le_bound (Le.pow (Le.pairSub hGBound) Le.discriminant_estimates_le_bound))) Le.discriminant_estimates_le_bound)
  have hJGBound : A 0 (e + M) 6 (j * g) := A.toSubmodule2 boxFinset (Le.mul (Le.pairSub xj) (Le.pairSub hGBound))
  have x1 : A 0 (e + M) 9 (ack 5 (j * g + 99)) := (A.toSubmodule2 boxFinset (Le.add (Le.pairSub hJGBound) Le.discriminant_estimates_le_bound)).ack_step
  have hMBound : A 0 (e + M) 11 (M * level2 (j * g)) := A.toSubmodule2 boxFinset (Le.mul (Le.pairSub xM) (Le.factorial3 (Le.pairSub x1)))
  have hN : 0 < M * level2 (j * g) := Nat.mul_pos hM (Nat.factorial_pos _)
  have d1 : M ∣ M * level2 (j * g) := dvd_mul_right _ _
  have d2 : level2 (j * g) ∣ M * level2 (j * g) := dvd_mul_left _ _
  generalize M * level2 (j * g) = N at hMBound hN d1 d2
  have hNPowBound : A 0 (e + M) 13 (N ^ (2 * g)) := A.toSubmodule2 boxFinset (Le.pow (Le.pairSub hMBound) (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub hGBound)))
  have hNPowJGBound : A 0 (e + M) 13 (N ^ (2 * (j * g))) := A.toSubmodule2 boxFinset (Le.pow (Le.pairSub hMBound) (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub hJGBound.mono)))
  have relativeMass := (baseSquaring2.1 g M 0 hM hd).1
  have l1 := (baseSquaring2.1 g N 0 hN (hd.trans d1)).1
  obtain ⟨V', s1, s2, hVSub, hVSpec⟩ := lv g M N V relativeMass l1 d1 hV
  obtain ⟨hNMem, -, hNSpec⟩ := baseSquaring2.1 (j * g) N (E 1 (ack (0 + 6) (e + M + 13))) hN d2
  have p := par g j M N e _ V V' relativeMass l1 hNMem d1 (A.hundred_le_lam boxFinset) (xj.mono (k' := 13)) hMBound.mono hNPowBound (hμ ▸ hInitialBound5.mono) hV s1 s2 he
  have hEBound2 : A 0 (e + M) 15 (E 1 (ack (0 + 6) (e + M + 13))) := A.of_le_E_ack boxFinset le_rfl
  generalize E 1 (ack (0 + 6) (e + M + 13)) = δ at hNSpec p hEBound2
  have hAckBound : A 0 (e + M) 14 (ackermannBound2 N) := (A.toSubmodule2 boxFinset (Le.add (Le.pairSub hMBound) Le.discriminant_estimates_le_bound)).ack_step
  have hWBound : A 0 (e + M) 19 (SampleDomain (j * g) N δ 1) :=
    A.slotDegree boxFinset (A.toSubmodule2 boxFinset (Le.add (Le.mul Le.discriminant_estimates_le_bound (Le.pow (Le.pairSub hJGBound.mono) Le.discriminant_estimates_le_bound)) Le.discriminant_estimates_le_bound))
      (A.toSubmodule2 boxFinset (Le.add (Le.add (Le.pairSub hEBound2) Le.discriminant_estimates_le_bound) (Le.pairSub hAckBound.mono)))
  rw [hμ, ← hVSub] at p
  have k := key g j N μ δ _ _ V' l1 hNMem (A.hundred_le_lam boxFinset) (hNPowJGBound.mono (k' := 19)) hWBound (by omega) s1 hNSpec p
  have hSecondEBound : A 0 (e + M) 23 (E 2 (ack (0 + 6) (e + M + 19))) := by
    rw [← E_comp 1 1]; exact A.hKPow boxFinset (A.of_le_E_ack boxFinset le_rfl)
  exact (down g M N e _ V V' relativeMass l1 d1 (A.hundred_le_lam boxFinset) (hMBound.mono (k' := 23)) hNPowBound.mono hEBound hV s1 s2 hVSpec he (k.mono hSecondEBound)).mono
    (A.of_le_E_ack boxFinset le_rfl).mono

theorem top : uniformFromCore := by
  intro key lv par down hBase baseSquaring2 g M hM hd
  obtain ⟨bM, hGenusLe3⟩ := large_and_ge_of_level_dvd hM hd
  obtain ⟨relativeMass, eq, -⟩ := baseSquaring2.1 g M 0 hM hd
  have hEOneLeBound : E 1 M ≤ ackermannBound2 M := (E_le_ack_five2 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := hBase g M _ (fun e => ack 6 (e + M + 40)) relativeMass eq ((bM.E 1).mono hEOneLeBound)
    ((le_E_one_of_Le bM (Le.pow (Le.pairSub le_rfl) (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub hGenusLe3)))).trans hEOneLeBound)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (vanishing_witness_ack_bound key lv par down baseSquaring2 hM hd)
  intro Γ hΓ V hV δ hc
  obtain ⟨a, b, c⟩ := baseSquaring2.2 g M _ relativeMass t Γ hΓ V hV δ hc
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[ackermannBound2 M + 2] (δ + ackermannBound2 M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ ackermannBound2 M := (le_E 1 M).trans hEOneLeBound
    have it : ∀ y, ScaleAtLeast65536 y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y hYCondition my n => by
      induction n with
      | zero => exact A.pairSub le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.hKPow hYCondition (A.toSubmodule2 hYCondition (Le.add (Le.add (Le.pairSub ih) (Le.pairSub (A.pairSub my))) Le.discriminant_estimates_le_bound)).ack_step
    have my : M ≤ δ + ackermannBound2 M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.toSubmodule2 (bM.mono my) (Le.pow (Le.pairSub (it _ (bM.mono my) my (ackermannBound2 M + 2))) (Le.discriminant_estimates_le_bound (a := 2)))
    refine h1.trans ?_
    have boxFinset : ScaleAtLeast65536 (δ + M) := bM.mono (Nat.le_add_left _ _)
    have hAckBound : A 0 (δ + M) 3 (ackermannBound2 M) := (A.toSubmodule2 boxFinset (Le.add (Le.pairSub (A.pairSub (Nat.le_add_left M δ))) Le.discriminant_estimates_le_bound)).ack_step
    have h2 : A 0 (δ + M) 5 (δ + ackermannBound2 M + 1 + (5 * (ackermannBound2 M + 2) + 2)) :=
      A.toSubmodule2 boxFinset (Le.add (Le.add (Le.add (Le.pairSub (A.pairSub (Nat.le_add_right δ M))) (Le.pairSub hAckBound)) Le.discriminant_estimates_le_bound)
        (Le.add (Le.mul Le.discriminant_estimates_le_bound (Le.add (Le.pairSub hAckBound) Le.discriminant_estimates_le_bound)) Le.discriminant_estimates_le_bound))
    generalize δ + ackermannBound2 M + 1 + (5 * (ackermannBound2 M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := boxFinset; omega⟩
    rw [hw] at h2 ⊢
    refine ack_le_ack_succ_of_le 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (ack_le_ack_succ_of_le 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  refine ⟨a, b.trans n, fun W hW x => ?_⟩
  obtain ⟨e', P, p1, p2⟩ := c W hW x
  exact ⟨e', P, p1.trans (Nat.cast_le.2 n), p2⟩

end GrowthBounds.U
