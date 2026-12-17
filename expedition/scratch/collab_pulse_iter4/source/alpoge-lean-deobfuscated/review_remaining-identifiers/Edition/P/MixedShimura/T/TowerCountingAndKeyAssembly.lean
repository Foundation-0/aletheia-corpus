/- Reading edition
Bounds the number of coordinate indices within the tower hierarchy and combines vanishing,
partition and key statements to derive a uniform vanishing witness bound.
-/

import P.MixedShimura.C.CoordinateDependenceAndPolynomialCounts
import P.SpecialSubvarieties.O.OptimalBoundsFromPointAndSpecialBounds
import P.SpecialSubvarieties.A.AckermannLevelBounds

set_option autoImplicit false
namespace MixedShimura2.periodMatrix3
open Siegel2 ZilberPink3 GrowthBounds
open GrowthBounds.U (ack_le_ack_succ_of_le)

theorem tower_bound_add_three {m x k n a : ℕ} (boxFinset : ScaleAtLeast65536 x) (hn : U.A m x k n) (h : U.A m x k a) : U.A m x (k + 3) (E n a) :=
  (U.E_le_ack_five2 n a).trans (U.A.toSubmodule2 boxFinset (Le.add (Le.pairSub h) (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub hn)))).ack_step
theorem card_coordIndex_tower_bound {m x k g r M : ℕ} (boxFinset : ScaleAtLeast65536 x) (hg : U.A m x k g) (hr : U.A m x k r) (hM : U.A m x k M) :
    U.A m x (k + 2) (Fintype.card (PreservesUpper g r M)) := (ZilberPink3.ProjectiveTransfer.card_coords_le g r M).trans (U.A.toSubmodule2 boxFinset (Le.mul
      (Le.add (Le.mul (Le.pairSub hr) (Le.pairSub hr)) Le.discriminant_estimates_le_bound) (Le.pow (Le.pairSub hM) (Le.add (Le.pairSub hg) (Le.pairSub hg)))))

theorem vanishing_witness_ack_bound (lm : ∀ g M, logT 7 g M → RationalPeriodMap g M ∧ wronskianDet2 g M) (eq : BoundedThetaChartEquations) (z : LiftedFinitenessCount) (hFixedPair : partitionValue) (key : KeyVanishingStatement) {g r M : ℕ} (lv : logT 9 g M)
    (e : ℕ) (V : Set (CoordinateFamily (g + r))) (hV : IsIrreducibleClosed M V) (he : CoordinateRelationDegreeBound (co M) (complexDimension2 M V) e V) : VanishingWitness M (ack 6 (e + (M + r) + 40)) V := by
  have boxFinset : ScaleAtLeast65536 (e + (M + r)) := lv.large_level.mono (by omega)
  have hGenusLe3 := lv.le_bound
  have heBound : ∀ {k}, U.A 0 (e + (M + r)) k e := U.A.pairSub (by omega)
  have xM : ∀ {k}, U.A 0 (e + (M + r)) k M := U.A.pairSub (by omega)
  have hgBound : ∀ {k}, U.A 0 (e + (M + r)) k g := U.A.pairSub (by omega)
  have hrBound : ∀ {k}, U.A 0 (e + (M + r)) k r := U.A.pairSub (by omega)
  generalize e + (M + r) = x at boxFinset heBound xM hgBound hrBound ⊢
  have nm : ∀ {k} a, a ≤ 65536 → U.A 0 x k a := fun a h => U.A.pairSub (h.trans boxFinset)
  have hCard : U.A 0 x 2 (Fintype.card (PreservesUpper g r M)) := card_coordIndex_tower_bound boxFinset hgBound hrBound xM
  obtain ⟨j, hj, xj⟩ : ∃ j, segmentProfile (Fintype.card (PreservesUpper g r M)) e + (g + r) ^ 2 < j ∧ U.A 0 x 4 j :=
    ⟨_, Nat.lt_succ_self _, U.A.toSubmodule2 boxFinset (Le.add (Le.add (Le.mul (Le.pairSub hCard) (Le.pow (Le.add (Le.pairSub heBound) Le.discriminant_estimates_le_bound)
      (Le.add (Le.pairSub hCard) Le.discriminant_estimates_le_bound))) (Le.pow (Le.add (Le.pairSub hgBound) (Le.pairSub hrBound)) Le.discriminant_estimates_le_bound)) (Le.discriminant_estimates_le_bound (a := 1)))⟩
  have hProd : U.A 0 x 6 (g * j) := U.A.toSubmodule2 boxFinset (Le.mul (Le.pairSub hgBound) (Le.pairSub xj))
  have xR : U.A 0 x 6 (r * j) := U.A.toSubmodule2 boxFinset (Le.mul (Le.pairSub hrBound) (Le.pairSub xj))
  have hSum : U.A 0 x 8 (g * j + r * j) := U.A.toSubmodule2 boxFinset (Le.add (Le.pairSub hProd) (Le.pairSub xR))
  obtain ⟨N, hNBound, d1, hGrowth⟩ : ∃ N, U.A 0 x 13 N ∧ M ∣ N ∧ logT 9 (g * j) N :=
    ⟨M * (E 9 (g * j + 65536)).factorial, U.A.toSubmodule2 boxFinset (Le.mul (Le.pairSub xM) (Le.factorial3 (Le.pairSub (tower_bound_add_three (k := 8) boxFinset (nm 9 (by norm_num))
      (U.A.toSubmodule2 boxFinset (Le.add (Le.pairSub hProd) Le.discriminant_estimates_le_bound)))))), dvd_mul_right _ _, Nat.mul_pos lv.1 (Nat.factorial_pos _), dvd_mul_left _ _⟩
  have l1 := lv.of_dvd2 hGrowth.1 d1
  have hE95 : U.A 0 x 16 (E 95 N) := tower_bound_add_three boxFinset (nm 95 (by norm_num)) hNBound
  have q := eq g N (l1.mono (by norm_num) le_rfl) r _
    ⟨hE95, (U.A.toSubmodule2 (k := 14) boxFinset (Le.add (Le.pairSub hgBound) (Le.pairSub hrBound)) : U.A 0 x 16 _)⟩
  have up : ∀ {a}, U.A 0 x 16 a → a ≤ E 9 (ack (0 + 6) (x + 16)) := fun h => h.trans (le_E 9 _)
  have x0 : U.A 0 x 19 (E 9 (ack (0 + 6) (x + 16))) := tower_bound_add_three boxFinset (nm 9 (by norm_num)) le_rfl
  generalize E 9 (ack (0 + 6) (x + 16)) = R at q up x0
  have hBig : U.A 0 x 25 (E (700 * ((g * j + r * j) ^ 2 + 3)) (E 3 R)) :=
    tower_bound_add_three (k := 22) boxFinset (U.A.toSubmodule2 (k := 20) boxFinset (Le.mul Le.discriminant_estimates_le_bound (Le.add (Le.pow (Le.pairSub hSum.mono) Le.discriminant_estimates_le_bound) Le.discriminant_estimates_le_bound)))
      (tower_bound_add_three boxFinset (nm 3 (by norm_num)) x0)
  obtain ⟨Θ, ⟨⟨k, h1, h2⟩, h3⟩, h4⟩ := key g r j M N e R _ V (lm g M (lv.mono (by norm_num) le_rfl)).1
    (lm g M (lv.mono (by norm_num) le_rfl)).2 (lm g N (l1.mono (by norm_num) le_rfl)).1
    (fun i hi => (lm _ N (hGrowth.mono (by norm_num) (Nat.mul_le_mul_left g hi))).1) d1 (up (nm _ le_rfl)) hj (up xj.mono) (up heBound)
    (up hNBound.mono) (up hCard.mono) (up (card_coordIndex_tower_bound boxFinset hgBound hrBound hNBound).mono) (up (card_coordIndex_tower_bound boxFinset hProd.mono xR.mono hNBound).mono) q
    ((le_E 3 R).trans (le_E _ _)) hV he fun w hw => hFixedPair z _ N hGrowth (lm _ N (hGrowth.mono (by norm_num) le_rfl)).1 _ w _
      ⟨(up hE95).trans (le_E 3 R), (up hSum.mono).trans (le_E 3 R)⟩ (hw.trans (E_mono_index (by norm_num) R))
  exact ⟨Θ, ⟨⟨k, h1.trans (tower_bound_add_three boxFinset (nm 6 (by norm_num)) hBig).mono, h2⟩, h3⟩, h4⟩

theorem maskAssignment_key_statement (l : auxiliaryForms) (fb : factorization3) (auxInput4 : LevelReductionAndKernelBounds) : OptimalCountReduction2 := by
  intro lm eq dg z hFixedPair key hLevel g M lv r δ V hV
  obtain ⟨bM, hbM, s⟩ := auxInput4 g M lv
  have hGenusLe3 := lv.le_bound
  have boxFinset : ScaleAtLeast65536 (M + r) := bM.mono (Nat.le_add_right _ _)
  obtain ⟨D, e, hBound, d2⟩ := exists_bounded_reindexed_data (r := r) l fb (lm g M hbM).1 (boxFinset.E 95)
    ⟨E_mono 95 (Nat.le_add_right _ _), le_E_of_le 95 (Nat.add_le_add_right hGenusLe3 r)⟩
  have hE1 := (boxFinset.E 95).E 1
  have d := coordinate_dependence_of_reindex e d2 ((dg g M hbM r ⊥ D _ hBound _).2 _ (s r ⊥ D).1.top ((s r ⊥ D).2 _ hBound.1))
  rw [show D.coordForm = F.coordForm (co M) from homogeneous_forms_eq_of_reindex e d2 _] at d
  have t := hLevel g r M _ (fun e => ack 6 (e + (M + r) + 40)) (lm g M hbM).1 (hE1.E 31)
    (le_E_of_le 31 ((Fintype.card_congr e).symm.trans_le ((Fintype.card_fin _).trans_le hBound.2.1)))
    (A.CoordinateRelationDegreeBound.mono d (le_E_succ_of_Le hE1 (Le.pow (Le.add (Le.pairSub (up le_rfl)) Le.discriminant_estimates_le_bound) (Le.pairSub le_rfl))))
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (vanishing_witness_ack_bound lm eq z hFixedPair key lv) δ V hV
  refine ⟨_, ?_, t⟩
  rw [E_comp, E_comp, add_assoc δ]
  clear t d hE1 hBound
  generalize M + r = x at boxFinset ⊢
  have it : ∀ y, ScaleAtLeast65536 y → x ≤ y → ∀ n, U.A 1 y (7 * n) ((fun e => E 1 (ack 6 (E 1 e + x + 40)))^[n] y) := fun y hy my n => by
    induction n with
    | zero => exact U.A.pairSub le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact U.A.hKPow hy (U.A.toSubmodule2 hy (Le.add (Le.add (Le.pairSub (U.A.hKPow hy ih)) (Le.pairSub (U.A.pairSub my))) Le.discriminant_estimates_le_bound)).ack_step
  have hSpecial : ScaleAtLeast65536 (δ + x) := boxFinset.mono (Nat.le_add_left _ _)
  have hBound2 : U.A 0 (δ + x) 3 (E (31 + 1 + 95) x) :=
    tower_bound_add_three hSpecial (U.A.pairSub (le_trans (by norm_num) hSpecial)) (U.A.pairSub (Nat.le_add_left _ _))
  have lb := le_E (31 + 1 + 95) x
  generalize E (31 + 1 + 95) x = b at hBound2 lb ⊢
  have my : x ≤ δ + E 1 b := (lb.trans (le_E 1 b)).trans (Nat.le_add_left _ _)
  have h0 := it _ (boxFinset.mono my) my (b + 2)
  refine (U.A.toSubmodule2 (boxFinset.mono my) (Le.mul (Le.pairSub h0) (Le.pairSub h0))).trans ?_
  have h2 : U.A 0 (δ + x) 7 (δ + E 1 b + (7 * (b + 2) + 2)) :=
    U.A.toSubmodule2 hSpecial (Le.add (Le.add (Le.pairSub (U.A.pairSub (Nat.le_add_right δ x))) (Le.pairSub (U.A.hKPow hSpecial hBound2)))
      (Le.add (Le.mul Le.discriminant_estimates_le_bound (Le.add (Le.pairSub hBound2.mono) Le.discriminant_estimates_le_bound)) Le.discriminant_estimates_le_bound))
  generalize δ + E 1 b + (7 * (b + 2) + 2) = y at h2 ⊢
  obtain ⟨w, hw⟩ : ∃ w, δ + x = w + 1 + 1 := ⟨δ + x - 2, by have : 65536 ≤ δ + x := hSpecial; omega⟩
  rw [hw] at h2 ⊢
  refine ack_le_ack_succ_of_le 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (ack_le_ack_succ_of_le 7 ?_)))
  exact le_trans (by omega) (Nat.succ_le_of_lt (add_lt_ack (7 + 1) w))

end MixedShimura2.periodMatrix3
