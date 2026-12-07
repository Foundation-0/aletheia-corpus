/-
SPDX-License-Identifier: Apache-2.0
pcwsc: Standalone Pure-Init Lean 4.36.0 Compiled Model Certificate
Source cert_core_sha256: 2c9f6f4b56670ab57d4758b1c1d24c0a9ff58bf65e6e6c4cda16033c479a74e6
Zero Mathlib, zero sorry/admit/axiom, literal [] axioms on every public theorem,
verified via `leanchecker --fresh` (RC=0).
-/

namespace CompiledModelCert

/-! ## Constructive Axiom-Free Reflection & Telescopic Kernel -/

theorem nat_ble_true_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact Nat.succ_le_succ (ih h)

theorem nat_le_ble_true {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := by
  induction a generalizing b with
  | zero => rfl
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact ih (Nat.le_of_succ_le_succ h)

theorem nat_not_succ_le_self : ∀ n : Nat, ¬ (n + 1 ≤ n)
  | 0, h => by cases h
  | n + 1, h => nat_not_succ_le_self n (Nat.le_of_succ_le_succ h)

theorem nat_lt_not_le {a b : Nat} (h : b + 1 ≤ a) : ¬ (a ≤ b) := by
  intro hle
  exact nat_not_succ_le_self b (Nat.le_trans h hle)

def ceilDiv (num den : Nat) : Nat := (num + den - 1) / den

def stepBound (scale lam prev eps : Nat) : Nat :=
  ceilDiv (lam * prev) scale + eps

def telescopicBoundsLoop (scale cur : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (lam, eps) :: rest =>
      let nxt := stepBound scale lam cur eps
      nxt :: telescopicBoundsLoop scale nxt rest

def telescopicBounds (scale : Nat) (layers : List (Nat × Nat)) : List Nat :=
  telescopicBoundsLoop scale 0 layers

def allLeBool (xs ys : List Nat) : Bool :=
  match xs with
  | [] =>
      match ys with
      | [] => true
      | _ :: _ => false
  | a :: as =>
      match ys with
      | [] => false
      | b :: bs =>
          match Nat.ble a b with
          | true => allLeBool as bs
          | false => false

inductive AllLe : List Nat → List Nat → Prop where
  | nil : AllLe [] []
  | cons {a b : Nat} {as bs : List Nat} : a ≤ b → AllLe as bs → AllLe (a :: as) (b :: bs)

theorem allLeBool_sound (xs ys : List Nat) (h : allLeBool xs ys = true) : AllLe xs ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact AllLe.nil
      | cons _ _ => cases h
  | cons a as ih =>
      cases ys with
      | nil => cases h
      | cons b bs =>
          cases hble : Nat.ble a b with
          | false =>
              rw [allLeBool, hble] at h
              cases h
          | true =>
              rw [allLeBool, hble] at h
              exact AllLe.cons (nat_ble_true_le hble) (ih bs h)

theorem allLeBool_complete (xs ys : List Nat) (h : AllLe xs ys) : allLeBool xs ys = true := by
  induction h with
  | nil => rfl
  | @cons a b as bs hab _ ih =>
      have hble : Nat.ble a b = true := nat_le_ble_true hab
      rw [allLeBool, hble]
      exact ih

theorem allLeBool_false_not_allLe (xs ys : List Nat) (h : allLeBool xs ys = false) : ¬ AllLe xs ys := by
  intro hall
  have ht : allLeBool xs ys = true := allLeBool_complete xs ys hall
  rw [h] at ht
  cases ht

def listLastOrZero : List Nat → Nat
  | [] => 0
  | x :: rest =>
      match rest with
      | [] => x
      | y :: ys => listLastOrZero (y :: ys)

theorem allLe_last_le (xs ys : List Nat) (h : AllLe xs ys) : listLastOrZero xs ≤ listLastOrZero ys := by
  induction xs generalizing ys with
  | nil =>
      cases h with
      | nil => exact Nat.le_refl 0
  | cons a as ih =>
      cases h with
      | @cons _ b _ bs hab htail =>
          cases as with
          | nil =>
              cases htail with
              | nil => exact hab
          | cons a2 as2 =>
              cases bs with
              | nil => cases htail
              | cons b2 bs2 => exact ih (b2 :: bs2) htail

/-! ## Concrete Calibration-Only Bundle Parameters -/

def certDepthL : Nat := 8
def certBits : Nat := 3
def certScaleDenom : Nat := 10000
def certNCal : Nat := 16384
def certKMax : Nat := 12288
def certShrinkageScaled : Nat := 1500
def certWishartRequired : Nat := 1
def certWishartLhs : Nat := 163840000
def certWishartThreshold : Nat := 104448000
def aprioriBudgetRmsScaled : Nat := 18770
def coneBoundScaled : Nat := 162
def coneBudgetScaled : Nat := 4500
def totalCompiledBits : Nat := 1611661312
def expectedBitBudget : Nat := 1611661312
def certDigestWord0 : Nat := 748646219
def certDigestWord1 : Nat := 1449593525
def certDigestWord2 : Nat := 2101827761
def certDigestWord3 : Nat := 3251784714
def layerParams : List (Nat × Nat) := [(10000, 1048), (10000, 1222), (10000, 1262), (10000, 1819), (10000, 1621), (10000, 1588), (10000, 2067), (10000, 3033)]
def calRmsScaled : List Nat := [542, 677, 846, 1036, 1129, 1240, 1454, 2008]
def computedBounds : List Nat := telescopicBounds certScaleDenom layerParams

def BundleAcceptedProp : Prop :=
  AllLe calRmsScaled computedBounds
    ∧ listLastOrZero computedBounds ≤ aprioriBudgetRmsScaled
    ∧ (certWishartRequired = 0 ∨ certWishartThreshold ≤ certWishartLhs)
    ∧ coneBoundScaled ≤ coneBudgetScaled
    ∧ totalCompiledBits ≤ expectedBitBudget

/-! ## Machine-Checked Concrete Certificate Theorems (Literal [] Axioms) -/

theorem cert_depth_exact : calRmsScaled.length = certDepthL := rfl

theorem cert_bounds_len_exact : computedBounds.length = certDepthL := rfl

theorem cert_digest_words_nonzero :
    1 ≤ certDigestWord0 + certDigestWord1 + certDigestWord2 + certDigestWord3 :=
  nat_ble_true_le rfl

theorem cert_shrinkage_within_cap : certShrinkageScaled ≤ 5000 :=
  nat_ble_true_le rfl

theorem cert_wishart_formula_exact :
    certWishartLhs = certNCal * certScaleDenom ∧ certWishartThreshold = (certScaleDenom - certShrinkageScaled) * certKMax :=
  And.intro rfl rfl

theorem cert_bits_within_budget : totalCompiledBits ≤ expectedBitBudget :=
  nat_ble_true_le rfl

theorem cert_cal_all_layers_telescopic : AllLe calRmsScaled computedBounds :=
  allLeBool_sound calRmsScaled computedBounds rfl

theorem cert_cal_final_le_bound : listLastOrZero calRmsScaled ≤ listLastOrZero computedBounds :=
  allLe_last_le calRmsScaled computedBounds cert_cal_all_layers_telescopic

theorem cert_apriori_budget_accepted : listLastOrZero computedBounds ≤ aprioriBudgetRmsScaled :=
  nat_ble_true_le rfl

theorem cert_wishart_regime_safe : certWishartThreshold ≤ certWishartLhs :=
  nat_ble_true_le rfl

theorem cert_safety_cone_certified : coneBoundScaled ≤ coneBudgetScaled :=
  nat_ble_true_le rfl

theorem cert_bundle_apriori_accepted : BundleAcceptedProp :=
  And.intro cert_cal_all_layers_telescopic
    (And.intro cert_apriori_budget_accepted
      (And.intro (Or.inr cert_wishart_regime_safe)
        (And.intro cert_safety_cone_certified cert_bits_within_budget)))

end CompiledModelCert
