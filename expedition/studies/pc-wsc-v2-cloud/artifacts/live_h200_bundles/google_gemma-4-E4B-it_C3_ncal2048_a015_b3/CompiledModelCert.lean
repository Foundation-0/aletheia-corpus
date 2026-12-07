/-
SPDX-License-Identifier: Apache-2.0
pcwsc: Standalone Pure-Init Lean 4.36.0 Compiled Model Certificate
Source cert_core_sha256: 6d5fd17bb661066743474f2e54f8f510084a5262403621c21a2fafac774ec81c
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
def certNCal : Nat := 2048
def certKMax : Nat := 10240
def certShrinkageScaled : Nat := 1500
def certWishartRequired : Nat := 1
def certWishartLhs : Nat := 20480000
def certWishartThreshold : Nat := 87040000
def aprioriBudgetRmsScaled : Nat := 7153
def coneBoundScaled : Nat := 21164
def coneBudgetScaled : Nat := 4500
def totalCompiledBits : Nat := 787087360
def expectedBitBudget : Nat := 787087360
def certDigestWord0 : Nat := 1834996091
def certDigestWord1 : Nat := 3059811943
def certDigestWord2 : Nat := 1128746798
def certDigestWord3 : Nat := 1425601808
def layerParams : List (Nat × Nat) := [(11625, 2095), (11625, 6240), (11625, 5532), (11625, 8127), (11625, 12042), (11625, 16059), (11625, 16176), (11625, 13853)]
def calRmsScaled : List Nat := [400, 944, 1086, 1855, 2807, 3819, 3756, 2961]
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

theorem cert_apriori_budget_rejected : aprioriBudgetRmsScaled + 1 ≤ listLastOrZero computedBounds :=
  nat_ble_true_le rfl

theorem cert_overfit_obstruction_rejected : certWishartLhs + 1 ≤ certWishartThreshold :=
  nat_ble_true_le rfl

theorem cert_safety_cone_exceeded : coneBudgetScaled + 1 ≤ coneBoundScaled :=
  nat_ble_true_le rfl

theorem cert_bundle_apriori_rejected : ¬ BundleAcceptedProp :=
  by
    intro h
    cases h.2.2.1 with
    | inl hzero => cases hzero
    | inr hwish => exact nat_lt_not_le cert_overfit_obstruction_rejected hwish

end CompiledModelCert
