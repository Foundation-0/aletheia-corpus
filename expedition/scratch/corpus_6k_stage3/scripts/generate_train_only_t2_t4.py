"""Clean-Room Train-Only Hard T2-T4 Pure-Init Lean 4.36.0 Problem Generator (seeds 101..120).

Generates 300 genuinely new, non-overlapping T2-T4 Pure-Init Lean 4.36.0 theorem proving tasks
(100 T2, 100 T3, 100 T4 across seeds [101..120], strictly disjoint from eval seeds [42, 1337, 2026]),
verifies:
  1. 100% mathematical soundness & Pure-Init provability live on Lean 4.36.0 (`R1-R5`, 0 forbidden axioms)
     using an internal soundness witness (NEVER leaked to teachers or saved as teacher output),
  2. 0 exact match, 0 normalized AST overlap, AND 0 13-gram overlap against the 120 held-out eval tasks
     (checked on BOTH theorem_signature AND prelude_code + theorem_signature).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any, Sequence

os.environ["CUDA_VISIBLE_DEVICES"] = ""

WC_SPEC_SRC = Path("[REDACTED_SECRET:unix_home_path]/Projects/wc-spec/src")
if str(WC_SPEC_SRC) not in sys.path:
    sys.path.insert(0, str(WC_SPEC_SRC))

from wc_spec.eval.fresh_lean_gen import DEFAULT_EVAL_SEEDS, benchmark_fingerprint, generate_multiseed_benchmark
from wc_spec.eval.lean_oracle import Lean4Oracle, check_contamination, detect_lean_version
from wc_spec.harnesses.protocol import DEFAULT_TOOLCHAIN, PURE_INIT_ALLOWED_AXIOMS, LeanTask, ProverAttempt

TRAIN_SALT = "wc_spec_stage3_train_only_t2_t4_2026_12"
TRAIN_SEEDS: tuple[int, ...] = tuple(range(101, 121))  # 20 seeds: 101..120

FRACQ_PRELUDE = """structure FracQ where
  numer : Int
  denom : Nat
  denom_pos : 0 < denom

def FracQ.equiv (r s : FracQ) : Prop :=
  r.numer * Int.ofNat s.denom = s.numer * Int.ofNat r.denom

def FracQ.leq (r s : FracQ) : Prop :=
  r.numer * Int.ofNat s.denom ≤ s.numer * Int.ofNat r.denom

def FracQ.plus (r s : FracQ) : FracQ :=
  { numer := r.numer * Int.ofNat s.denom + s.numer * Int.ofNat r.denom
    denom := r.denom * s.denom
    denom_pos := Nat.mul_pos r.denom_pos s.denom_pos }

def FracQ.stretch (m : Nat) (_hm : 0 < m) (r : FracQ) : FracQ :=
  { numer := Int.ofNat m * r.numer
    denom := r.denom
    denom_pos := r.denom_pos }

def FracQ.convex (a b : Nat) (hab : 0 < a + b) (r s : FracQ) : FracQ :=
  { numer := Int.ofNat a * r.numer * Int.ofNat s.denom + Int.ofNat b * s.numer * Int.ofNat r.denom
    denom := (a + b) * (r.denom * s.denom)
    denom_pos := Nat.mul_pos hab (Nat.mul_pos r.denom_pos s.denom_pos) }"""

TREEN_PRELUDE = """inductive TreeN where
  | tip (val : Nat)
  | fork (left right : TreeN)

def TreeN.weight : TreeN → Nat
  | .tip v => v
  | .fork l r => l.weight + r.weight

def TreeN.tips : TreeN → Nat
  | .tip _ => 1
  | .fork l r => l.tips + r.tips

def TreeN.mirror : TreeN → TreeN
  | .tip v => .tip v
  | .fork l r => .fork r.mirror l.mirror

def TreeN.transform (f : Nat → Nat) : TreeN → TreeN
  | .tip v => .tip (f v)
  | .fork l r => .fork (l.transform f) (r.transform f)"""

MAT2Z_PRELUDE = """structure Vec2Z where
  c0 : Int
  c1 : Int

structure Mat2Z where
  r11 : Int
  r12 : Int
  r21 : Int
  r22 : Int

def Mat2Z.prod (P Q : Mat2Z) : Mat2Z :=
  { r11 := P.r11 * Q.r11 + P.r12 * Q.r21
    r12 := P.r11 * Q.r12 + P.r12 * Q.r22
    r21 := P.r21 * Q.r11 + P.r22 * Q.r21
    r22 := P.r21 * Q.r12 + P.r22 * Q.r22 }

def Mat2Z.act (P : Mat2Z) (v : Vec2Z) : Vec2Z :=
  { c0 := P.r11 * v.c0 + P.r12 * v.c1
    c1 := P.r21 * v.c0 + P.r22 * v.c1 }

def Mat2Z.iter (P : Mat2Z) : Nat → Vec2Z → Vec2Z
  | 0, v => v
  | n + 1, v => Mat2Z.act P (Mat2Z.iter P n v)

def Mat2Z.det (P : Mat2Z) : Int :=
  P.r11 * P.r22 - P.r12 * P.r21

def Mat2Z.tr (P : Mat2Z) : Int :=
  P.r11 + P.r22

def Mat2Z.adj (P : Mat2Z) : Mat2Z :=
  { r11 := P.r22, r12 := -P.r12, r21 := -P.r21, r22 := P.r11 }

def Mat2Z.lowerShear (k : Int) : Mat2Z :=
  { r11 := 1, r12 := 0, r21 := k, r22 := 1 }

def Mat2Z.orth2 (a b : Int) : Mat2Z :=
  { r11 := a, r12 := -b, r21 := b, r22 := a }

def Vec2Z.inner (u v : Vec2Z) : Int :=
  u.c0 * v.c0 + u.c1 * v.c1

def Vec2Z.normSq (v : Vec2Z) : Int :=
  v.c0 * v.c0 + v.c1 * v.c1"""


class _PRNG:
    def __init__(self, seed: int, tier: str, idx: int) -> None:
        self._prefix = f"{TRAIN_SALT}|seed={seed}|tier={tier}|idx={idx}|".encode("ascii")
        self._c = 0

    def next_u64(self) -> int:
        d = hashlib.sha256(self._prefix + str(self._c).encode("ascii")).digest()
        self._c += 1
        return int.from_bytes(d[:8], "big")

    def randint(self, lo: int, hi: int) -> int:
        return lo + (self.next_u64() % (hi - lo + 1))


def _gen_train_t2(seed: int, idx: int) -> tuple[LeanTask, str, str]:
    rng = _PRNG(seed, "T2", idx)
    sub = idx % 5
    name = f"tr_s{seed}_t2_{idx:02d}"
    task_id = f"train_s{seed}_T2_{idx:02d}"

    if sub == 0:
        a, b = rng.randint(2, 13), rng.randint(2, 13)
        c, d = rng.randint(2, 13), rng.randint(2, 13)
        k = rng.randint(1, 31)
        prelude = ""
        sig = (
            f"theorem {name} (u v : Int) : "
            f"0 ≤ ({a} * u + {b} * v) * ({a} * u + {b} * v) + "
            f"({c} * u - {d} * v) * ({c} * u - {d} * v) + {k}"
        )
        witness = (
            "by\n"
            f"  have h1 : 0 ≤ ({a} * u + {b} * v) * ({a} * u + {b} * v) := by\n"
            f"    cases Int.le_total 0 ({a} * u + {b} * v) with\n"
            "    | inl hp => exact Int.mul_nonneg hp hp\n"
            "    | inr hn => exact Int.mul_nonneg_of_nonpos_of_nonpos hn hn\n"
            f"  have h2 : 0 ≤ ({c} * u - {d} * v) * ({c} * u - {d} * v) := by\n"
            f"    cases Int.le_total 0 ({c} * u - {d} * v) with\n"
            "    | inl hp => exact Int.mul_nonneg hp hp\n"
            "    | inr hn => exact Int.mul_nonneg_of_nonpos_of_nonpos hn hn\n"
            "  omega"
        )
        subfamily = "t2_train_sos_pair"
    elif sub == 1:
        a, b = rng.randint(2, 11), rng.randint(2, 11)
        k = rng.randint(1, 29)
        prelude = ""
        sig = (
            f"theorem {name} (u v : Int) : "
            f"({a} * u + {b} * v) * ({a} * u + {b} * v) ≤ "
            f"{a * a + b * b} * (u * u + v * v) + {k}"
        )
        witness = (
            "by\n"
            f"  have hsq : 0 ≤ ({b} * u - {a} * v) * ({b} * u - {a} * v) := by\n"
            f"    cases Int.le_total 0 ({b} * u - {a} * v) with\n"
            "    | inl hp => exact Int.mul_nonneg hp hp\n"
            "    | inr hn => exact Int.mul_nonneg_of_nonpos_of_nonpos hn hn\n"
            f"  have h1 : ({a} * u + {b} * v) * ({a} * u + {b} * v) = "
            f"({a} * {a}) * (u * u) + ({a} * {b}) * (u * v) + ({a} * {b}) * (u * v) + ({b} * {b}) * (v * v) := by\n"
            "    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
            "    omega\n"
            f"  have h2 : ({b} * u - {a} * v) * ({b} * u - {a} * v) = "
            f"({b} * {b}) * (u * u) - ({a} * {b}) * (u * v) - ({a} * {b}) * (u * v) + ({a} * {a}) * (v * v) := by\n"
            "    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
            "    omega\n"
            "  rw [h1, Int.mul_add]\n"
            "  rw [h2] at hsq\n"
            "  omega"
        )
        subfamily = "t2_train_cauchy_2d"
    elif sub == 2:
        a, b = rng.randint(2, 17), rng.randint(2, 17)
        k = rng.randint(1, 23)
        prelude = ""
        sig = (
            f"theorem {name} (u v : Int) (hu : {a} ≤ u) (hv : {b} ≤ v) : "
            f"{a} * v + {b} * u ≤ u * v + {a * b + k}"
        )
        witness = (
            "by\n"
            f"  have h1 : 0 ≤ u - {a} := by omega\n"
            f"  have h2 : 0 ≤ v - {b} := by omega\n"
            "  have hm := Int.mul_nonneg h1 h2\n"
            f"  have hexp : (u - {a}) * (v - {b}) = u * v - {a} * v - {b} * u + {a * b} := by\n"
            "    simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm]\n"
            "    omega\n"
            "  omega"
        )
        subfamily = "t2_train_rect_bilinear_lb"
    elif sub == 3:
        m = rng.randint(2, 19)
        prelude = FRACQ_PRELUDE
        sig = (
            f"theorem {name} (r s t : FracQ) (hrs : FracQ.leq r s) : "
            f"FracQ.leq (FracQ.stretch {m} (by decide) (FracQ.plus r t)) "
            f"(FracQ.stretch {m} (by decide) (FracQ.plus s t))"
        )
        witness = (
            "by\n"
            "  simp only [FracQ.leq, FracQ.stretch, FracQ.plus] at hrs ⊢\n"
            f"  have hm : (0 : Int) ≤ Int.ofNat {m} * (Int.ofNat t.denom * Int.ofNat t.denom) := by\n"
            "    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))\n"
            "  have hmul := Int.mul_le_mul_of_nonneg_left hrs hm\n"
            "  have hcast : ∀ (x y : Nat), Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := by\n"
            "    intro x y; simp only [Int.ofNat_eq_natCast, Int.natCast_mul]\n"
            "  rw [hcast s.denom t.denom, hcast r.denom t.denom]\n"
            "  have hlhs : Int.ofNat "
            f"{m} * (r.numer * Int.ofNat t.denom + t.numer * Int.ofNat r.denom) * (Int.ofNat s.denom * Int.ofNat t.denom) =\n"
            f"      (Int.ofNat {m} * (Int.ofNat t.denom * Int.ofNat t.denom)) * (r.numer * Int.ofNat s.denom) +\n"
            f"      Int.ofNat {m} * t.numer * Int.ofNat r.denom * Int.ofNat s.denom * Int.ofNat t.denom := by\n"
            "    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
            "  have hrhs : Int.ofNat "
            f"{m} * (s.numer * Int.ofNat t.denom + t.numer * Int.ofNat s.denom) * (Int.ofNat r.denom * Int.ofNat t.denom) =\n"
            f"      (Int.ofNat {m} * (Int.ofNat t.denom * Int.ofNat t.denom)) * (s.numer * Int.ofNat r.denom) +\n"
            f"      Int.ofNat {m} * t.numer * Int.ofNat r.denom * Int.ofNat s.denom * Int.ofNat t.denom := by\n"
            "    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
            "  rw [hlhs, hrhs]\n"
            "  exact Int.add_le_add_right hmul _"
        )
        subfamily = "t2_train_fracq_plus_stretch_mono"
    else:
        w1, w2 = rng.randint(1, 15), rng.randint(1, 15)
        prelude = FRACQ_PRELUDE
        sig = (
            f"theorem {name} (r s : FracQ) (hrs : FracQ.leq r s) : "
            f"FracQ.leq (FracQ.convex {w1} {w2} (by decide) r s) s"
        )
        witness = (
            "by\n"
            "  simp only [FracQ.leq, FracQ.convex] at hrs ⊢\n"
            f"  have hc : (0 : Int) ≤ Int.ofNat {w1} * Int.ofNat s.denom := "
            "Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)\n"
            "  have hmul := Int.mul_le_mul_of_nonneg_left hrs hc\n"
            f"  have hcast : Int.ofNat (({w1} + {w2}) * (r.denom * s.denom)) = "
            f"(Int.ofNat {w1} + Int.ofNat {w2}) * (Int.ofNat r.denom * Int.ofNat s.denom) := by\n"
            "    simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_add]\n"
            "  rw [hcast]\n"
            f"  have hlhs : (Int.ofNat {w1} * r.numer * Int.ofNat s.denom + Int.ofNat {w2} * s.numer * Int.ofNat r.denom) * Int.ofNat s.denom =\n"
            f"      (Int.ofNat {w1} * Int.ofNat s.denom) * (r.numer * Int.ofNat s.denom) +\n"
            f"      Int.ofNat {w2} * s.numer * Int.ofNat r.denom * Int.ofNat s.denom := by\n"
            "    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
            f"  have hrhs : s.numer * ((Int.ofNat {w1} + Int.ofNat {w2}) * (Int.ofNat r.denom * Int.ofNat s.denom)) =\n"
            f"      (Int.ofNat {w1} * Int.ofNat s.denom) * (s.numer * Int.ofNat r.denom) +\n"
            f"      Int.ofNat {w2} * s.numer * Int.ofNat r.denom * Int.ofNat s.denom := by\n"
            "    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
            "  rw [hlhs, hrhs]\n"
            "  exact Int.add_le_add_right hmul _"
        )
        subfamily = "t2_train_fracq_convex_upper"

    task = LeanTask(
        task_id=task_id,
        theorem_name=name,
        theorem_signature=sig,
        mode="prove",
        toolchain=DEFAULT_TOOLCHAIN,
        allow_mathlib=False,
        allowed_axioms=PURE_INIT_ALLOWED_AXIOMS,
        prelude_code=prelude,
        tier="T2",
        seed=seed,
    )
    return task, witness, subfamily


def _gen_train_t3(seed: int, idx: int) -> tuple[LeanTask, str, str]:
    rng = _PRNG(seed, "T3", idx)
    sub = idx % 5
    name = f"tr_s{seed}_t3_{idx:02d}"
    task_id = f"train_s{seed}_T3_{idx:02d}"
    tag = f"tr{seed}_{idx:02d}"

    if sub == 0:
        a, b = rng.randint(2, 15), rng.randint(1, 19)
        prelude = (
            f"def scoreList_{tag} : List Nat → Nat\n"
            "  | [] => 0\n"
            f"  | h :: t => {a} * h + {b} + scoreList_{tag} t"
        )
        sig = f"theorem {name} (p : Nat → Bool) (xs : List Nat) : scoreList_{tag} (xs.filter p) ≤ scoreList_{tag} xs"
        witness = (
            "by\n"
            "  induction xs with\n"
            f"  | nil => simp [scoreList_{tag}]\n"
            "  | cons h t ih =>\n"
            "    cases hp : p h\n"
            f"    · simp [List.filter, hp, scoreList_{tag}]\n"
            "      omega\n"
            f"    · simp [List.filter, hp, scoreList_{tag}]\n"
            "      omega"
        )
        subfamily = "t3_train_list_filter_le"
    elif sub == 1:
        a, b = rng.randint(2, 15), rng.randint(1, 19)
        prelude = (
            f"def linSum_{tag} : List Nat → Nat\n"
            "  | [] => 0\n"
            f"  | h :: t => {a} * h + {b} + linSum_{tag} t"
        )
        sig = f"theorem {name} (xs : List Nat) : linSum_{tag} xs.reverse = linSum_{tag} xs"
        witness = (
            "by\n"
            f"  have happ : ∀ ys zs : List Nat, linSum_{tag} (ys ++ zs) = linSum_{tag} ys + linSum_{tag} zs := by\n"
            "    intro ys zs\n"
            "    induction ys with\n"
            f"    | nil => simp [linSum_{tag}]\n"
            "    | cons y ys ihy =>\n"
            f"      simp only [List.cons_append, linSum_{tag}, ihy]\n"
            "      omega\n"
            "  induction xs with\n"
            f"  | nil => simp [linSum_{tag}]\n"
            "  | cons h t ih =>\n"
            f"    rw [List.reverse_cons, happ, ih]\n"
            f"    simp only [linSum_{tag}]\n"
            "    omega"
        )
        subfamily = "t3_train_list_rev_score"
    elif sub == 2:
        a, b = rng.randint(2, 15), rng.randint(1, 19)
        prelude = TREEN_PRELUDE
        sig = (
            f"theorem {name} (t : TreeN) : "
            f"(t.mirror.transform (fun z => {a} * z + {b})).weight = {a} * t.weight + {b} * t.tips"
        )
        witness = (
            "by\n"
            "  induction t with\n"
            "  | tip v => simp [TreeN.mirror, TreeN.transform, TreeN.weight, TreeN.tips]\n"
            "  | fork l r ihl ihr =>\n"
            "    simp only [TreeN.mirror, TreeN.transform, TreeN.weight, TreeN.tips, ihl, ihr]\n"
            "    omega"
        )
        subfamily = "t3_train_treen_mirror_transform"
    elif sub == 3:
        a, b = rng.randint(2, 15), rng.randint(1, 19)
        prelude = (
            f"def directW_{tag} : List Nat → Nat\n"
            "  | [] => 0\n"
            f"  | h :: t => {a} * h + {b} + directW_{tag} t\n\n"
            f"def foldW_{tag} (acc : Nat) : List Nat → Nat\n"
            "  | [] => acc\n"
            f"  | h :: t => foldW_{tag} (acc + {a} * h + {b}) t"
        )
        sig = f"theorem {name} (acc : Nat) (xs : List Nat) : foldW_{tag} acc xs = acc + directW_{tag} xs"
        witness = (
            "by\n"
            "  induction xs generalizing acc with\n"
            f"  | nil => simp [foldW_{tag}, directW_{tag}]\n"
            "  | cons h t ih =>\n"
            f"    simp only [foldW_{tag}, directW_{tag}]\n"
            f"    rw [ih (acc + {a} * h + {b})]\n"
            "    omega"
        )
        subfamily = "t3_train_tailrec_equiv"
    else:
        m = rng.randint(5, 31)
        a, b = rng.randint(2, 13), rng.randint(1, 17)
        prelude = (
            f"def stepMod_{tag} (st inp : Nat) : Nat := (st + {m} * ({a} * inp + {b})) % {m}\n\n"
            f"def execMod_{tag} (st : Nat) : List Nat → Nat\n"
            f"  | [] => st % {m}\n"
            f"  | u :: rest => execMod_{tag} (stepMod_{tag} st u) rest"
        )
        sig = f"theorem {name} (st : Nat) (us : List Nat) : execMod_{tag} st us = st % {m}"
        witness = (
            "by\n"
            "  induction us generalizing st with\n"
            f"  | nil => rfl\n"
            "  | cons u rest ih =>\n"
            f"    rw [execMod_{tag}, ih, stepMod_{tag}, Nat.mod_mod, Nat.add_mul_mod_self_left]"
        )
        subfamily = "t3_train_state_congruence"

    task = LeanTask(
        task_id=task_id,
        theorem_name=name,
        theorem_signature=sig,
        mode="prove",
        toolchain=DEFAULT_TOOLCHAIN,
        allow_mathlib=False,
        allowed_axioms=PURE_INIT_ALLOWED_AXIOMS,
        prelude_code=prelude,
        tier="T3",
        seed=seed,
    )
    return task, witness, subfamily


def _gen_train_t4(seed: int, idx: int) -> tuple[LeanTask, str, str]:
    rng = _PRNG(seed, "T4", idx)
    sub = idx % 5
    name = f"tr_s{seed}_t4_{idx:02d}"
    task_id = f"train_s{seed}_T4_{idx:02d}"

    if sub == 0:
        k1, k2 = rng.randint(2, 19), rng.randint(2, 19)
        prelude = MAT2Z_PRELUDE
        sig = (
            f"theorem {name} (P : Mat2Z) : "
            f"Mat2Z.det (Mat2Z.prod (Mat2Z.lowerShear {k1}) (Mat2Z.prod P (Mat2Z.lowerShear {k2}))) = Mat2Z.det P"
        )
        witness = (
            "by\n"
            "  simp only [Mat2Z.det, Mat2Z.prod, Mat2Z.lowerShear, Int.one_mul, Int.mul_one, "
            "Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero, "
            "Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
            "  omega"
        )
        subfamily = "t4_train_double_lower_shear_det"
    elif sub == 1:
        a, b = rng.randint(2, 17), rng.randint(2, 17)
        prelude = MAT2Z_PRELUDE
        sig = (
            f"theorem {name} (P Q : Mat2Z) : "
            f"Mat2Z.tr (Mat2Z.prod {{ r11 := {a} * P.r11, r12 := P.r12, r21 := P.r21, r22 := {b} * P.r22 }} Q) = "
            f"Mat2Z.tr (Mat2Z.prod Q {{ r11 := {a} * P.r11, r12 := P.r12, r21 := P.r21, r22 := {b} * P.r22 }})"
        )
        witness = (
            "by\n"
            "  simp only [Mat2Z.tr, Mat2Z.prod, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
            "  omega"
        )
        subfamily = "t4_train_scaled_trace_comm"
    elif sub == 2:
        a, b = rng.randint(1, 13), rng.randint(1, 13)
        prelude = MAT2Z_PRELUDE
        sig = (
            f"theorem {name} (v : Vec2Z) : "
            f"Vec2Z.normSq (Mat2Z.act (Mat2Z.orth2 {a} {b}) v) = {a * a + b * b} * Vec2Z.normSq v"
        )
        witness = (
            "by\n"
            "  simp only [Vec2Z.normSq, Mat2Z.act, Mat2Z.orth2]\n"
            f"  have h1 : ({a} * v.c0 + -{b} * v.c1) * ({a} * v.c0 + -{b} * v.c1) = "
            f"({a} * {a}) * (v.c0 * v.c0) - ({a} * {b}) * (v.c0 * v.c1) - ({a} * {b}) * (v.c0 * v.c1) + ({b} * {b}) * (v.c1 * v.c1) := by\n"
            "    simp only [Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg, "
            "Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
            "    omega\n"
            f"  have h2 : ({b} * v.c0 + {a} * v.c1) * ({b} * v.c0 + {a} * v.c1) = "
            f"({b} * {b}) * (v.c0 * v.c0) + ({a} * {b}) * (v.c0 * v.c1) + ({a} * {b}) * (v.c0 * v.c1) + ({a} * {a}) * (v.c1 * v.c1) := by\n"
            "    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
            "    omega\n"
            "  rw [h1, h2, Int.mul_add]\n"
            "  omega"
        )
        subfamily = "t4_train_orth2_norm_scaling"
    elif sub == 3:
        c1, c2 = rng.randint(2, 17), rng.randint(2, 17)
        prelude = MAT2Z_PRELUDE
        sig = (
            f"theorem {name} (d u y : Int) (n : Nat) : "
            f"(Mat2Z.iter {{ r11 := d, r12 := 0, r21 := {c1} * u, r22 := {c2} * d }} n {{ c0 := 0, c1 := y }}).c0 = 0"
        )
        witness = (
            "by\n"
            "  induction n with\n"
            "  | zero => rfl\n"
            "  | succ n ih =>\n"
            "    simp [Mat2Z.iter, Mat2Z.act, ih]"
        )
        subfamily = "t4_train_lower_tri_iter_subspace"
    else:
        c1, c2 = rng.randint(2, 11), rng.randint(2, 11)
        prelude = MAT2Z_PRELUDE
        sig = (
            f"theorem {name} (P : Mat2Z) (v : Vec2Z) : "
            f"Mat2Z.act (Mat2Z.prod P (Mat2Z.adj P)) {{ c0 := {c1} * v.c0, c1 := {c2} * v.c1 }} = "
            f"{{ c0 := Mat2Z.det P * ({c1} * v.c0), c1 := Mat2Z.det P * ({c2} * v.c1) }}"
        )
        witness = (
            "by\n"
            "  simp only [Mat2Z.act, Mat2Z.prod, Mat2Z.adj, Mat2Z.det]\n"
            "  congr 1\n"
            "  · simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, "
            "Int.mul_neg, Int.neg_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
            "    omega\n"
            "  · simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, "
            "Int.mul_neg, Int.neg_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
            "    omega"
        )
        subfamily = "t4_train_adjugate_identity"

    task = LeanTask(
        task_id=task_id,
        theorem_name=name,
        theorem_signature=sig,
        mode="prove",
        toolchain=DEFAULT_TOOLCHAIN,
        allow_mathlib=False,
        allowed_axioms=PURE_INIT_ALLOWED_AXIOMS,
        prelude_code=prelude,
        tier="T4",
        seed=seed,
    )
    return task, witness, subfamily


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate and verify train-only T2-T4 Pure-Init tasks.")
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_6k_stage3"),
    )
    parser.add_argument("--per-tier-per-seed", type=int, default=5)
    parser.add_argument("--lean-workers", type=int, default=12)
    args = parser.parse_args()

    t0 = time.perf_counter()
    assert not (set(TRAIN_SEEDS) & set(DEFAULT_EVAL_SEEDS)), "Train seeds must be disjoint from eval seeds!"

    items: list[tuple[LeanTask, str, str]] = []
    for seed in TRAIN_SEEDS:
        for idx in range(args.per_tier_per_seed):
            items.append(_gen_train_t2(seed, idx))
            items.append(_gen_train_t3(seed, idx))
            items.append(_gen_train_t4(seed, idx))

    # 1. Strict 0-overlap audit against the exact 120 held-out eval tasks
    eval_problems = generate_multiseed_benchmark(DEFAULT_EVAL_SEEDS, per_tier=10)
    eval_fp = benchmark_fingerprint(eval_problems)
    eval_stmts = [p.task.theorem_signature for p in eval_problems]
    eval_fulls = [f"{p.task.prelude_code}\n{p.task.theorem_signature}" for p in eval_problems]

    train_stmts = [t.theorem_signature for t, _, _ in items]
    train_fulls = [f"{t.prelude_code}\n{t.theorem_signature}" for t, _, _ in items]

    c_stmt = check_contamination(train_stmts, eval_stmts, ngram_size=13)
    c_full_vs_stmt = check_contamination(train_fulls, eval_stmts, ngram_size=13)
    c_stmt_vs_full = check_contamination(train_stmts, eval_fulls, ngram_size=13)
    if not (c_stmt["zero_leak_pass"] and c_full_vs_stmt["zero_leak_pass"] and c_stmt_vs_full["zero_leak_pass"]):
        raise RuntimeError(
            f"Train-only generator leaked vs eval! c_stmt={c_stmt}, c_full={c_full_vs_stmt}, c_s2f={c_stmt_vs_full}"
        )

    # 2. Live Lean 4.36.0 soundness check on 100% of generated tasks (witness NOT exported as teacher proof!)
    oracle = Lean4Oracle(default_timeout_sec=15.0)
    lean_ver = detect_lean_version(oracle.lean_bin)

    def _check_one(item: tuple[LeanTask, str, str]) -> tuple[str, bool, str]:
        task, witness, _ = item
        v = oracle.verify(task, ProverAttempt(task_id=task.task_id, proof_source=witness, full_declaration=False))
        ok = bool(v.passed and not v.forbidden_axioms and v.r1_purity_pass and v.r2_statement_pass and v.r3_non_vacuous_pass and v.r5_policy_pass)
        return task.task_id, ok, v.error_diagnostic[:300]

    failed: list[tuple[str, str]] = []
    with ThreadPoolExecutor(max_workers=args.lean_workers) as pool:
        for fut in as_completed([pool.submit(_check_one, it) for it in items]):
            tid, ok, err = fut.result()
            if not ok:
                failed.append((tid, err))

    if failed:
        for tid, err in failed[:10]:
            print(f"FAIL {tid}: {err}", file=sys.stderr)
        raise RuntimeError(f"{len(failed)}/{len(items)} generated train tasks failed live Lean soundness check!")

    # 3. Export bare tasks (NO reference proof attached — teachers solve from scratch!)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    tasks_path = args.out_dir / "train_only_t2_t4_tasks.jsonl"
    with tasks_path.open("w", encoding="utf-8", newline="\n") as fh:
        for task, _, subfamily in items:
            rec = {
                "task_id": task.task_id,
                "source": "train_only_synthetic_t2_t4",
                "tier": task.tier,
                "subfamily": subfamily,
                "seed": task.seed,
                "theorem_name": task.theorem_name,
                "theorem_signature": task.theorem_signature,
                "prelude_code": task.prelude_code,
            }
            fh.write(json.dumps(rec, sort_keys=True, ensure_ascii=True) + "\n")

    summary = {
        "schema": "wc_spec.stage3_train_only_t2_t4_stats.v1",
        "lean_version": lean_ver,
        "train_seeds": list(TRAIN_SEEDS),
        "eval_seeds": list(DEFAULT_EVAL_SEEDS),
        "eval_fingerprint_sha256": eval_fp,
        "total_tasks": len(items),
        "live_soundness_verified": len(items),
        "by_tier": dict(sorted(Counter(t.tier for t, _, _ in items).items())),
        "by_subfamily": dict(sorted(Counter(sf for _, _, sf in items).items())),
        "eval_disjointness": {
            "stmt_vs_eval_stmt": c_stmt,
            "full_vs_eval_stmt": c_full_vs_stmt,
            "stmt_vs_eval_full": c_stmt_vs_full,
            "zero_leak_pass": True,
        },
        "elapsed_sec": round(time.perf_counter() - t0, 2),
    }
    (args.out_dir / "train_only_t2_t4_stats.json").write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
