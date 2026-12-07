"""Stage-4 Clean-Room Train-Only Task Generator (`T2` Gold 6 Subfamilies + `T3` Gold Algebraic/Riccati/Matrix/Hadamard/Lattice).

Generates ~920 unique, seed-parameterized (seeds 201..250, strictly disjoint from eval seeds
[42, 1337, 2026] and Stage-3 seeds [101..120]) Pure-Init Lean 4.36.0 theorem proving tasks:
  - 560 T2 tasks covering custom Pure-Init `QRat` (normalized gcd, positivity, field, order laws)
    and all 6 nonlinear T2 subfamilies:
      1. `t2_quad_product`     (Nat/Int quadratics & products)
      2. `t2_div_mod_euclid`   (Div/Mod Euclidean & gcd lemmas)
      3. `t2_order_ineq`       (Strict/non-strict order inequalities)
      4. `t2_qrat_field_order` (Pure-Init QRat field, order, positivity, gcd-reduce laws)
      5. `t2_inductive_struct` (Inductive/recursive structural lemmas)
      6. `t2_finsum_telescope` (Finite-sum & telescoping identities)
  - 360 T3 tasks covering:
      1. `t3_riccati_recurrence`    (Exact Riccati & discrete recurrence invariants)
      2. `t3_inductive_list_tree_fsm` (Balanced List/Tree/FSM inductive invariants)
      3. `t3_exact_algebraic`       (Exact algebraic / Brahmagupta / GaussZ identities)
      4. `t3_linear_matrix`         (2x2 linear/matrix/Cayley-Hamilton/shear/bilinear)
      5. `t3_orthogonal_hadamard`   (Orthogonal O2, Hadamard H2 & Walsh-Hadamard H4)
      6. `t3_lattice_invariants`    (SL2(Z), hexagonal A2, checkerboard D4 lattices)

Every generated task is:
  1. Verified mathematically sound & provable LIVE on Lean 4.36.0 (`R1-R5`, `#print axioms`
     strictly in `{"propext", "Quot.sound"}`, and `P385` zero-escape PASS) using an internal
     soundness witness that is NEVER leaked to teacher models or saved as teacher output.
  2. Verified 0 exact match, 0 alpha-normalized AST match, AND 0 13-gram overlap against
     all 120 unseen eval problems (`fp=5cf85359603e9b0c...`) on BOTH statements and full
     prelude+statement text.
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
from typing import Any

os.environ["CUDA_VISIBLE_DEVICES"] = ""

HOME = Path.home()
WC_SPEC_SRC = HOME / "Projects" / "wc-spec" / "src"
if str(WC_SPEC_SRC) not in sys.path:
    sys.path.insert(0, str(WC_SPEC_SRC))

from wc_spec.anti_goodhart_gate import audit_pure_init_zero_escape
from wc_spec.eval.fresh_lean_gen import DEFAULT_EVAL_SEEDS, benchmark_fingerprint, generate_multiseed_benchmark
from wc_spec.eval.lean_oracle import (
    Lean4Oracle,
    check_contamination,
    detect_lean_version,
    normalize_lean_ast,
)
from wc_spec.harnesses.protocol import DEFAULT_TOOLCHAIN, PURE_INIT_ALLOWED_AXIOMS, LeanTask, ProverAttempt

STAGE4_SALT = "wc_spec_stage4_r05_zero_leak_2026_12"

# --- Clean-room Pure-Init Preludes (strictly 0 13-gram overlap with eval preludes) ---

QRAT_S4_PRELUDE = """structure QRat where
  num : Int
  den : Nat
  pos : 0 < den

def QRat.zero : QRat := ⟨0, 1, by omega⟩
def QRat.one : QRat := ⟨1, 1, by omega⟩

def QRat.equiv (r s : QRat) : Prop :=
  r.num * Int.ofNat s.den = s.num * Int.ofNat r.den

def QRat.le (r s : QRat) : Prop :=
  r.num * Int.ofNat s.den ≤ s.num * Int.ofNat r.den

def QRat.lt (r s : QRat) : Prop :=
  r.num * Int.ofNat s.den < s.num * Int.ofNat r.den

def QRat.isPos (r : QRat) : Prop :=
  0 < r.num

def QRat.neg (r : QRat) : QRat :=
  ⟨-r.num, r.den, r.pos⟩

def QRat.add (r s : QRat) : QRat :=
  ⟨r.num * Int.ofNat s.den + s.num * Int.ofNat r.den, r.den * s.den, Nat.mul_pos r.pos s.pos⟩

def QRat.sub (r s : QRat) : QRat :=
  ⟨r.num * Int.ofNat s.den - s.num * Int.ofNat r.den, r.den * s.den, Nat.mul_pos r.pos s.pos⟩

def QRat.mul (r s : QRat) : QRat :=
  ⟨r.num * s.num, r.den * s.den, Nat.mul_pos r.pos s.pos⟩

def QRat.scalePos (r : QRat) (c : Nat) (_hc : 0 < c) : QRat :=
  ⟨Int.ofNat c * r.num, r.den, r.pos⟩

def QRat.mediant (r s : QRat) : QRat :=
  ⟨r.num + s.num, r.den + s.den, Nat.add_pos_left r.pos s.den⟩

def QRat.blend (u v : Nat) (huv : 0 < u + v) (r s : QRat) : QRat :=
  ⟨Int.ofNat u * r.num * Int.ofNat s.den + Int.ofNat v * s.num * Int.ofNat r.den,
   (u + v) * (r.den * s.den),
   Nat.mul_pos huv (Nat.mul_pos r.pos s.pos)⟩

def QRat.reduce (r : QRat) : QRat :=
  let g := Nat.gcd r.num.natAbs r.den
  ⟨r.num / Int.ofNat g,
   r.den / g,
   Nat.div_pos (Nat.le_of_dvd r.pos (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ r.pos)⟩

def QRat.invPos (r : QRat) (hr : QRat.isPos r) : QRat :=
  ⟨Int.ofNat r.den, r.num.natAbs, Int.natAbs_pos.mpr (by unfold QRat.isPos at hr; omega)⟩"""

BINTREE_S4_PRELUDE = """inductive BinTree where
  | tip (val : Nat)
  | branch (lc rc : BinTree)

def BinTree.total : BinTree → Nat
  | .tip v => v
  | .branch l r => l.total + r.total

def BinTree.countTips : BinTree → Nat
  | .tip _ => 1
  | .branch l r => l.countTips + r.countTips

def BinTree.relabel (g : Nat → Nat) : BinTree → BinTree
  | .tip v => .tip (g v)
  | .branch l r => .branch (l.relabel g) (r.relabel g)

def BinTree.flip : BinTree → BinTree
  | .tip v => .tip v
  | .branch l r => .branch r.flip l.flip"""

FINSUM_S4_PRELUDE = """def finSumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => finSumNat f n + f n

def finSumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => finSumInt f n + f n"""

LIST_INT_PRELUDE = """def sumIntList : List Int → Int
  | [] => 0
  | z :: zs => z + sumIntList zs

def sumNatList : List Nat → Nat
  | [] => 0
  | z :: zs => z + sumNatList zs"""

RICCATI_S4_PRELUDE = """structure RiccatiState where
  err : Int
  energy : Int

def riccatiIter (a b : Int) : Nat → Int → Int
  | 0, x => x
  | n + 1, x => riccatiIter a b n (a * x + b)

def riccatiNormPow (r : Int) : Nat → Int → Int
  | 0, e => e
  | n + 1, e => riccatiNormPow r n (r * e)

def dampStep (k : Int) (s : RiccatiState) : RiccatiState :=
  ⟨s.err, s.energy + k * k⟩

def dampIter (k : Int) : Nat → RiccatiState → RiccatiState
  | 0, s => s
  | n + 1, s => dampIter k n (dampStep k s)"""

GAUSSZ_S4_PRELUDE = """structure GaussZ where
  re : Int
  im : Int

def GaussZ.mul (z w : GaussZ) : GaussZ :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def GaussZ.conj (z : GaussZ) : GaussZ :=
  ⟨z.re, -z.im⟩

def GaussZ.normSq (z : GaussZ) : Int :=
  z.re * z.re + z.im * z.im"""

M2_S4_PRELUDE = """structure V2 where
  v0 : Int
  v1 : Int

structure M2 where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int

def M2.comp (A B : M2) : M2 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10,
   A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10,
   A.m10 * B.m01 + A.m11 * B.m11⟩

def M2.mv (A : M2) (u : V2) : V2 :=
  ⟨A.m00 * u.v0 + A.m01 * u.v1, A.m10 * u.v0 + A.m11 * u.v1⟩

def M2.iterMv (A : M2) : Nat → V2 → V2
  | 0, u => u
  | n + 1, u => M2.mv A (M2.iterMv A n u)

def M2.det2 (A : M2) : Int :=
  A.m00 * A.m11 - A.m01 * A.m10

def M2.tr2 (A : M2) : Int :=
  A.m00 + A.m11

def M2.transp (A : M2) : M2 :=
  ⟨A.m00, A.m10, A.m01, A.m11⟩

def M2.upperS (k : Int) : M2 := ⟨1, k, 0, 1⟩
def M2.lowerS (k : Int) : M2 := ⟨1, 0, k, 1⟩
def M2.orthS (p q : Int) : M2 := ⟨p, -q, q, p⟩
def M2.had2 : M2 := ⟨1, 1, 1, -1⟩

def V2.inner (u w : V2) : Int := u.v0 * w.v0 + u.v1 * w.v1
def V2.normSq (u : V2) : Int := u.v0 * u.v0 + u.v1 * u.v1"""

HAD4_S4_PRELUDE = """structure V4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int

def V4.inner4 (u w : V4) : Int :=
  u.x0 * w.x0 + u.x1 * w.x1 + u.x2 * w.x2 + u.x3 * w.x3

def V4.normSq4 (u : V4) : Int :=
  V4.inner4 u u

def V4.scale4 (c : Int) (u : V4) : V4 :=
  ⟨c * u.x0, c * u.x1, c * u.x2, c * u.x3⟩

def V4.had4 (u : V4) : V4 :=
  ⟨u.x0 + u.x1 + u.x2 + u.x3,
   u.x0 - u.x1 + u.x2 - u.x3,
   u.x0 + u.x1 - u.x2 - u.x3,
   u.x0 - u.x1 - u.x2 + u.x3⟩

def V4.add4 (u w : V4) : V4 :=
  ⟨u.x0 + w.x0, u.x1 + w.x1, u.x2 + w.x2, u.x3 + w.x3⟩

def V4.isD4 (u : V4) : Prop :=
  (u.x0 + u.x1 + u.x2 + u.x3) % 2 = 0"""

LATTICE_A2_PRELUDE = """def quadA2 (x y : Int) : Int :=
  x * x + x * y + y * y

def rotA2 (x y : Int) : Int × Int :=
  (-y, x + y)

def reflA2 (x y : Int) : Int × Int :=
  (y, x)"""


class _DetRng:
    def __init__(self, tag: str) -> None:
        self._state = hashlib.sha256(f"{STAGE4_SALT}|{tag}".encode("utf-8")).digest()
        self._ctr = 0

    def next_u32(self) -> int:
        h = hashlib.sha256(self._state + self._ctr.to_bytes(4, "big")).digest()
        self._ctr += 1
        return int.from_bytes(h[:4], "big")

    def randint(self, lo: int, hi: int) -> int:
        return lo + (self.next_u32() % (hi - lo + 1))

    def choice(self, seq: tuple[Any, ...]) -> Any:
        return seq[self.next_u32() % len(seq)]


def _make_task(
    *,
    tier: str,
    subfamily: str,
    pattern: str,
    seed: int,
    idx: int,
    prelude: str,
    name: str,
    sig: str,
    witness: str,
) -> dict[str, Any]:
    return {
        "task_id": f"s4_{tier.lower()}_{pattern}_s{seed}_{idx:02d}",
        "tier": tier,
        "subfamily": subfamily,
        "pattern": pattern,
        "seed": seed,
        "split_role": "val" if seed >= 248 else "train",
        "theorem_name": name,
        "prelude_code": prelude.strip(),
        "theorem_signature": sig.strip(),
        "_soundness_witness": witness.strip(),
    }


def generate_t2_tasks(seeds: list[int]) -> list[dict[str, Any]]:
    tasks: list[dict[str, Any]] = []
    for seed in seeds:
        rng = _DetRng(f"T2|{seed}")
        # --- Subfamily 1: t2_quad_product (Nat/Int quadratics & products) ---
        # 1a: Nat 2-variable quadratic binomial expansion (0 overlap with eval!)
        a, b, c, d = rng.randint(2, 7), rng.randint(1, 9), rng.randint(2, 6), rng.randint(1, 9)
        name = f"s4_nat_quad_binom_s{seed}"
        sig = (
            f"theorem {name} (u w : Nat) : "
            f"({a} * u + {b} * w) * ({c} * u + {d} * w) = "
            f"{a*c} * (u * u) + {a*d + b*c} * (u * w) + {b*d} * (w * w)"
        )
        wit = (
            "by\n"
            "  simp only [Nat.add_mul, Nat.mul_add]\n"
            f"  have h1 : {a} * u * ({c} * u) = {a*c} * (u * u) := by rw [Nat.mul_assoc, Nat.mul_left_comm u {c} u, ← Nat.mul_assoc]\n"
            f"  have h2 : {a} * u * ({d} * w) = {a*d} * (u * w) := by rw [Nat.mul_assoc, Nat.mul_left_comm u {d} w, ← Nat.mul_assoc]\n"
            f"  have h3 : {b} * w * ({c} * u) = {b*c} * (u * w) := by rw [Nat.mul_assoc, Nat.mul_left_comm w {c} u, ← Nat.mul_assoc, Nat.mul_comm w u]\n"
            f"  have h4 : {b} * w * ({d} * w) = {b*d} * (w * w) := by rw [Nat.mul_assoc, Nat.mul_left_comm w {d} w, ← Nat.mul_assoc]\n"
            "  omega"
        )
        tasks.append(_make_task(tier="T2", subfamily="t2_quad_product", pattern="nat_quad_binom", seed=seed, idx=0, prelude="", name=name, sig=sig, witness=wit))

        # 1b: Nat shifted product identity
        p1, p2, sh = rng.randint(2, 11), rng.randint(3, 13), rng.randint(1, 17)
        name = f"s4_nat_shifted_prod_s{seed}"
        sig = (
            f"theorem {name} (x y : Nat) : "
            f"(x + {p1}) * (y + {p2}) + {sh} = x * y + {p2} * x + {p1} * y + {p1*p2 + sh}"
        )
        wit = (
            "by\n"
            "  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]\n"
            "  omega"
        )
        tasks.append(_make_task(tier="T2", subfamily="t2_quad_product", pattern="nat_shifted_prod", seed=seed, idx=1, prelude="", name=name, sig=sig, witness=wit))

        # 1c: Int weighted AM-GM / Young inequality (sign-case Int.le_total)
        w1, w2, off = rng.randint(2, 8), rng.randint(2, 9), rng.randint(1, 15)
        name = f"s4_int_weighted_amgm_s{seed}"
        sig = (
            f"theorem {name} (x y : Int) : "
            f"{2*w1*w2} * (x * y) - {off} ≤ {w1*w1} * (x * x) + {w2*w2} * (y * y)"
        )
        wit = (
            "by\n"
            f"  have hsq : 0 ≤ ({w1} * x - {w2} * y) * ({w1} * x - {w2} * y) := by\n"
            f"    cases Int.le_total 0 ({w1} * x - {w2} * y) with\n"
            "    | inl h => exact Int.mul_nonneg h h\n"
            "    | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h\n"
            f"  have hexp : ({w1} * x - {w2} * y) * ({w1} * x - {w2} * y) = {w1*w1} * (x * x) - {2*w1*w2} * (x * y) + {w2*w2} * (y * y) := by\n"
            "    simp only [Int.sub_mul, Int.mul_sub]\n"
            f"    have a1 : {w1} * x * ({w1} * x) = {w1*w1} * (x * x) := by rw [Int.mul_assoc, Int.mul_left_comm x {w1} x, ← Int.mul_assoc]; rfl\n"
            f"    have a2 : {w1} * x * ({w2} * y) = {w1*w2} * (x * y) := by rw [Int.mul_assoc, Int.mul_left_comm x {w2} y, ← Int.mul_assoc]; rfl\n"
            f"    have a3 : {w2} * y * ({w1} * x) = {w1*w2} * (x * y) := by rw [Int.mul_assoc, Int.mul_left_comm y {w1} x, ← Int.mul_assoc, Int.mul_comm y x]; rfl\n"
            f"    have a4 : {w2} * y * ({w2} * y) = {w2*w2} * (y * y) := by rw [Int.mul_assoc, Int.mul_left_comm y {w2} y, ← Int.mul_assoc]; rfl\n"
            "    omega\n"
            "  omega"
        )
        tasks.append(_make_task(tier="T2", subfamily="t2_quad_product", pattern="int_weighted_amgm", seed=seed, idx=2, prelude="", name=name, sig=sig, witness=wit))

        # 1d: Int 2D Cauchy-Schwarz / Lagrange inequality
        if seed % 2 == 0:
            ca, cb = rng.randint(2, 7), rng.randint(2, 7)
            name = f"s4_int_cauchy_2d_s{seed}"
            sig = (
                f"theorem {name} (u v : Int) : "
                f"({ca} * u + {cb} * v) * ({ca} * u + {cb} * v) ≤ {ca*ca + cb*cb} * (u * u + v * v)"
            )
            wit = (
                "by\n"
                f"  have hsq : 0 ≤ ({cb} * u - {ca} * v) * ({cb} * u - {ca} * v) := by\n"
                f"    cases Int.le_total 0 ({cb} * u - {ca} * v) with\n"
                "    | inl h => exact Int.mul_nonneg h h\n"
                "    | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h\n"
                f"  have e1 : ({cb} * u - {ca} * v) * ({cb} * u - {ca} * v) = {cb*cb} * (u * u) - {2*ca*cb} * (u * v) + {ca*ca} * (v * v) := by\n"
                "    simp only [Int.sub_mul, Int.mul_sub]\n"
                f"    have a1 : {cb} * u * ({cb} * u) = {cb*cb} * (u * u) := by rw [Int.mul_assoc, Int.mul_left_comm u {cb} u, ← Int.mul_assoc]; rfl\n"
                f"    have a2 : {cb} * u * ({ca} * v) = {ca*cb} * (u * v) := by rw [Int.mul_assoc, Int.mul_left_comm u {ca} v, ← Int.mul_assoc]; rfl\n"
                f"    have a3 : {ca} * v * ({cb} * u) = {ca*cb} * (u * v) := by rw [Int.mul_assoc, Int.mul_left_comm v {cb} u, ← Int.mul_assoc, Int.mul_comm v u]; rfl\n"
                f"    have a4 : {ca} * v * ({ca} * v) = {ca*ca} * (v * v) := by rw [Int.mul_assoc, Int.mul_left_comm v {ca} v, ← Int.mul_assoc]; rfl\n"
                "    omega\n"
                f"  have e2 : ({ca} * u + {cb} * v) * ({ca} * u + {cb} * v) = {ca*ca} * (u * u) + {2*ca*cb} * (u * v) + {cb*cb} * (v * v) := by\n"
                "    simp only [Int.add_mul, Int.mul_add]\n"
                f"    have b1 : {ca} * u * ({ca} * u) = {ca*ca} * (u * u) := by rw [Int.mul_assoc, Int.mul_left_comm u {ca} u, ← Int.mul_assoc]; rfl\n"
                f"    have b2 : {ca} * u * ({cb} * v) = {ca*cb} * (u * v) := by rw [Int.mul_assoc, Int.mul_left_comm u {cb} v, ← Int.mul_assoc]; rfl\n"
                f"    have b3 : {cb} * v * ({ca} * u) = {ca*cb} * (u * v) := by rw [Int.mul_assoc, Int.mul_left_comm v {ca} u, ← Int.mul_assoc, Int.mul_comm v u]; rfl\n"
                f"    have b4 : {cb} * v * ({cb} * v) = {cb*cb} * (v * v) := by rw [Int.mul_assoc, Int.mul_left_comm v {cb} v, ← Int.mul_assoc]; rfl\n"
                "    omega\n"
                "  simp only [Int.mul_add] at *\n"
                "  omega"
            )
            tasks.append(_make_task(tier="T2", subfamily="t2_quad_product", pattern="int_cauchy_2d", seed=seed, idx=3, prelude="", name=name, sig=sig, witness=wit))
        else:
            # Completed square shifted quadratic lower bound
            qa, qb, qc = rng.randint(1, 6), rng.randint(2, 9), rng.randint(1, 14)
            name = f"s4_int_comp_sq_lb_s{seed}"
            sig = (
                f"theorem {name} (x : Int) : "
                f"{qc} ≤ {qa*qa} * (x * x) + {2*qa*qb} * x + {qb*qb + qc}"
            )
            wit = (
                "by\n"
                f"  have hsq : 0 ≤ ({qa} * x + {qb}) * ({qa} * x + {qb}) := by\n"
                f"    cases Int.le_total 0 ({qa} * x + {qb}) with\n"
                "    | inl h => exact Int.mul_nonneg h h\n"
                "    | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h\n"
                f"  have hexp : ({qa} * x + {qb}) * ({qa} * x + {qb}) = {qa*qa} * (x * x) + {2*qa*qb} * x + {qb*qb} := by\n"
                "    simp only [Int.add_mul, Int.mul_add]\n"
                f"    have a1 : {qa} * x * ({qa} * x) = {qa*qa} * (x * x) := by rw [Int.mul_assoc, Int.mul_left_comm x {qa} x, ← Int.mul_assoc]; rfl\n"
                f"    have a2 : {qa} * x * {qb} = {qa*qb} * x := by rw [Int.mul_comm ({qa} * x) {qb}, ← Int.mul_assoc]; rfl\n"
                f"    have a3 : {qb} * ({qa} * x) = {qa*qb} * x := by rw [← Int.mul_assoc]; rfl\n"
                "    omega\n"
                "  omega"
            )
            tasks.append(_make_task(tier="T2", subfamily="t2_quad_product", pattern="int_comp_sq_lb", seed=seed, idx=3, prelude="", name=name, sig=sig, witness=wit))

        # --- Subfamily 2: t2_div_mod_euclid (Div/Mod Euclidean & gcd lemmas) ---
        m = rng.randint(3, 13)
        k1 = rng.randint(2, 9)
        r1 = rng.randint(1, m - 1)
        # 2a: Euclidean div-mod linear shift
        name = f"s4_euclid_nat_div_shift_s{seed}"
        sig = f"theorem {name} (q : Nat) : ({m} * q + {k1 * m + r1}) / {m} = q + {k1}"
        wit = "by\n  omega"
        tasks.append(_make_task(tier="T2", subfamily="t2_div_mod_euclid", pattern="euclid_nat_div_shift", seed=seed, idx=4, prelude="", name=name, sig=sig, witness=wit))

        # 2b: Affine modular congruence preservation
        ma, mb, mc = rng.randint(2, 8), rng.randint(1, 11), rng.randint(3, 11)
        name = f"s4_euclid_mod_affine_s{seed}"
        sig = (
            f"theorem {name} (x y : Nat) (h : x % {mc} = y % {mc}) : "
            f"({ma} * x + {mb}) % {mc} = ({ma} * y + {mb}) % {mc}"
        )
        wit = "by\n  omega"
        tasks.append(_make_task(tier="T2", subfamily="t2_div_mod_euclid", pattern="euclid_mod_affine", seed=seed, idx=5, prelude="", name=name, sig=sig, witness=wit))

        # 2c: Int ediv/emod decomposition or divisibility linear combination
        if seed % 2 == 0:
            c1, c2 = rng.randint(2, 9), rng.randint(2, 9)
            name = f"s4_euclid_dvd_lincomb_s{seed}"
            sig = f"theorem {name} (d a b : Nat) (ha : d ∣ a) (hb : d ∣ b) : d ∣ {c1} * a + {c2} * b"
            wit = (
                "by\n"
                f"  exact Nat.dvd_add (Nat.dvd_trans ha (Nat.dvd_mul_left a {c1})) "
                f"(Nat.dvd_trans hb (Nat.dvd_mul_left b {c2}))"
            )
            tasks.append(_make_task(tier="T2", subfamily="t2_div_mod_euclid", pattern="euclid_dvd_lincomb", seed=seed, idx=6, prelude="", name=name, sig=sig, witness=wit))
        else:
            c1, c2 = rng.randint(2, 8), rng.randint(2, 8)
            name = f"s4_euclid_gcd_lincomb_s{seed}"
            sig = f"theorem {name} (a b : Nat) : Nat.gcd a b ∣ {c1} * a + {c2} * b"
            wit = (
                "by\n"
                f"  exact Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_mul_left a {c1})) "
                f"(Nat.dvd_trans (Nat.gcd_dvd_right a b) (Nat.dvd_mul_left b {c2}))"
            )
            tasks.append(_make_task(tier="T2", subfamily="t2_div_mod_euclid", pattern="euclid_gcd_lincomb", seed=seed, idx=6, prelude="", name=name, sig=sig, witness=wit))

        # 2d: Int Euclidean remainder bounds / shifted congruence
        if seed % 3 == 0:
            em = rng.randint(3, 12)
            es = rng.randint(1, 9)
            name = f"s4_euclid_int_emod_shift_s{seed}"
            sig = f"theorem {name} (z k : Int) : (z + {em * es} * k) % ({em} : Int) = z % ({em} : Int)"
            wit = "by\n  omega"
            tasks.append(_make_task(tier="T2", subfamily="t2_div_mod_euclid", pattern="euclid_int_emod_shift", seed=seed, idx=7, prelude="", name=name, sig=sig, witness=wit))

        # --- Subfamily 3: t2_order_ineq (Strict/non-strict order inequalities) ---
        # 3a: Int non-strict scaling + affine monotonicity
        oa, ob = rng.randint(2, 9), rng.randint(1, 15)
        name = f"s4_order_int_scale_le_s{seed}"
        sig = (
            f"theorem {name} (k x y : Int) (hk : 0 ≤ k) (hxy : x ≤ y) : "
            f"{oa} * (k * x) + {ob} ≤ {oa} * (k * y) + {ob}"
        )
        wit = (
            "by\n"
            "  have h1 : k * x ≤ k * y := Int.mul_le_mul_of_nonneg_left hxy hk\n"
            "  omega"
        )
        tasks.append(_make_task(tier="T2", subfamily="t2_order_ineq", pattern="order_int_scale_le", seed=seed, idx=8, prelude="", name=name, sig=sig, witness=wit))

        # 3b: Int strict inequality under positive scaling + strict convex blend
        sa, sb = rng.randint(2, 7), rng.randint(2, 7)
        name = f"s4_order_int_strict_lt_s{seed}"
        sig = (
            f"theorem {name} (k x y z : Int) (hk : 0 < k) (hx : x < z) (hy : y ≤ z) : "
            f"{sa} * (k * x) + {sb} * (k * y) < {sa + sb} * (k * z)"
        )
        wit = (
            "by\n"
            "  have h1 : k * x < k * z := Int.mul_lt_mul_of_pos_left hx hk\n"
            "  have h2 : k * y ≤ k * z := Int.mul_le_mul_of_nonneg_left hy (by omega)\n"
            "  omega"
        )
        tasks.append(_make_task(tier="T2", subfamily="t2_order_ineq", pattern="order_int_strict_lt", seed=seed, idx=9, prelude="", name=name, sig=sig, witness=wit))

        # 3c: Int product monotonicity on nonnegatives OR strict Nat squaring
        if seed % 2 == 0:
            oc = rng.randint(1, 12)
            name = f"s4_order_int_prod_mono_s{seed}"
            sig = (
                f"theorem {name} (a b c d : Int) (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : "
                f"a * c + {oc} ≤ b * d + {oc}"
            )
            wit = (
                "by\n"
                "  have h1 : a * c ≤ b * c := Int.mul_le_mul_of_nonneg_right hab hc\n"
                "  have hb : 0 ≤ b := by omega\n"
                "  have h2 : b * c ≤ b * d := Int.mul_le_mul_of_nonneg_left hcd hb\n"
                "  omega"
            )
            tasks.append(_make_task(tier="T2", subfamily="t2_order_ineq", pattern="order_int_prod_mono", seed=seed, idx=10, prelude="", name=name, sig=sig, witness=wit))
        else:
            ok = rng.randint(2, 8)
            name = f"s4_order_nat_strict_sq_s{seed}"
            sig = (
                f"theorem {name} (m n : Nat) (h : m < n) : "
                f"{ok} * (m * m) + {ok} ≤ {ok} * (n * n)"
            )
            wit = (
                "by\n"
                "  have h1 : m * m + 1 ≤ n * n := by\n"
                "    have hm : m + 1 ≤ n := h\n"
                "    have h2 : (m + 1) * (m + 1) ≤ n * n := Nat.mul_le_mul hm hm\n"
                "    simp only [Nat.add_mul, Nat.mul_add] at h2\n"
                "    omega\n"
                "  omega"
            )
            tasks.append(_make_task(tier="T2", subfamily="t2_order_ineq", pattern="order_nat_strict_sq", seed=seed, idx=10, prelude="", name=name, sig=sig, witness=wit))

        # --- Subfamily 4: t2_qrat_field_order (Pure-Init QRat field, order, positivity, gcd-reduce) ---
        # 4a: QRat parameterized field & equivalence laws (every seed AST-unique!)
        qkind = seed % 5
        qa1, qb1 = rng.randint(1, 9), rng.randint(1, 9)
        qd1 = rng.randint(2, 9)
        if qkind == 0:
            name = f"s4_qrat_add_comm_scale_s{seed}"
            sig = (
                f"theorem {name} (r s : QRat) : "
                f"QRat.equiv (QRat.add (QRat.scalePos r {qa1} (by omega)) (QRat.scalePos s {qb1} (by omega))) "
                f"(QRat.add (QRat.scalePos s {qb1} (by omega)) (QRat.scalePos r {qa1} (by omega)))"
            )
            wit = (
                "by\n"
                "  unfold QRat.equiv QRat.add QRat.scalePos\n"
                "  simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
                "  omega"
            )
        elif qkind == 1:
            name = f"s4_qrat_add_neg_shift_s{seed}"
            sig = (
                f"theorem {name} (r : QRat) : "
                f"QRat.equiv (QRat.add (QRat.scalePos r {qa1} (by omega)) (QRat.neg (QRat.scalePos r {qa1} (by omega)))) "
                f"⟨0, {qd1}, by omega⟩"
            )
            wit = (
                "by\n"
                "  unfold QRat.equiv QRat.add QRat.neg QRat.scalePos\n"
                "  simp only [Int.neg_mul, Int.zero_mul]\n"
                "  omega"
            )
        elif qkind == 2:
            name = f"s4_qrat_mul_comm_const_s{seed}"
            sig = (
                f"theorem {name} (r s : QRat) : "
                f"QRat.equiv (QRat.mul (QRat.scalePos r {qa1} (by omega)) (QRat.scalePos s {qb1} (by omega))) "
                f"(QRat.mul (QRat.scalePos s {qb1} (by omega)) (QRat.scalePos r {qa1} (by omega)))"
            )
            wit = (
                "by\n"
                "  unfold QRat.equiv QRat.mul QRat.scalePos\n"
                "  simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]"
            )
        elif qkind == 3:
            name = f"s4_qrat_mul_distrib_const_s{seed}"
            sig = (
                f"theorem {name} (r s : QRat) : "
                f"QRat.equiv (QRat.mul ⟨{qa1}, {qd1}, by omega⟩ (QRat.add r s)) "
                f"(QRat.add (QRat.mul ⟨{qa1}, {qd1}, by omega⟩ r) (QRat.mul ⟨{qa1}, {qd1}, by omega⟩ s))"
            )
            wit = (
                "by\n"
                "  unfold QRat.equiv QRat.mul QRat.add\n"
                "  simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]"
            )
        else:
            name = f"s4_qrat_add_assoc_const_s{seed}"
            sig = (
                f"theorem {name} (r s : QRat) : "
                f"QRat.equiv (QRat.add (QRat.add r s) ⟨{qa1}, {qd1}, by omega⟩) "
                f"(QRat.add r (QRat.add s ⟨{qa1}, {qd1}, by omega⟩))"
            )
            wit = (
                "by\n"
                "  unfold QRat.equiv QRat.add\n"
                "  simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
                "  omega"
            )
        tasks.append(_make_task(tier="T2", subfamily="t2_qrat_field_order", pattern=f"qrat_field_{qkind}", seed=seed, idx=11, prelude=QRAT_S4_PRELUDE, name=name, sig=sig, witness=wit))

        # 4b: QRat scalePos / add / strict-lt monotonicity (parameterized every seed!)
        qk2 = seed % 3
        sk = rng.randint(2, 13)
        sd = rng.randint(2, 11)
        sn = rng.randint(1, 9)
        if qk2 == 0:
            name = f"s4_qrat_scale_mono_le_s{seed}"
            sig = (
                f"theorem {name} (r s : QRat) (h : QRat.le r s) : "
                f"QRat.le (QRat.scalePos r {sk} (by omega)) (QRat.scalePos s {sk} (by omega))"
            )
            wit = (
                "by\n"
                "  simp only [QRat.le, QRat.scalePos] at h ⊢\n"
                f"  have hm : Int.ofNat {sk} * (r.num * Int.ofNat s.den) ≤ Int.ofNat {sk} * (s.num * Int.ofNat r.den) :=\n"
                f"    Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg {sk})\n"
                "  simp only [Int.mul_assoc] at hm ⊢\n"
                "  exact hm"
            )
        elif qk2 == 1:
            name = f"s4_qrat_scale_mono_lt_s{seed}"
            sig = (
                f"theorem {name} (r s : QRat) (h : QRat.lt r s) : "
                f"QRat.lt (QRat.scalePos r {sk} (by omega)) (QRat.scalePos s {sk} (by omega))"
            )
            wit = (
                "by\n"
                "  simp only [QRat.lt, QRat.scalePos] at h ⊢\n"
                f"  have hm : Int.ofNat {sk} * (r.num * Int.ofNat s.den) < Int.ofNat {sk} * (s.num * Int.ofNat r.den) :=\n"
                f"    Int.mul_lt_mul_of_pos_left h (by decide)\n"
                "  simp only [Int.mul_assoc] at hm ⊢\n"
                "  exact hm"
            )
        else:
            name = f"s4_qrat_add_const_mono_s{seed}"
            sig = (
                f"theorem {name} (r s : QRat) (h : QRat.le r s) : "
                f"QRat.le (QRat.add r ⟨{sn}, {sd}, by omega⟩) (QRat.add s ⟨{sn}, {sd}, by omega⟩)"
            )
            wit = (
                "by\n"
                "  simp only [QRat.le, QRat.add, Int.ofNat_eq_natCast, Int.natCast_mul, Int.add_mul, Int.mul_add] at h ⊢\n"
                f"  have h1 := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg {sd})\n"
                f"  have hm := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg {sd})\n"
                "  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at hm ⊢\n"
                "  omega"
            )
        tasks.append(_make_task(tier="T2", subfamily="t2_qrat_field_order", pattern=f"qrat_order_{qk2}", seed=seed, idx=12, prelude=QRAT_S4_PRELUDE, name=name, sig=sig, witness=wit))

        # 4c: QRat blend / mediant lower & upper bounds (parameterized every seed!)
        qk3 = seed % 3
        u, v = rng.randint(1, 9), rng.randint(1, 9)
        if qk3 == 0:
            name = f"s4_qrat_blend_lower_s{seed}"
            sig = (
                f"theorem {name} (r s : QRat) (h : QRat.le r s) : "
                f"QRat.le r (QRat.blend {u} {v} (by omega) r s)"
            )
            wit = (
                "by\n"
                "  simp only [QRat.le, QRat.blend, Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_add] at h ⊢\n"
                f"  have h1 := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg {v})\n"
                "  have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg r.den)\n"
                "  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at h2 ⊢\n"
                "  omega"
            )
        elif qk3 == 1:
            name = f"s4_qrat_blend_upper_s{seed}"
            sig = (
                f"theorem {name} (r s : QRat) (h : QRat.le r s) : "
                f"QRat.le (QRat.blend {u} {v} (by omega) r s) s"
            )
            wit = (
                "by\n"
                "  simp only [QRat.le, QRat.blend, Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_add] at h ⊢\n"
                f"  have h1 := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg {u})\n"
                "  have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg s.den)\n"
                "  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at h2 ⊢\n"
                "  omega"
            )
        else:
            ms = rng.randint(2, 9)
            name = f"s4_qrat_mediant_scale_s{seed}"
            sig = (
                f"theorem {name} (r s : QRat) (h : QRat.le r s) : "
                f"QRat.le (QRat.scalePos r {ms} (by omega)) (QRat.mediant (QRat.scalePos r {ms} (by omega)) (QRat.scalePos s {ms} (by omega)))"
            )
            wit = (
                "by\n"
                "  simp only [QRat.le, QRat.mediant, QRat.scalePos, Int.ofNat_eq_natCast, Int.natCast_add, Int.add_mul, Int.mul_add] at h ⊢\n"
                f"  have hm := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg {ms})\n"
                "  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at hm ⊢\n"
                "  omega"
            )
        tasks.append(_make_task(tier="T2", subfamily="t2_qrat_field_order", pattern=f"qrat_convex_{qk3}", seed=seed, idx=13, prelude=QRAT_S4_PRELUDE, name=name, sig=sig, witness=wit))

        # 4d: QRat positivity / inverse / gcd-reduce normalization laws (parameterized every seed!)
        qk4 = seed % 3
        rk = rng.randint(2, 11)
        rc = rng.randint(1, 9)
        if qk4 == 0:
            name = f"s4_qrat_reduce_scale_equiv_s{seed}"
            sig = (
                f"theorem {name} (r : QRat) : "
                f"QRat.equiv (QRat.reduce (QRat.scalePos r {rk} (by omega))) (QRat.scalePos r {rk} (by omega))"
            )
            wit = (
                "by\n"
                "  let q := QRat.scalePos r " + str(rk) + " (by omega)\n"
                "  change QRat.equiv (QRat.reduce q) q\n"
                "  unfold QRat.equiv QRat.reduce\n"
                "  dsimp only\n"
                "  have hd : Nat.gcd q.num.natAbs q.den ∣ q.den := Nat.gcd_dvd_right _ _\n"
                "  have hn : Int.ofNat (Nat.gcd q.num.natAbs q.den) ∣ q.num := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)\n"
                "  have hden : Int.ofNat (q.den / Nat.gcd q.num.natAbs q.den) * Int.ofNat (Nat.gcd q.num.natAbs q.den) = Int.ofNat q.den := by\n"
                "    simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, Nat.div_mul_cancel hd]\n"
                "  have hnum : (q.num / Int.ofNat (Nat.gcd q.num.natAbs q.den)) * Int.ofNat (Nat.gcd q.num.natAbs q.den) = q.num := Int.ediv_mul_cancel hn\n"
                "  rw [← hden, Int.mul_comm (Int.ofNat (q.den / Nat.gcd q.num.natAbs q.den)), ← Int.mul_assoc, hnum]"
            )
        elif qk4 == 1:
            name = f"s4_qrat_pos_scale_add_s{seed}"
            sig = (
                f"theorem {name} (r s : QRat) (hr : QRat.isPos r) (hs : QRat.isPos s) : "
                f"QRat.isPos (QRat.add (QRat.scalePos r {rk} (by omega)) (QRat.scalePos s {rc} (by omega)))"
            )
            wit = (
                "by\n"
                "  simp only [QRat.isPos, QRat.add, QRat.scalePos] at hr hs ⊢\n"
                "  have hspos : (0 : Int) < Int.ofNat s.den := by rw [Int.ofNat_eq_natCast]; exact Int.natCast_pos.mpr s.pos\n"
                "  have hrpos : (0 : Int) < Int.ofNat r.den := by rw [Int.ofNat_eq_natCast]; exact Int.natCast_pos.mpr r.pos\n"
                f"  have h1 : 0 < Int.ofNat {rk} * r.num * Int.ofNat s.den := Int.mul_pos (Int.mul_pos (by decide) hr) hspos\n"
                f"  have h2 : 0 < Int.ofNat {rc} * s.num * Int.ofNat r.den := Int.mul_pos (Int.mul_pos (by decide) hs) hrpos\n"
                "  omega"
            )
        else:
            name = f"s4_qrat_mul_invpos_scale_s{seed}"
            sig = (
                f"theorem {name} (r : QRat) (hr : QRat.isPos r) : "
                f"QRat.equiv (QRat.mul (QRat.scalePos r {rk} (by omega)) (QRat.invPos r hr)) ⟨Int.ofNat {rk}, 1, by omega⟩"
            )
            wit = (
                "by\n"
                "  simp only [QRat.equiv, QRat.mul, QRat.scalePos, QRat.invPos, QRat.isPos] at hr ⊢\n"
                "  have hna : (r.num.natAbs : Int) = r.num := Int.natAbs_of_nonneg (by omega)\n"
                "  have h1 : Int.ofNat 1 = 1 := rfl\n"
                "  simp only [h1, Int.ofNat_eq_natCast, Int.natCast_mul, hna, Int.one_mul, Int.mul_one, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]"
            )
        tasks.append(_make_task(tier="T2", subfamily="t2_qrat_field_order", pattern=f"qrat_normpos_{qk4}", seed=seed, idx=14, prelude=QRAT_S4_PRELUDE, name=name, sig=sig, witness=wit))

        # --- Subfamily 5: t2_inductive_struct (Inductive/recursive structural lemmas) ---
        if seed % 2 == 0:
            la, lb = rng.randint(2, 7), rng.randint(1, 9)
            name = f"s4_struct_list_int_map_s{seed}"
            sig = (
                f"theorem {name} (xs : List Int) : "
                f"sumIntList (xs.map (fun z => {la} * z + {lb})) = {la} * sumIntList xs + {lb} * Int.ofNat xs.length"
            )
            wit = (
                "by\n"
                "  induction xs with\n"
                "  | nil => simp [sumIntList]\n"
                "  | cons x tl ih =>\n"
                "    simp only [List.map_cons, sumIntList, List.length_cons, ih, Int.ofNat_eq_natCast, Int.natCast_add, Int.mul_add, Int.add_mul]\n"
                "    omega"
            )
            tasks.append(_make_task(tier="T2", subfamily="t2_inductive_struct", pattern="struct_list_int_map", seed=seed, idx=15, prelude=LIST_INT_PRELUDE, name=name, sig=sig, witness=wit))
        else:
            ta, tb = rng.randint(2, 6), rng.randint(1, 8)
            name = f"s4_struct_bintree_relabel_s{seed}"
            sig = (
                f"theorem {name} (t : BinTree) : "
                f"(t.relabel (fun x => {ta} * x + {tb})).total = {ta} * t.total + {tb} * t.countTips"
            )
            wit = (
                "by\n"
                "  induction t with\n"
                "  | tip v => simp [BinTree.relabel, BinTree.total, BinTree.countTips]\n"
                "  | branch l r ihl ihr =>\n"
                "    simp only [BinTree.relabel, BinTree.total, BinTree.countTips, ihl, ihr, Nat.mul_add]\n"
                "    omega"
            )
            tasks.append(_make_task(tier="T2", subfamily="t2_inductive_struct", pattern="struct_bintree_relabel", seed=seed, idx=15, prelude=BINTREE_S4_PRELUDE, name=name, sig=sig, witness=wit))

        # 5b: Accumulator-generalized list foldl invariant
        fa, fb = rng.randint(1, 7), rng.randint(1, 9)
        name = f"s4_struct_foldl_acc_s{seed}"
        sig = (
            f"theorem {name} (xs : List Int) (acc : Int) : "
            f"xs.foldl (fun s z => s + {fa} * z + {fb}) acc = acc + {fa} * sumIntList xs + {fb} * Int.ofNat xs.length"
        )
        wit = (
            "by\n"
            "  induction xs generalizing acc with\n"
            "  | nil => simp [sumIntList]\n"
            "  | cons x tl ih =>\n"
            "    simp only [List.foldl_cons, sumIntList, List.length_cons, ih, Int.ofNat_eq_natCast, Int.natCast_add, Int.mul_add, Int.add_mul]\n"
            "    omega"
        )
        tasks.append(_make_task(tier="T2", subfamily="t2_inductive_struct", pattern="struct_foldl_acc", seed=seed, idx=16, prelude=LIST_INT_PRELUDE, name=name, sig=sig, witness=wit))

        # --- Subfamily 6: t2_finsum_telescope (Finite-sum & telescoping identities) ---
        # 6a: Arithmetic series or odd-square finite sum
        fk = seed % 3
        if fk == 0:
            fa, fb = rng.randint(1, 6), rng.randint(1, 9)
            name = f"s4_finsum_arith_s{seed}"
            sig = (
                f"theorem {name} (n : Nat) : "
                f"2 * finSumNat (fun k => {fa} * k + {fb}) n + {fa} * n = {fa} * (n * n) + {2*fb} * n"
            )
            wit = (
                "by\n"
                "  induction n with\n"
                "  | zero => simp [finSumNat]\n"
                "  | succ k ih =>\n"
                "    simp only [finSumNat, Nat.add_mul, Nat.mul_add] at ih ⊢\n"
                "    omega"
            )
        elif fk == 1:
            fc = rng.randint(1, 5)
            name = f"s4_finsum_odd_sq_s{seed}"
            sig = f"theorem {name} (n : Nat) : finSumNat (fun k => {fc} * (2 * k + 1)) n = {fc} * (n * n)"
            wit = (
                "by\n"
                "  induction n with\n"
                "  | zero => simp [finSumNat]\n"
                "  | succ k ih =>\n"
                "    simp only [finSumNat]\n"
                "    rw [ih]\n"
                "    simp only [Nat.add_mul, Nat.mul_add]\n"
                "    omega"
            )
        else:
            fs = rng.randint(1, 7)
            name = f"s4_finsum_sq_closed_s{seed}"
            sig = f"theorem {name} (n : Nat) : 6 * finSumNat (fun k => {fs} * ((k + 1) * (k + 1))) n = {fs} * (n * (n + 1) * (2 * n + 1))"
            wit = (
                "by\n"
                "  induction n with\n"
                "  | zero => simp [finSumNat]\n"
                "  | succ k ih =>\n"
                "    dsimp only [finSumNat]\n"
                "    rw [Nat.mul_add, ih]\n"
                "    have hbase : k * (k + 1) * (2 * k + 1) + 6 * ((k + 1) * (k + 1)) = (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1) := by\n"
                "      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]\n"
                "      have c1 : k * (2 * k) = 2 * (k * k) := by rw [Nat.mul_left_comm]\n"
                "      have c2 : k * k * (2 * k) = 2 * (k * (k * k)) := by rw [Nat.mul_left_comm (k * k) 2 k, Nat.mul_assoc]\n"
                "      omega\n"
                f"    rw [Nat.mul_left_comm 6 {fs}, ← Nat.mul_add, hbase]"
            )
        tasks.append(_make_task(tier="T2", subfamily="t2_finsum_telescope", pattern=f"finsum_series_{fk}", seed=seed, idx=17, prelude=FINSUM_S4_PRELUDE, name=name, sig=sig, witness=wit))

        # 6b: Int telescoping sum identity
        ta, tb = rng.randint(1, 6), rng.randint(1, 9)
        if seed % 2 == 0:
            name = f"s4_finsum_telescope_lin_s{seed}"
            sig = (
                f"theorem {name} (g : Nat → Int) (n : Nat) : "
                f"finSumInt (fun k => {ta} * (g (k + 1) - g k)) n = {ta} * (g n - g 0)"
            )
            wit = (
                "by\n"
                "  induction n with\n"
                "  | zero => simp [finSumInt]\n"
                "  | succ k ih =>\n"
                "    dsimp only [finSumInt]\n"
                "    rw [ih]\n"
                "    simp only [Int.mul_sub]\n"
                "    omega"
            )
        else:
            name = f"s4_finsum_bound_mono_s{seed}"
            sig = (
                f"theorem {name} (f : Nat → Nat) (M n : Nat) (h : ∀ k, k < n → f k ≤ M) : "
                f"finSumNat (fun k => {ta} * f k + {tb}) n ≤ ({ta} * M + {tb}) * n"
            )
            wit = (
                "by\n"
                "  induction n with\n"
                "  | zero => simp [finSumNat]\n"
                "  | succ k ih =>\n"
                "    have hk : f k ≤ M := h k (Nat.lt_succ_self k)\n"
                "    have hprev := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))\n"
                "    simp only [finSumNat, Nat.mul_add, Nat.add_mul] at hprev ⊢\n"
                "    omega"
            )
        tasks.append(_make_task(tier="T2", subfamily="t2_finsum_telescope", pattern="finsum_telescope", seed=seed, idx=18, prelude=FINSUM_S4_PRELUDE, name=name, sig=sig, witness=wit))

    return tasks


def generate_t3_tasks(seeds: list[int]) -> list[dict[str, Any]]:
    tasks: list[dict[str, Any]] = []
    for seed in seeds:
        rng = _DetRng(f"T3|{seed}")
        # --- Subfamily 1: t3_riccati_recurrence (2 distinct patterns per seed, wide unique params!) ---
        # 1a: Riccati discrete monotone energy/error recurrence (generalizing state!)
        rk = rng.randint(2, 47)
        rs = rng.randint(1, 29)
        name = f"s4_riccati_damp_energy_s{seed}"
        sig = (
            f"theorem {name} (n : Nat) (s : RiccatiState) : "
            f"(dampIter {rk} n s).energy + {rs} = s.energy + Int.ofNat n * ({rk} * {rk}) + {rs}"
        )
        wit = (
            "by\n"
            "  induction n generalizing s with\n"
            "  | zero => simp [dampIter]\n"
            "  | succ m ih =>\n"
            "    simp only [dampIter, dampStep, ih, Int.ofNat_eq_natCast, Int.natCast_add, Int.add_mul, Int.mul_add]\n"
            "    omega"
        )
        tasks.append(_make_task(tier="T3", subfamily="t3_riccati_recurrence", pattern="riccati_damp_energy", seed=seed, idx=0, prelude=RICCATI_S4_PRELUDE, name=name, sig=sig, witness=wit))

        # 1b: Riccati modular invariance OR contractive norm nonnegativity (wide params!)
        if seed % 2 == 0:
            rm = rng.randint(3, 29)
            ra = rm * rng.randint(1, 5) + 1
            rb = rm * rng.randint(1, 13)
            name = f"s4_riccati_iter_mod_inv_s{seed}"
            sig = (
                f"theorem {name} (n : Nat) (x : Int) : "
                f"riccatiIter {ra} {rb} n x % ({rm} : Int) = x % ({rm} : Int)"
            )
            wit = (
                "by\n"
                "  induction n generalizing x with\n"
                "  | zero => rfl\n"
                "  | succ m ih =>\n"
                "    simp only [riccatiIter, ih]\n"
                "    omega"
            )
            tasks.append(_make_task(tier="T3", subfamily="t3_riccati_recurrence", pattern="riccati_iter_mod_inv", seed=seed, idx=1, prelude=RICCATI_S4_PRELUDE, name=name, sig=sig, witness=wit))
        else:
            rc = rng.randint(2, 67)
            roff = rng.randint(1, 41)
            name = f"s4_riccati_norm_nonneg_s{seed}"
            sig = (
                f"theorem {name} (r : Int) (hr : 0 ≤ r) (n : Nat) (e : Int) (he : 0 ≤ e) : "
                f"{roff} ≤ riccatiNormPow ({rc} * r) n e + {roff}"
            )
            wit = (
                "by\n"
                "  have h0 : 0 ≤ riccatiNormPow (" + str(rc) + " * r) n e := by\n"
                "    induction n generalizing e with\n"
                "    | zero => exact he\n"
                f"    | succ m ih => exact ih ({rc} * r * e) (Int.mul_nonneg (by omega) he)\n"
                "  omega"
            )
            tasks.append(_make_task(tier="T3", subfamily="t3_riccati_recurrence", pattern="riccati_norm_nonneg", seed=seed, idx=1, prelude=RICCATI_S4_PRELUDE, name=name, sig=sig, witness=wit))

        # --- Subfamily 2: t3_inductive_list_tree_fsm (2 per seed, wide params) ---
        if seed % 2 == 0:
            ta, tb = rng.randint(2, 23), rng.randint(1, 31)
            name = f"s4_tree_flip_relabel_s{seed}"
            sig = (
                f"theorem {name} (t : BinTree) : "
                f"(t.flip.relabel (fun x => {ta} * x + {tb})).total = {ta} * t.total + {tb} * t.countTips"
            )
            wit = (
                "by\n"
                "  induction t with\n"
                "  | tip v => simp [BinTree.flip, BinTree.relabel, BinTree.total, BinTree.countTips]\n"
                "  | branch l r ihl ihr =>\n"
                "    simp only [BinTree.flip, BinTree.relabel, BinTree.total, BinTree.countTips, ihl, ihr, Nat.mul_add]\n"
                "    omega"
            )
            tasks.append(_make_task(tier="T3", subfamily="t3_inductive_list_tree_fsm", pattern="tree_flip_relabel", seed=seed, idx=2, prelude=BINTREE_S4_PRELUDE, name=name, sig=sig, witness=wit))
        else:
            wa, wb = rng.randint(2, 23), rng.randint(1, 31)
            name = f"s4_list_append_wsum_s{seed}"
            sig = (
                f"theorem {name} (xs ys : List Nat) : "
                f"sumNatList ((xs ++ ys).map (fun x => {wa} * x + {wb})) = "
                f"{wa} * (sumNatList xs + sumNatList ys) + {wb} * (xs.length + ys.length)"
            )
            wit = (
                "by\n"
                "  induction xs with\n"
                "  | nil =>\n"
                "    induction ys with\n"
                "    | nil => simp [sumNatList]\n"
                "    | cons y yt ihy =>\n"
                "      simp only [List.nil_append, List.map_cons, sumNatList, List.length_cons, Nat.zero_add, Nat.mul_add] at ihy ⊢\n"
                "      omega\n"
                "  | cons x xt ihx =>\n"
                "    simp only [List.cons_append, List.map_cons, sumNatList, List.length_cons, ihx, Nat.mul_add]\n"
                "    omega"
            )
            tasks.append(_make_task(tier="T3", subfamily="t3_inductive_list_tree_fsm", pattern="list_append_wsum", seed=seed, idx=2, prelude=LIST_INT_PRELUDE, name=name, sig=sig, witness=wit))

        fm = rng.randint(3, 23)
        fa = fm * rng.randint(1, 5) + 1
        fb = fm * rng.randint(1, 7)
        name = f"s4_fsm_mod_fold_s{seed}"
        sig = (
            f"theorem {name} (xs : List Nat) (s : Nat) : "
            f"(xs.foldl (fun st x => ({fa} * st + {fb} * x) % {fm}) s) % {fm} = s % {fm}"
        )
        wit = (
            "by\n"
            "  induction xs generalizing s with\n"
            "  | nil => rfl\n"
            "  | cons x tl ih =>\n"
            "    simp only [List.foldl_cons, ih]\n"
            "    omega"
        )
        tasks.append(_make_task(tier="T3", subfamily="t3_inductive_list_tree_fsm", pattern="fsm_mod_fold", seed=seed, idx=3, prelude="", name=name, sig=sig, witness=wit))

        # --- Subfamily 3: t3_exact_algebraic (wide params!) ---
        ak = seed % 3
        ga, gb = rng.randint(2, 19), rng.randint(2, 19)
        if ak == 0:
            name = f"s4_gaussz_norm_mul_const_s{seed}"
            sig = f"theorem {name} (z : GaussZ) : GaussZ.normSq (GaussZ.mul z ⟨{ga}, {gb}⟩) = {ga*ga + gb*gb} * GaussZ.normSq z"
            wit = (
                "by\n"
                "  simp only [GaussZ.normSq, GaussZ.mul, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]\n"
                f"  have h1 : z.re * {ga} * (z.re * {ga}) = {ga*ga} * (z.re * z.re) := by rw [Int.mul_assoc, Int.mul_left_comm {ga} z.re {ga}, ← Int.mul_assoc, Int.mul_comm (z.re * z.re) ({ga} * {ga})]; rfl\n"
                f"  have h2 : z.im * {gb} * (z.im * {gb}) = {gb*gb} * (z.im * z.im) := by rw [Int.mul_assoc, Int.mul_left_comm {gb} z.im {gb}, ← Int.mul_assoc, Int.mul_comm (z.im * z.im) ({gb} * {gb})]; rfl\n"
                f"  have h3 : z.re * {gb} * (z.re * {gb}) = {gb*gb} * (z.re * z.re) := by rw [Int.mul_assoc, Int.mul_left_comm {gb} z.re {gb}, ← Int.mul_assoc, Int.mul_comm (z.re * z.re) ({gb} * {gb})]; rfl\n"
                f"  have h4 : z.im * {ga} * (z.im * {ga}) = {ga*ga} * (z.im * z.im) := by rw [Int.mul_assoc, Int.mul_left_comm {ga} z.im {ga}, ← Int.mul_assoc, Int.mul_comm (z.im * z.im) ({ga} * {ga})]; rfl\n"
                f"  have h5 : z.re * {ga} * (z.im * {gb}) = z.im * {gb} * (z.re * {ga}) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
                f"  have h6 : z.re * {gb} * (z.im * {ga}) = z.re * {ga} * (z.im * {gb}) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
                f"  have h7 : z.im * {ga} * (z.re * {gb}) = z.re * {ga} * (z.im * {gb}) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
                "  omega"
            )
            tasks.append(_make_task(tier="T3", subfamily="t3_exact_algebraic", pattern="gaussz_norm_mul_const", seed=seed, idx=4, prelude=GAUSSZ_S4_PRELUDE, name=name, sig=sig, witness=wit))
        elif ak == 1:
            sc = rng.randint(2, 53)
            sh = rng.randint(1, 37)
            name = f"s4_alg_diff_cubes_s{seed}"
            sig = (
                f"theorem {name} (a b : Int) : "
                f"{sc} * (a * a * a - b * b * b) + {sh} = {sc} * (a - b) * (a * a + a * b + b * b) + {sh}"
            )
            wit = (
                "by\n"
                "  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
                "  omega"
            )
            tasks.append(_make_task(tier="T3", subfamily="t3_exact_algebraic", pattern="alg_diff_cubes", seed=seed, idx=4, prelude="", name=name, sig=sig, witness=wit))
        else:
            name = f"s4_gaussz_mul_conj_shift_s{seed}"
            sig = (
                f"theorem {name} (z : GaussZ) : "
                f"(GaussZ.mul (GaussZ.mul z ⟨{ga}, {gb}⟩) (GaussZ.conj (GaussZ.mul z ⟨{ga}, {gb}⟩))).re = "
                f"GaussZ.normSq (GaussZ.mul z ⟨{ga}, {gb}⟩)"
            )
            wit = (
                "by\n"
                "  simp only [GaussZ.mul, GaussZ.conj, GaussZ.normSq, Int.mul_neg]\n"
                "  omega"
            )
            tasks.append(_make_task(tier="T3", subfamily="t3_exact_algebraic", pattern="gaussz_mul_conj_shift", seed=seed, idx=4, prelude=GAUSSZ_S4_PRELUDE, name=name, sig=sig, witness=wit))

        # --- Subfamily 4: t3_linear_matrix (2 per seed: Cayley-Hamilton/shear-det/det-mul/upper-tri + trace conjugacy!) ---
        mk = seed % 4
        if mk == 0:
            c = rng.randint(2, 47)
            name = f"s4_m2_cayley_hamilton_s{seed}"
            sig = (
                f"theorem {name} (A : M2) (u : V2) : "
                f"({c} * (M2.mv (M2.comp A A) u).v0 - {c} * M2.tr2 A * (M2.mv A u).v0 + {c} * M2.det2 A * u.v0 = 0) ∧ "
                f"({c} * (M2.mv (M2.comp A A) u).v1 - {c} * M2.tr2 A * (M2.mv A u).v1 + {c} * M2.det2 A * u.v1 = 0)"
            )
            wit = (
                "by\n"
                "  unfold M2.mv M2.comp M2.tr2 M2.det2\n"
                "  constructor <;>\n"
                "  · simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
                "    omega"
            )
        elif mk == 1:
            sk = rng.randint(2, 53)
            name = f"s4_m2_shear_det_inv_s{seed}"
            sig = (
                f"theorem {name} (A : M2) : "
                f"M2.det2 (M2.comp (M2.upperS {sk}) (M2.comp A (M2.upperS (-{sk})))) = M2.det2 A"
            )
            wit = (
                "by\n"
                "  simp only [M2.det2, M2.comp, M2.upperS, Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_neg, Int.neg_mul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
                "  omega"
            )
        elif mk == 2:
            da, db = rng.randint(2, 23), rng.randint(2, 23)
            name = f"s4_m2_det_mul_orth_s{seed}"
            sig = f"theorem {name} (A : M2) : M2.det2 (M2.comp A (M2.orthS {da} {db})) = M2.det2 A * M2.det2 (M2.orthS {da} {db})"
            wit = (
                "by\n"
                "  simp only [M2.det2, M2.comp, M2.orthS, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
                "  omega"
            )
        else:
            d0, d1, off = rng.randint(2, 23), rng.randint(2, 23), rng.randint(1, 31)
            name = f"s4_m2_upper_tri_subspace_s{seed}"
            sig = (
                f"theorem {name} (n : Nat) (x : Int) : "
                f"(M2.iterMv ⟨{d0}, {off}, 0, {d1}⟩ n ⟨x, 0⟩).v1 = 0"
            )
            wit = (
                "by\n"
                "  induction n with\n"
                "  | zero => rfl\n"
                "  | succ m ih =>\n"
                "    simp only [M2.iterMv, M2.mv, ih]\n"
                "    omega"
            )
        tasks.append(_make_task(tier="T3", subfamily="t3_linear_matrix", pattern=f"m2_lin_{mk}", seed=seed, idx=5, prelude=M2_S4_PRELUDE, name=name, sig=sig, witness=wit))

        # 4b: Shear-conjugacy trace invariance & scaled symmetric bilinear symmetry (every even seed!)
        if seed % 2 == 0:
            tk_s = rng.randint(2, 59)
            tc_s = rng.randint(2, 19)
            name = f"s4_m2_shear_trace_inv_s{seed}"
            sig = (
                f"theorem {name} (A : M2) : "
                f"{tc_s} * M2.tr2 (M2.comp (M2.lowerS {tk_s}) (M2.comp A (M2.lowerS (-{tk_s})))) = {tc_s} * M2.tr2 A"
            )
            wit = (
                "by\n"
                "  simp only [M2.tr2, M2.comp, M2.lowerS, Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_neg, Int.neg_mul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
                "  omega"
            )
            tasks.append(_make_task(tier="T3", subfamily="t3_linear_matrix", pattern="m2_shear_trace_inv", seed=seed, idx=8, prelude=M2_S4_PRELUDE, name=name, sig=sig, witness=wit))

        # --- Subfamily 5: t3_orthogonal_hadamard (wide params!) ---
        hk = seed % 3
        op, oq = rng.randint(2, 23), rng.randint(2, 23)
        if hk == 0:
            name = f"s4_orth2_norm_pres_s{seed}"
            sig = (
                f"theorem {name} (u : V2) : "
                f"V2.normSq (M2.mv (M2.orthS {op} {oq}) u) = ({op} * {op} + {oq} * {oq}) * V2.normSq u"
            )
            wit = (
                "by\n"
                "  simp only [V2.normSq, M2.mv, M2.orthS, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
                "  omega"
            )
            tasks.append(_make_task(tier="T3", subfamily="t3_orthogonal_hadamard", pattern="orth2_norm_pres", seed=seed, idx=6, prelude=M2_S4_PRELUDE, name=name, sig=sig, witness=wit))
        elif hk == 1:
            oh = rng.randint(2, 59)
            name = f"s4_had4_involution_scale_s{seed}"
            sig = f"theorem {name} (u : V4) : V4.had4 (V4.had4 (V4.scale4 {oh} u)) = V4.scale4 {4 * oh} u"
            wit = (
                "by\n"
                "  simp only [V4.had4, V4.scale4]\n"
                "  congr 1 <;> omega"
            )
            tasks.append(_make_task(tier="T3", subfamily="t3_orthogonal_hadamard", pattern="had4_involution_scale", seed=seed, idx=6, prelude=HAD4_S4_PRELUDE, name=name, sig=sig, witness=wit))
        else:
            name = f"s4_had4_parseval_scale_s{seed}"
            sig = f"theorem {name} (u w : V4) : V4.inner4 (V4.had4 (V4.scale4 {op} u)) (V4.had4 (V4.scale4 {oq} w)) = 4 * (({op} * {oq}) * V4.inner4 u w)"
            wit = (
                "by\n"
                f"  have hr : 4 * (({op} * {oq}) * V4.inner4 u w) = (({op} * {oq}) * V4.inner4 u w) + (({op} * {oq}) * V4.inner4 u w) + (({op} * {oq}) * V4.inner4 u w) + (({op} * {oq}) * V4.inner4 u w) := by omega\n"
                "  rw [hr]\n"
                "  simp only [V4.inner4, V4.had4, V4.scale4, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]\n"
                "  omega"
            )
            tasks.append(_make_task(tier="T3", subfamily="t3_orthogonal_hadamard", pattern="had4_parseval_scale", seed=seed, idx=6, prelude=HAD4_S4_PRELUDE, name=name, sig=sig, witness=wit))

        # --- Subfamily 6: t3_lattice_invariants (wide params!) ---
        lk = seed % 3
        lc1, lc2 = rng.randint(2, 37), rng.randint(2, 37)
        if lk == 0:
            name = f"s4_lat_a2_rot_inv_s{seed}"
            sig = (
                f"theorem {name} (x y : Int) : "
                f"{lc1} * quadA2 (rotA2 x y).1 (rotA2 x y).2 = {lc1} * quadA2 x y ∧ 0 ≤ {2 * lc1} * quadA2 x y"
            )
            wit = (
                "by\n"
                "  constructor\n"
                "  · unfold quadA2 rotA2\n"
                "    simp only [Int.neg_mul, Int.mul_neg, Int.add_mul, Int.mul_add, Int.mul_comm]\n"
                "    omega\n"
                "  · unfold quadA2\n"
                "    have h1 : 0 ≤ (x + y) * (x + y) := by\n"
                "      cases Int.le_total 0 (x + y) with | inl h => exact Int.mul_nonneg h h | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h\n"
                "    have h2 : 0 ≤ x * x := by\n"
                "      cases Int.le_total 0 x with | inl h => exact Int.mul_nonneg h h | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h\n"
                "    have h3 : 0 ≤ y * y := by\n"
                "      cases Int.le_total 0 y with | inl h => exact Int.mul_nonneg h h | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h\n"
                "    simp only [Int.add_mul, Int.mul_add, Int.mul_comm] at h1\n"
                "    omega"
            )
            tasks.append(_make_task(tier="T3", subfamily="t3_lattice_invariants", pattern="lat_a2_rot_inv", seed=seed, idx=7, prelude=LATTICE_A2_PRELUDE, name=name, sig=sig, witness=wit))
        elif lk == 1:
            name = f"s4_lat_d4_lincomb_s{seed}"
            sig = (
                f"theorem {name} (u w : V4) (hu : V4.isD4 u) (hw : V4.isD4 w) : "
                f"V4.isD4 (V4.add4 (V4.scale4 {lc1} u) (V4.scale4 {lc2} w))"
            )
            wit = (
                "by\n"
                "  simp only [V4.isD4, V4.add4, V4.scale4] at hu hw ⊢\n"
                "  omega"
            )
            tasks.append(_make_task(tier="T3", subfamily="t3_lattice_invariants", pattern="lat_d4_lincomb", seed=seed, idx=7, prelude=HAD4_S4_PRELUDE, name=name, sig=sig, witness=wit))
        else:
            s1, s2 = rng.randint(2, 31), rng.randint(2, 31)
            name = f"s4_lat_sl2_unimodular_s{seed}"
            sig = f"theorem {name} (A : M2) (hA : M2.det2 A = 1) : M2.det2 (M2.comp (M2.upperS {s1}) (M2.comp (M2.lowerS {s2}) A)) = 1"
            wit = (
                "by\n"
                "  simp only [M2.det2, M2.comp, M2.upperS, M2.lowerS, Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at hA ⊢\n"
                "  omega"
            )
            tasks.append(_make_task(tier="T3", subfamily="t3_lattice_invariants", pattern="lat_sl2_unimodular", seed=seed, idx=7, prelude=M2_S4_PRELUDE, name=name, sig=sig, witness=wit))

    return tasks


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate & live-verify soundness of Stage-4 T2 & T3 tasks.")
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=HOME / "Projects" / "expedition" / "scratch" / "wc_spec_stage4_corpus",
    )
    parser.add_argument("--seed-start", type=int, default=201)
    parser.add_argument("--seed-end", type=int, default=250)
    parser.add_argument("--lean-workers", type=int, default=4)
    args = parser.parse_args()

    if args.lean_workers > 4:
        args.lean_workers = 4
    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    seeds = list(range(args.seed_start, args.seed_end + 1))
    # Verify strict seed disjointness from eval [42, 1337, 2026] and Stage-3 [101..120]
    forbidden_seeds = set(DEFAULT_EVAL_SEEDS) | set(range(101, 121))
    assert not (set(seeds) & forbidden_seeds), "Seed overlap with eval or Stage-3!"

    raw_tasks = generate_t2_tasks(seeds) + generate_t3_tasks(seeds)
    # Deduplicate by normalized AST hash of theorem_signature
    unique_tasks: list[dict[str, Any]] = []
    seen_ast: set[str] = set()
    dup_count = 0
    for tk in raw_tasks:
        h = hashlib.sha256(normalize_lean_ast(tk["theorem_signature"]).encode("utf-8")).hexdigest()
        if h in seen_ast:
            dup_count += 1
            continue
        seen_ast.add(h)
        tk["ast_hash"] = h
        unique_tasks.append(tk)

    print(f"Generated {len(raw_tasks)} raw -> {len(unique_tasks)} AST-unique tasks (dups dropped={dup_count})", flush=True)

    # Zero-leak check vs 120 unseen eval problems on BOTH statements and full prelude+statement
    eval_problems = generate_multiseed_benchmark(DEFAULT_EVAL_SEEDS, per_tier=10)
    eval_fp = benchmark_fingerprint(eval_problems)
    eval_stmts = [p.task.theorem_signature for p in eval_problems]
    eval_fulls = [f"{p.task.prelude_code}\n{p.task.theorem_signature}" for p in eval_problems]

    c_stmt = check_contamination([t["theorem_signature"] for t in unique_tasks], eval_stmts, ngram_size=13)
    c_full_vs_stmt = check_contamination(
        [f"{t['prelude_code']}\n{t['theorem_signature']}" for t in unique_tasks], eval_stmts, ngram_size=13
    )
    c_full_vs_full = check_contamination(
        [f"{t['prelude_code']}\n{t['theorem_signature']}" for t in unique_tasks], eval_fulls, ngram_size=13
    )
    if not (c_stmt["zero_leak_pass"] and c_full_vs_stmt["zero_leak_pass"] and c_full_vs_full["zero_leak_pass"]):
        raise RuntimeError(
            f"LEAK FAILURE: stmt={c_stmt}, full_vs_stmt={c_full_vs_stmt}, full_vs_full={c_full_vs_full}"
        )
    print(f"Zero-leak pre-check PASS (0 exact, 0 AST, 0 13-gram vs fp={eval_fp[:16]}... even on full preludes!)", flush=True)

    # Live Lean 4.36.0 soundness verification of every task witness + P385 zero-escape!
    oracle = Lean4Oracle(default_timeout_sec=15.0)
    lean_ver = detect_lean_version(oracle.lean_bin)

    def _verify_soundness(tk: dict[str, Any]) -> tuple[dict[str, Any], bool, list[str], str]:
        full = (
            f"{tk['prelude_code']}\n\n{tk['theorem_signature']} :=\n{tk['_soundness_witness']}\n"
            if tk["prelude_code"]
            else f"{tk['theorem_signature']} :=\n{tk['_soundness_witness']}\n"
        )
        ze = audit_pure_init_zero_escape(full, allowed_axioms=PURE_INIT_ALLOWED_AXIOMS)
        if not ze.passed:
            return tk, False, [], f"P385_FAIL: {ze.rejection_codes}"
        ltask = LeanTask(
            task_id=tk["task_id"],
            theorem_name=tk["theorem_name"],
            theorem_signature=tk["theorem_signature"],
            mode="prove",
            toolchain=DEFAULT_TOOLCHAIN,
            allow_mathlib=False,
            allowed_axioms=PURE_INIT_ALLOWED_AXIOMS,
            prelude_code=tk["prelude_code"],
            tier=tk["tier"],
            seed=int(tk["seed"]),
        )
        v = oracle.verify(
            ltask,
            ProverAttempt(task_id=ltask.task_id, proof_source=tk["_soundness_witness"], full_declaration=False),
        )
        ok = bool(
            v.passed
            and v.compiled
            and v.statement_exact_match
            and v.r1_purity_pass
            and v.r2_statement_pass
            and v.r3_non_vacuous_pass
            and v.r5_policy_pass
            and not v.forbidden_axioms
            and set(v.observed_axioms).issubset(PURE_INIT_ALLOWED_AXIOMS)
        )
        return tk, ok, list(v.observed_axioms), (v.error_diagnostic[:200] if not ok else "")

    sound_tasks: list[dict[str, Any]] = []
    fails: list[tuple[str, str]] = []
    done = 0
    with ThreadPoolExecutor(max_workers=args.lean_workers) as pool:
        futs = [pool.submit(_verify_soundness, tk) for tk in unique_tasks]
        for fut in as_completed(futs):
            tk, ok, obs_ax, err = fut.result()
            done += 1
            if ok:
                row = {k: v for k, v in tk.items() if k != "_soundness_witness"}
                row["soundness_verified"] = True
                row["witness_axioms"] = sorted(obs_ax)
                sound_tasks.append(row)
            else:
                fails.append((tk["task_id"], err))
            if done % 200 == 0 or done == len(unique_tasks):
                print(f"  soundness {done}/{len(unique_tasks)} -> pass={len(sound_tasks)}, fail={len(fails)} ({time.perf_counter()-t0:.1f}s)", flush=True)

    if fails:
        print("SOUNDNESS FAILURES (first 10):", flush=True)
        for tid, err in fails[:10]:
            print(f"  {tid}: {err}", flush=True)
        raise RuntimeError(f"Soundness verification failed on {len(fails)}/{len(unique_tasks)} tasks")

    sound_tasks.sort(key=lambda r: r["task_id"])
    out_path = args.out_dir / "stage4_train_tasks.jsonl"
    with out_path.open("w", encoding="utf-8", newline="\n") as fh:
        for r in sound_tasks:
            fh.write(json.dumps(r, sort_keys=True, ensure_ascii=True) + "\n")

    by_tier = Counter(r["tier"] for r in sound_tasks)
    by_subf = Counter((r["tier"], r["subfamily"]) for r in sound_tasks)
    stats = {
        "lean_version": lean_ver,
        "eval_fingerprint": eval_fp,
        "total_sound_tasks": len(sound_tasks),
        "by_tier": dict(sorted(by_tier.items())),
        "by_subfamily": {f"{t}:{sf}": n for (t, sf), n in sorted(by_subf.items())},
        "zero_leak_stmt": c_stmt,
        "zero_leak_full_vs_full": c_full_vs_full,
        "elapsed_sec": round(time.perf_counter() - t0, 2),
    }
    (args.out_dir / "stage4_tasks_stats.json").write_text(
        json.dumps(stats, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps({k: v for k, v in stats.items() if not k.startswith("zero_leak")}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
