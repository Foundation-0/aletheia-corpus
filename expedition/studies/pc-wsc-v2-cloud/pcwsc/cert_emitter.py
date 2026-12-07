#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Standalone Pure-Init Lean 4.36.0 certificate & Lake project emitter for pcwsc.

Pure stdlib exact-Q emitter (ZERO float, ZERO ast.Div, ZERO ast.Mod, ZERO shutil,
ZERO bare asserts, ZERO import aliases, ZERO Path.read_text/write_text).
Emits a complete standalone Lake project (`lean-toolchain`, `lakefile.toml`,
`lake-manifest.json`, `CompiledModelCert.lean`, `VerifyCertAxioms.lean`) whose
public theorems depend on literal `[]` axioms (zero Mathlib, zero
propext/Quot.sound/Classical.choice) and verifies it in an isolated temporary
directory using `lake build`, `#print axioms`, and `leanchecker --fresh` (RC=0)
while leaving zero `.lake/` directories on disk.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any

from pcwsc.oracle import (
    MAX_SHRINKAGE_SCALED,
    SCALE_DENOM,
    canonical_json_bytes,
    digest_words_u32,
    parse_exact_rational_str,
    q_evaluate_apriori_certificate,
    reject_duplicate_keys,
    reject_json_constant,
    require,
    require_nonneg_int,
    require_pos_int,
    sha256_hex,
)

LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
LEAN_NAMESPACE = "CompiledModelCert"
VERIFY_AXIOMS_MODULE = "VerifyCertAxioms"
EXPECTED_CERT_THEOREM_COUNT = 20


def _find_executable(name: str) -> str:
    """Locate an executable on PATH or ~/.local/bin without importing shutil."""
    path_env = os.environ.get("PATH", "")
    for entry in path_env.split(os.pathsep):
        if not entry:
            continue
        cand = os.path.join(entry, name)
        if os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    return os.path.join(str(Path.home()), ".local", "bin", name)


def load_strict_exact_json(path: str) -> dict[str, Any]:
    """Load JSON strictly without instantiating any Python float."""
    raw = Path(path).read_bytes()
    require(b"\r" not in raw, "CRLF_FOUND", f"CR byte found in {path}")
    text = raw.decode("utf-8")
    obj = json.loads(
        text,
        object_pairs_hook=reject_duplicate_keys,
        parse_float=parse_exact_rational_str,
        parse_constant=reject_json_constant,
    )
    require(type(obj) is dict, "JSON_NOT_DICT", f"Expected JSON object root in {path}")
    return obj


def _nat_list_lean(xs: list[int]) -> str:
    return "[" + ", ".join(str(require_nonneg_int(v, "nat_item")) for v in xs) + "]"


def _pair_list_lean(xs: list[int], ys: list[int]) -> str:
    require(len(xs) == len(ys), "PAIR_LEN", "Mismatched pair lengths")
    parts = [
        f"({require_nonneg_int(a, 'a')}, {require_nonneg_int(b, 'b')})"
        for a, b in zip(xs, ys)
    ]
    return "[" + ", ".join(parts) + "]"


def render_standalone_lake_files(theorems: list[str]) -> dict[str, str]:
    """Deterministically render whitelisted standalone Pure-Init Lean 4.36.0 Lake project files."""
    require(type(theorems) is list and len(theorems) == EXPECTED_CERT_THEOREM_COUNT, "THM_COUNT", f"Expected {EXPECTED_CERT_THEOREM_COUNT} theorems")
    toolchain_src = LEAN_TOOLCHAIN + "\n"
    lakefile_src = (
        'name = "pcwsc_cert"\n'
        'version = "0.3.0"\n'
        f'defaultTargets = ["{LEAN_NAMESPACE}", "{VERIFY_AXIOMS_MODULE}"]\n\n'
        f'[[lean_lib]]\nname = "{LEAN_NAMESPACE}"\n\n'
        f'[[lean_lib]]\nname = "{VERIFY_AXIOMS_MODULE}"\n'
    )
    manifest_src = (
        '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], '
        '"name": "pcwsc_cert", "lakeDir": ".lake", "fixedToolchain": false}\n'
    )
    verify_lines = [f"import {LEAN_NAMESPACE}", ""] + [
        f"#print axioms {LEAN_NAMESPACE}.{thm}" for thm in theorems
    ]
    verify_src = "\n".join(verify_lines) + "\n"
    return {
        "lean-toolchain": toolchain_src,
        "lakefile.toml": lakefile_src,
        "lake-manifest.json": manifest_src,
        f"{VERIFY_AXIOMS_MODULE}.lean": verify_src,
    }


def render_lean_cert_source(cert_core: dict[str, Any], cert_core_sha256: str) -> tuple[str, dict[str, Any]]:
    """Deterministically render Pure-Init Lean 4.36.0 source from an exact-Q cert_core dict."""
    require(type(cert_core) is dict, "CERT_CORE_TYPE", "cert_core must be dict")
    ap = cert_core["apriori_cal_cert"]
    require(type(ap) is dict, "APRIORI_CERT_TYPE", "apriori_cal_cert must be dict")

    mode = cert_core["mode"]
    require(type(mode) is str, "BAD_MODE", "mode must be str")
    bits = require_pos_int(cert_core["bits"], "bits")
    n_cal = require_pos_int(ap["n_cal"], "n_cal")
    k_max = require_pos_int(ap["k_max"], "k_max")
    shrinkage_s = require_nonneg_int(ap["shrinkage_scaled"], "shrinkage_scaled")
    scale_d = require_pos_int(ap["scale_denom"], "scale_denom")
    require(scale_d == SCALE_DENOM, "BAD_SCALE", f"Expected scale_denom={SCALE_DENOM}, got {scale_d}")
    require(shrinkage_s <= MAX_SHRINKAGE_SCALED, "BAD_SHRINKAGE", "shrinkage_scaled exceeds cap")

    lambdas_raw = ap["lambdas_scaled"]
    eps_raw = ap["epsilons_scaled"]
    cal_raw = ap["cal_rms_scaled"]
    require(
        type(lambdas_raw) is list and type(eps_raw) is list and type(cal_raw) is list,
        "BAD_LAYER_LISTS",
        "Layer arrays must be lists",
    )
    lambdas_s = [require_nonneg_int(v, "lam") for v in lambdas_raw]
    eps_s = [require_nonneg_int(v, "eps") for v in eps_raw]
    cal_s = [require_nonneg_int(v, "cal") for v in cal_raw]

    budget_s = require_pos_int(ap["apriori_budget_rms_scaled"], "apriori_budget_rms_scaled")
    cone_bound_s = require_nonneg_int(ap["cone_bound_scaled"], "cone_bound_scaled")
    cone_budget_s = require_pos_int(ap["cone_budget_scaled"], "cone_budget_scaled")
    total_bits = require_pos_int(cert_core["total_compiled_bits"], "total_compiled_bits")
    expected_bit_budget = require_pos_int(cert_core["expected_bit_budget"], "expected_bit_budget")

    ev = q_evaluate_apriori_certificate(
        mode=mode,
        n_cal=n_cal,
        k_max=k_max,
        shrinkage_scaled=shrinkage_s,
        lambdas_s=lambdas_s,
        eps_s=eps_s,
        cal_rms_s=cal_s,
        apriori_budget_s=budget_s,
        cone_bound_s=cone_bound_s,
        cone_budget_s=cone_budget_s,
        total_compiled_bits=total_bits,
        expected_bit_budget=expected_bit_budget,
        scale_d=scale_d,
    )

    # Cross-check claimed cert_core flags against exact-Q evaluation (fail-closed!)
    require(
        ap["apriori_accepted"] is ev["apriori_accepted"],
        "CLAIMED_ACCEPT_MISMATCH",
        "Claimed apriori_accepted disagrees with exact-Q recomputation",
    )
    require(
        ap["overfit_obstruction"] is ev["overfit_obstruction"],
        "CLAIMED_OVERFIT_MISMATCH",
        "Claimed overfit_obstruction disagrees with exact-Q recomputation",
    )

    w0, w1, w2, w3 = digest_words_u32(cert_core_sha256)
    require(w0 + w1 + w2 + w3 >= 1, "ZERO_DIGEST", "Digest words cannot all be zero")
    wishart_req = 1 if mode == "dual-seq" else 0
    depth_l = ev["depth_l"]

    # Directional theorem selection (strictly honest, zero fudging)
    if ev["bits_ok"]:
        bits_thm_name = "cert_bits_within_budget"
        bits_thm_stmt = "totalCompiledBits ≤ expectedBitBudget"
    else:
        bits_thm_name = "cert_bits_exceed_budget"
        bits_thm_stmt = "expectedBitBudget + 1 ≤ totalCompiledBits"

    if ev["cal_all_layers_le"]:
        cal_thm_name = "cert_cal_all_layers_telescopic"
        cal_thm_stmt = "AllLe calRmsScaled computedBounds"
        cal_thm_body = "  allLeBool_sound calRmsScaled computedBounds rfl"
        cal_last_thm_name = "cert_cal_final_le_bound"
        cal_last_thm_stmt = "listLastOrZero calRmsScaled ≤ listLastOrZero computedBounds"
        cal_last_thm_body = "  allLe_last_le calRmsScaled computedBounds cert_cal_all_layers_telescopic"
    else:
        cal_thm_name = "cert_cal_breaks_telescopic"
        cal_thm_stmt = "¬ AllLe calRmsScaled computedBounds"
        cal_thm_body = "  allLeBool_false_not_allLe calRmsScaled computedBounds rfl"
        if cal_s[-1] <= ev["final_bound_scaled"]:
            cal_last_thm_name = "cert_cal_final_le_bound"
            cal_last_thm_stmt = "listLastOrZero calRmsScaled ≤ listLastOrZero computedBounds"
        else:
            cal_last_thm_name = "cert_cal_final_exceeds_bound"
            cal_last_thm_stmt = "listLastOrZero computedBounds + 1 ≤ listLastOrZero calRmsScaled"
        cal_last_thm_body = "  nat_ble_true_le rfl"

    if ev["budget_ok"]:
        bud_thm_name = "cert_apriori_budget_accepted"
        bud_thm_stmt = "listLastOrZero computedBounds ≤ aprioriBudgetRmsScaled"
    else:
        bud_thm_name = "cert_apriori_budget_rejected"
        bud_thm_stmt = "aprioriBudgetRmsScaled + 1 ≤ listLastOrZero computedBounds"

    if wishart_req == 0:
        wish_thm_name = "cert_wishart_not_required_for_mode"
        wish_thm_stmt = "certWishartRequired = 0"
        wish_thm_body = "  rfl"
    elif ev["wishart_ok"]:
        wish_thm_name = "cert_wishart_regime_safe"
        wish_thm_stmt = "certWishartThreshold ≤ certWishartLhs"
        wish_thm_body = "  nat_ble_true_le rfl"
    else:
        wish_thm_name = "cert_overfit_obstruction_rejected"
        wish_thm_stmt = "certWishartLhs + 1 ≤ certWishartThreshold"
        wish_thm_body = "  nat_ble_true_le rfl"

    if ev["cone_ok"]:
        cone_thm_name = "cert_safety_cone_certified"
        cone_thm_stmt = "coneBoundScaled ≤ coneBudgetScaled"
    else:
        cone_thm_name = "cert_safety_cone_exceeded"
        cone_thm_stmt = "coneBudgetScaled + 1 ≤ coneBoundScaled"

    if ev["apriori_accepted"]:
        verdict_thm_name = "cert_bundle_apriori_accepted"
        verdict_thm_stmt = "BundleAcceptedProp"
        wish_proof = "Or.inl cert_wishart_not_required_for_mode" if wishart_req == 0 else "Or.inr cert_wishart_regime_safe"
        verdict_thm_body = (
            "  And.intro cert_cal_all_layers_telescopic\n"
            "    (And.intro cert_apriori_budget_accepted\n"
            f"      (And.intro ({wish_proof})\n"
            "        (And.intro cert_safety_cone_certified cert_bits_within_budget)))"
        )
    else:
        verdict_thm_name = "cert_bundle_apriori_rejected"
        verdict_thm_stmt = "¬ BundleAcceptedProp"
        if not ev["wishart_ok"]:
            verdict_thm_body = (
                "  by\n"
                "    intro h\n"
                "    cases h.2.2.1 with\n"
                "    | inl hzero => cases hzero\n"
                "    | inr hwish => exact nat_lt_not_le cert_overfit_obstruction_rejected hwish"
            )
        elif not ev["budget_ok"]:
            verdict_thm_body = (
                "  by\n"
                "    intro h\n"
                "    exact nat_lt_not_le cert_apriori_budget_rejected h.2.1"
            )
        elif not ev["cone_ok"]:
            verdict_thm_body = (
                "  by\n"
                "    intro h\n"
                "    exact nat_lt_not_le cert_safety_cone_exceeded h.2.2.2.1"
            )
        elif not ev["bits_ok"]:
            verdict_thm_body = (
                "  by\n"
                "    intro h\n"
                "    exact nat_lt_not_le cert_bits_exceed_budget h.2.2.2.2"
            )
        else:
            verdict_thm_body = (
                "  by\n"
                "    intro h\n"
                "    exact cert_cal_breaks_telescopic h.1"
            )

    lean_lines = [
        "/-",
        "SPDX-License-Identifier: Apache-2.0",
        "pcwsc: Standalone Pure-Init Lean 4.36.0 Compiled Model Certificate",
        f"Source cert_core_sha256: {cert_core_sha256}",
        "Zero Mathlib, zero sorry/admit/axiom, literal [] axioms on every public theorem,",
        "verified via `leanchecker --fresh` (RC=0).",
        "-/",
        "",
        f"namespace {LEAN_NAMESPACE}",
        "",
        "/-! ## Constructive Axiom-Free Reflection & Telescopic Kernel -/",
        "",
        "theorem nat_ble_true_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := by",
        "  induction a generalizing b with",
        "  | zero => exact Nat.zero_le b",
        "  | succ a ih =>",
        "      cases b with",
        "      | zero => cases h",
        "      | succ b => exact Nat.succ_le_succ (ih h)",
        "",
        "theorem nat_le_ble_true {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := by",
        "  induction a generalizing b with",
        "  | zero => rfl",
        "  | succ a ih =>",
        "      cases b with",
        "      | zero => cases h",
        "      | succ b => exact ih (Nat.le_of_succ_le_succ h)",
        "",
        "theorem nat_not_succ_le_self : ∀ n : Nat, ¬ (n + 1 ≤ n)",
        "  | 0, h => by cases h",
        "  | n + 1, h => nat_not_succ_le_self n (Nat.le_of_succ_le_succ h)",
        "",
        "theorem nat_lt_not_le {a b : Nat} (h : b + 1 ≤ a) : ¬ (a ≤ b) := by",
        "  intro hle",
        "  exact nat_not_succ_le_self b (Nat.le_trans h hle)",
        "",
        "def ceilDiv (num den : Nat) : Nat := (num + den - 1) / den",
        "",
        "def stepBound (scale lam prev eps : Nat) : Nat :=",
        "  ceilDiv (lam * prev) scale + eps",
        "",
        "def telescopicBoundsLoop (scale cur : Nat) : List (Nat × Nat) → List Nat",
        "  | [] => []",
        "  | (lam, eps) :: rest =>",
        "      let nxt := stepBound scale lam cur eps",
        "      nxt :: telescopicBoundsLoop scale nxt rest",
        "",
        "def telescopicBounds (scale : Nat) (layers : List (Nat × Nat)) : List Nat :=",
        "  telescopicBoundsLoop scale 0 layers",
        "",
        "def allLeBool (xs ys : List Nat) : Bool :=",
        "  match xs with",
        "  | [] =>",
        "      match ys with",
        "      | [] => true",
        "      | _ :: _ => false",
        "  | a :: as =>",
        "      match ys with",
        "      | [] => false",
        "      | b :: bs =>",
        "          match Nat.ble a b with",
        "          | true => allLeBool as bs",
        "          | false => false",
        "",
        "inductive AllLe : List Nat → List Nat → Prop where",
        "  | nil : AllLe [] []",
        "  | cons {a b : Nat} {as bs : List Nat} : a ≤ b → AllLe as bs → AllLe (a :: as) (b :: bs)",
        "",
        "theorem allLeBool_sound (xs ys : List Nat) (h : allLeBool xs ys = true) : AllLe xs ys := by",
        "  induction xs generalizing ys with",
        "  | nil =>",
        "      cases ys with",
        "      | nil => exact AllLe.nil",
        "      | cons _ _ => cases h",
        "  | cons a as ih =>",
        "      cases ys with",
        "      | nil => cases h",
        "      | cons b bs =>",
        "          cases hble : Nat.ble a b with",
        "          | false =>",
        "              rw [allLeBool, hble] at h",
        "              cases h",
        "          | true =>",
        "              rw [allLeBool, hble] at h",
        "              exact AllLe.cons (nat_ble_true_le hble) (ih bs h)",
        "",
        "theorem allLeBool_complete (xs ys : List Nat) (h : AllLe xs ys) : allLeBool xs ys = true := by",
        "  induction h with",
        "  | nil => rfl",
        "  | @cons a b as bs hab _ ih =>",
        "      have hble : Nat.ble a b = true := nat_le_ble_true hab",
        "      rw [allLeBool, hble]",
        "      exact ih",
        "",
        "theorem allLeBool_false_not_allLe (xs ys : List Nat) (h : allLeBool xs ys = false) : ¬ AllLe xs ys := by",
        "  intro hall",
        "  have ht : allLeBool xs ys = true := allLeBool_complete xs ys hall",
        "  rw [h] at ht",
        "  cases ht",
        "",
        "def listLastOrZero : List Nat → Nat",
        "  | [] => 0",
        "  | x :: rest =>",
        "      match rest with",
        "      | [] => x",
        "      | y :: ys => listLastOrZero (y :: ys)",
        "",
        "theorem allLe_last_le (xs ys : List Nat) (h : AllLe xs ys) : listLastOrZero xs ≤ listLastOrZero ys := by",
        "  induction xs generalizing ys with",
        "  | nil =>",
        "      cases h with",
        "      | nil => exact Nat.le_refl 0",
        "  | cons a as ih =>",
        "      cases h with",
        "      | @cons _ b _ bs hab htail =>",
        "          cases as with",
        "          | nil =>",
        "              cases htail with",
        "              | nil => exact hab",
        "          | cons a2 as2 =>",
        "              cases bs with",
        "              | nil => cases htail",
        "              | cons b2 bs2 => exact ih (b2 :: bs2) htail",
        "",
        "/-! ## Concrete Calibration-Only Bundle Parameters -/",
        "",
        f"def certDepthL : Nat := {depth_l}",
        f"def certBits : Nat := {bits}",
        f"def certScaleDenom : Nat := {scale_d}",
        f"def certNCal : Nat := {n_cal}",
        f"def certKMax : Nat := {k_max}",
        f"def certShrinkageScaled : Nat := {shrinkage_s}",
        f"def certWishartRequired : Nat := {wishart_req}",
        f"def certWishartLhs : Nat := {ev['wishart_lhs']}",
        f"def certWishartThreshold : Nat := {ev['wishart_threshold']}",
        f"def aprioriBudgetRmsScaled : Nat := {budget_s}",
        f"def coneBoundScaled : Nat := {cone_bound_s}",
        f"def coneBudgetScaled : Nat := {cone_budget_s}",
        f"def totalCompiledBits : Nat := {total_bits}",
        f"def expectedBitBudget : Nat := {expected_bit_budget}",
        f"def certDigestWord0 : Nat := {w0}",
        f"def certDigestWord1 : Nat := {w1}",
        f"def certDigestWord2 : Nat := {w2}",
        f"def certDigestWord3 : Nat := {w3}",
        f"def layerParams : List (Nat × Nat) := {_pair_list_lean(lambdas_s, eps_s)}",
        f"def calRmsScaled : List Nat := {_nat_list_lean(cal_s)}",
        "def computedBounds : List Nat := telescopicBounds certScaleDenom layerParams",
        "",
        "def BundleAcceptedProp : Prop :=",
        "  AllLe calRmsScaled computedBounds",
        "    ∧ listLastOrZero computedBounds ≤ aprioriBudgetRmsScaled",
        "    ∧ (certWishartRequired = 0 ∨ certWishartThreshold ≤ certWishartLhs)",
        "    ∧ coneBoundScaled ≤ coneBudgetScaled",
        "    ∧ totalCompiledBits ≤ expectedBitBudget",
        "",
        "/-! ## Machine-Checked Concrete Certificate Theorems (Literal [] Axioms) -/",
        "",
        "theorem cert_depth_exact : calRmsScaled.length = certDepthL := rfl",
        "",
        "theorem cert_bounds_len_exact : computedBounds.length = certDepthL := rfl",
        "",
        "theorem cert_digest_words_nonzero :",
        "    1 ≤ certDigestWord0 + certDigestWord1 + certDigestWord2 + certDigestWord3 :=",
        "  nat_ble_true_le rfl",
        "",
        f"theorem cert_shrinkage_within_cap : certShrinkageScaled ≤ {MAX_SHRINKAGE_SCALED} :=",
        "  nat_ble_true_le rfl",
        "",
        "theorem cert_wishart_formula_exact :",
        "    certWishartLhs = certNCal * certScaleDenom ∧ certWishartThreshold = (certScaleDenom - certShrinkageScaled) * certKMax :=",
        "  And.intro rfl rfl",
        "",
        f"theorem {bits_thm_name} : {bits_thm_stmt} :=",
        "  nat_ble_true_le rfl",
        "",
        f"theorem {cal_thm_name} : {cal_thm_stmt} :=",
        cal_thm_body,
        "",
        f"theorem {cal_last_thm_name} : {cal_last_thm_stmt} :=",
        cal_last_thm_body,
        "",
        f"theorem {bud_thm_name} : {bud_thm_stmt} :=",
        "  nat_ble_true_le rfl",
        "",
        f"theorem {wish_thm_name} : {wish_thm_stmt} :=",
        wish_thm_body,
        "",
        f"theorem {cone_thm_name} : {cone_thm_stmt} :=",
        "  nat_ble_true_le rfl",
        "",
        f"theorem {verdict_thm_name} : {verdict_thm_stmt} :=",
        verdict_thm_body,
        "",
        f"end {LEAN_NAMESPACE}",
        "",
    ]

    source = "\n".join(lean_lines)
    theorem_names = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", source, flags=re.MULTILINE)
    require(
        len(theorem_names) == EXPECTED_CERT_THEOREM_COUNT,
        "CERT_THM_COUNT",
        f"Expected exactly {EXPECTED_CERT_THEOREM_COUNT} theorems, rendered {len(theorem_names)}",
    )
    meta = {
        "lean_toolchain": LEAN_TOOLCHAIN,
        "namespace": LEAN_NAMESPACE,
        "theorem_count": len(theorem_names),
        "theorem_names": theorem_names,
        "apriori_accepted": ev["apriori_accepted"],
        "overfit_obstruction": ev["overfit_obstruction"],
        "lean_sha256": sha256_hex(source.encode("utf-8")),
    }
    return source, meta


def emit_lean_cert_file(cert_core: dict[str, Any], cert_core_sha256: str, out_lean_path: str) -> dict[str, Any]:
    """Render and write `CompiledModelCert.lean` cleanly with LF endings."""
    src, meta = render_lean_cert_source(cert_core, cert_core_sha256)
    out_p = Path(out_lean_path)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_bytes(src.encode("utf-8"))
    meta["out_path"] = str(out_p)
    return meta


def emit_standalone_lake_project(
    cert_core: dict[str, Any],
    cert_core_sha256: str,
    out_dir: str,
) -> dict[str, Any]:
    """Emit a complete standalone Pure-Init Lean 4.36.0 Lake project into out_dir."""
    out_p = Path(out_dir)
    out_p.mkdir(parents=True, exist_ok=True)
    src, meta = render_lean_cert_source(cert_core, cert_core_sha256)
    lean_path = Path(os.path.join(str(out_p), f"{LEAN_NAMESPACE}.lean"))
    lean_bytes = src.encode("utf-8")
    lean_path.write_bytes(lean_bytes)

    lake_files = render_standalone_lake_files(meta["theorem_names"])
    lake_hashes: dict[str, str] = {}
    for fname, content in lake_files.items():
        raw = content.encode("utf-8")
        Path(os.path.join(str(out_p), fname)).write_bytes(raw)
        lake_hashes[fname] = sha256_hex(raw)

    meta["out_path"] = str(lean_path)
    meta["lake_project_sha256"] = lake_hashes
    return meta


def verify_lean_cert_live(
    lean_path: str,
    expected_theorems: list[str] | None = None,
    bundle_lake_dir: str | None = None,
) -> dict[str, Any]:
    """Build standalone Lean 4.36.0 cert in isolated temp dir, verify literal [] axioms,
    and run `leanchecker --fresh` (RC=0). Leaves ZERO `.lake/` dirs on disk.
    """
    raw = Path(lean_path).read_bytes()
    require(b"\r" not in raw, "CRLF_FOUND", f"CR byte found in {lean_path}")
    src = raw.decode("utf-8")
    theorems = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", src, flags=re.MULTILINE)
    require(
        len(theorems) == EXPECTED_CERT_THEOREM_COUNT,
        "CERT_THM_COUNT",
        f"Expected {EXPECTED_CERT_THEOREM_COUNT} theorems, found {len(theorems)}",
    )
    if expected_theorems is not None:
        require(theorems == expected_theorems, "THM_LIST_MISMATCH", "Theorem list mismatch vs expected")

    leanchecker_bin = _find_executable("leanchecker")
    lake_bin = _find_executable("lake")
    require(os.path.isfile(leanchecker_bin), "NO_LEANCHECKER", "leanchecker executable not found")
    require(os.path.isfile(lake_bin), "NO_LAKE", "lake executable not found")

    expected_lake = render_standalone_lake_files(theorems)

    with tempfile.TemporaryDirectory(prefix="pcwsc_lean_verify_") as tmp:
        if bundle_lake_dir is not None:
            for fname, expected_content in expected_lake.items():
                src_bytes = Path(os.path.join(bundle_lake_dir, fname)).read_bytes()
                require(b"\r" not in src_bytes, "CRLF_FOUND", f"CR byte found in {fname}")
                require(
                    src_bytes == expected_content.encode("utf-8"),
                    "LAKE_FILE_MISMATCH",
                    f"Standalone Lake file {fname} differs from canonical Pure-Init template",
                )
                Path(os.path.join(tmp, fname)).write_bytes(src_bytes)
        else:
            for fname, expected_content in expected_lake.items():
                Path(os.path.join(tmp, fname)).write_bytes(expected_content.encode("utf-8"))

        Path(os.path.join(tmp, f"{LEAN_NAMESPACE}.lean")).write_bytes(src.encode("utf-8"))

        cp_build = subprocess.run(
            [lake_bin, "build", LEAN_NAMESPACE],
            cwd=tmp,
            capture_output=True,
            text=True,
            timeout=180,
        )
        require(cp_build.returncode == 0, "LAKE_BUILD_FAIL", f"rc={cp_build.returncode} err={cp_build.stderr}")
        combined_build = (cp_build.stdout + cp_build.stderr).lower()
        require("warning:" not in combined_build, "LEAN_BUILD_WARNING", cp_build.stdout + cp_build.stderr)

        cp_ax = subprocess.run(
            [lake_bin, "env", "lean", f"{VERIFY_AXIOMS_MODULE}.lean"],
            cwd=tmp,
            capture_output=True,
            text=True,
            timeout=180,
        )
        require(cp_ax.returncode == 0, "VERIFY_AXIOMS_FAIL", f"rc={cp_ax.returncode} err={cp_ax.stderr}")
        ax_lines = [ln.strip() for ln in cp_ax.stdout.splitlines() if ln.strip()]
        require(len(ax_lines) == len(theorems), "AXIOM_LINE_COUNT", f"Expected {len(theorems)}, got {len(ax_lines)}")
        for thm, ln in zip(theorems, ax_lines):
            expected_ln = f"'{LEAN_NAMESPACE}.{thm}' does not depend on any axioms"
            require(ln == expected_ln, "NONEMPTY_AXIOMS", f"Expected {expected_ln!r}, got {ln!r}")

        cp_chk = subprocess.run(
            [lake_bin, "env", leanchecker_bin, "--fresh", LEAN_NAMESPACE],
            cwd=tmp,
            capture_output=True,
            text=True,
            timeout=300,
        )
        require(cp_chk.returncode == 0, "LEANCHECKER_FAIL", f"rc={cp_chk.returncode} err={cp_chk.stderr}")

    return {
        "lean_toolchain": LEAN_TOOLCHAIN,
        "lake_build_rc": 0,
        "compiler_warnings": 0,
        "leanchecker_fresh_rc": 0,
        "theorems_verified": len(theorems),
        "literal_empty_axioms_count": len(theorems),
        "disallowed_axioms": 0,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="pcwsc Pure-Init Lean 4.36.0 certificate emitter")
    parser.add_argument("--cert-json", required=True, type=str, help="Path to certificate.json")
    parser.add_argument("--out-lean", required=True, type=str, help="Output path for CompiledModelCert.lean")
    parser.add_argument("--verify-lean", action="store_true", help="Run isolated lake build + leanchecker --fresh")
    args = parser.parse_args(argv)

    cert_doc = load_strict_exact_json(args.cert_json)
    cert_core_sha = cert_doc["cert_core_sha256"]
    require(type(cert_core_sha) is str, "BAD_SHA", "Missing cert_core_sha256")
    emit_meta = emit_lean_cert_file(cert_doc, cert_core_sha, args.out_lean)
    if args.verify_lean:
        emit_meta["live_lean"] = verify_lean_cert_live(args.out_lean, expected_theorems=emit_meta["theorem_names"])
    sys.stdout.write(canonical_json_bytes(emit_meta).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
