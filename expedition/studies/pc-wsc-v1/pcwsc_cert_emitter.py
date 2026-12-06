#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-PC-WSC-V1: Standalone Pure-Init Lean 4.36.0 Certificate Emitter & Live Verifier.

Reads a verified PC-WSC layer certificate manifest (e.g. artifacts/smollm2_360m_manifest.json),
audits every single LayerCert fail-closed via the exact-Q oracle (pcwsc_oracle.py),
emits a 100% standalone Pure-Init Lean 4.36.0 certificate file (artifacts/smollm2_360m_cert.lean),
and optionally compiles + verifies it live via `lean` + `leanchecker --fresh` (RC=0, literal []).
"""

from __future__ import annotations

import argparse
import json
import math
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from typing import Any

_HERE = str(pathlib.Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from pcwsc_oracle import (
    PCWSCOracleError,
    canonical_json_bytes,
    require_exact_int,
    require_ok,
    sha256_hex,
    verify_layer_cert_exact,
)


def _no_dup_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise PCWSCOracleError("JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _parse_float_strict(s: str) -> float:
    val = float(s)
    if not math.isfinite(val):
        raise PCWSCOracleError("JSON_NONFINITE", f"Non-finite float literal: {s}")
    if val == 0.0 and s.lstrip().startswith("-"):
        raise PCWSCOracleError("JSON_NEG_ZERO", f"Negative zero forbidden: {s}")
    mant = s.strip().lower().split("e", 1)[0]
    if val == 0.0 and any(ch in "123456789" for ch in mant):
        raise PCWSCOracleError("JSON_UNDERFLOW", f"Float underflowed to zero: {s}")
    return val


def _strict_load_manifest_json(raw_bytes: bytes) -> Any:
    require_ok(b"\r" not in raw_bytes, "JSON_CR_FORBIDDEN", "CR byte forbidden in LF-only JSON")
    try:
        return json.loads(
            raw_bytes.decode("utf-8"),
            object_pairs_hook=_no_dup_hook,
            parse_float=_parse_float_strict,
            parse_constant=lambda c: (_ for _ in ()).throw(
                PCWSCOracleError("JSON_NONFINITE", f"Forbidden constant: {c}")
            ),
        )
    except PCWSCOracleError:
        raise
    except (ValueError, UnicodeDecodeError) as exc:
        raise PCWSCOracleError("JSON_PARSE_ERROR", str(exc)) from exc


_LEAN_PREAMBLE = """/-
SPDX-License-Identifier: Apache-2.0
EXP-PC-WSC-V1 (V1.1 A-Priori Cal-Only): Emitted Real-Model Proof-Carrying Certificate.
Auto-generated deterministically from verified SmolLM2-360M layer telemetry with strictly
a-priori cal-only BandCert bounds (zero X_eval peeking).
100% Standalone Pure-Init Lean 4.36.0 (0 Mathlib, 0 sorry/admit/axiom,
literal [] axioms on every public theorem, verified via `leanchecker --fresh`).
-/

namespace PCWSCEmittedCert

theorem nat_ble_true_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact Nat.succ_le_succ (ih h)

theorem nat_beq_true_eq {a b : Nat} (h : Nat.beq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | succ _ => cases h
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact congrArg Nat.succ (ih h)

theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

structure BandCert where
  lamBarNum : Nat
  editEnergyNum : Nat
  quantEnergyNum : Nat
  youngP : Nat
  youngQ : Nat
  bandBoundNum : Nat

structure LayerCert where
  layerId : Nat
  mRows : Nat
  kCols : Nat
  bBits : Nat
  scaleBits : Nat
  extraBits : Nat
  nominalRowBits : Nat
  maxBiasedWeight : Nat
  empDriftNum : Nat
  empDriftDen : Nat
  certBoundNum : Nat
  certBoundDen : Nat
  slackCapNum : Nat
  slackCapDen : Nat
  bandCerts : List BandCert

def bandYoungUpper (b : BandCert) : Nat :=
  if Nat.beq b.editEnergyNum 0 then
    b.lamBarNum * b.quantEnergyNum
  else
    b.lamBarNum * (b.youngQ * (b.youngP + b.youngQ) * b.editEnergyNum +
                   b.youngP * (b.youngP + b.youngQ) * b.quantEnergyNum)

def bandYoungDen (b : BandCert) : Nat :=
  if Nat.beq b.editEnergyNum 0 then 1 else b.youngP * b.youngQ

def bandBoundValid (b : BandCert) : Prop :=
  0 < bandYoungDen b ∧ bandYoungUpper b ≤ b.bandBoundNum * bandYoungDen b

def allBandsValid (bs : List BandCert) : Prop :=
  match bs with
  | [] => True
  | b :: rest => bandBoundValid b ∧ allBandsValid rest

def sumBandBounds (bs : List BandCert) : Nat :=
  match bs with
  | [] => 0
  | b :: rest => b.bandBoundNum + sumBandBounds rest

def bitBudgetValid (c : LayerCert) : Prop :=
  c.extraBits = 0 ∧ c.kCols * c.bBits + c.scaleBits ≤ c.nominalRowBits

def bf16HeadroomValid (c : LayerCert) : Prop :=
  c.maxBiasedWeight ≤ 128

def driftCertified (c : LayerCert) : Prop :=
  0 < c.empDriftDen ∧ 0 < c.certBoundDen ∧
  c.empDriftNum * c.certBoundDen ≤ c.certBoundNum * c.empDriftDen

def slackNonVacuous (c : LayerCert) : Prop :=
  0 < c.empDriftNum ∧ 0 < c.slackCapDen ∧
  c.certBoundNum * c.empDriftDen * c.slackCapDen ≤
    c.slackCapNum * c.empDriftNum * c.certBoundDen

def nonEmptyBands (bs : List BandCert) : Prop :=
  match bs with
  | [] => False
  | _ :: _ => True

def bandsAggregateValid (c : LayerCert) : Prop :=
  nonEmptyBands c.bandCerts ∧ allBandsValid c.bandCerts ∧ sumBandBounds c.bandCerts ≤ c.certBoundNum

def pcwsc_layer_cert_valid (c : LayerCert) : Prop :=
  bitBudgetValid c ∧
  bf16HeadroomValid c ∧
  bandsAggregateValid c ∧
  driftCertified c ∧
  slackNonVacuous c

def bandBoundCheck (b : BandCert) : Bool :=
  Nat.ble 1 (bandYoungDen b) && Nat.ble (bandYoungUpper b) (b.bandBoundNum * bandYoungDen b)

def allBandsCheck (bs : List BandCert) : Bool :=
  match bs with
  | [] => true
  | b :: rest => bandBoundCheck b && allBandsCheck rest

def nonEmptyBandsCheck (bs : List BandCert) : Bool :=
  match bs with
  | [] => false
  | _ :: _ => true

def layerCertCheck (c : LayerCert) : Bool :=
  Nat.beq c.extraBits 0 &&
  Nat.ble (c.kCols * c.bBits + c.scaleBits) c.nominalRowBits &&
  Nat.ble c.maxBiasedWeight 128 &&
  nonEmptyBandsCheck c.bandCerts &&
  allBandsCheck c.bandCerts &&
  Nat.ble (sumBandBounds c.bandCerts) c.certBoundNum &&
  Nat.ble 1 c.empDriftDen &&
  Nat.ble 1 c.certBoundDen &&
  Nat.ble (c.empDriftNum * c.certBoundDen) (c.certBoundNum * c.empDriftDen) &&
  Nat.ble 1 c.empDriftNum &&
  Nat.ble 1 c.slackCapDen &&
  Nat.ble (c.certBoundNum * c.empDriftDen * c.slackCapDen)
          (c.slackCapNum * c.empDriftNum * c.certBoundDen)

theorem nonEmptyBandsCheck_sound {bs : List BandCert} (h : nonEmptyBandsCheck bs = true) :
    nonEmptyBands bs := by
  cases bs with
  | nil => cases h
  | cons _ _ => exact True.intro

theorem bandBoundCheck_sound {b : BandCert} (h : bandBoundCheck b = true) : bandBoundValid b := by
  unfold bandBoundCheck at h
  exact ⟨nat_ble_true_le (bool_and_left h), nat_ble_true_le (bool_and_right h)⟩

theorem allBandsCheck_sound {bs : List BandCert} (h : allBandsCheck bs = true) : allBandsValid bs := by
  induction bs with
  | nil => exact True.intro
  | cons b rest ih =>
      unfold allBandsCheck at h
      exact ⟨bandBoundCheck_sound (bool_and_left h), ih (bool_and_right h)⟩

theorem layerCertCheck_sound {c : LayerCert} (h : layerCertCheck c = true) :
    pcwsc_layer_cert_valid c := by
  unfold layerCertCheck at h
  have h12 := bool_and_right h
  have h11r := bool_and_left h
  have h11 := bool_and_right h11r
  have h10r := bool_and_left h11r
  have h10 := bool_and_right h10r
  have h9r := bool_and_left h10r
  have h9 := bool_and_right h9r
  have h8r := bool_and_left h9r
  have h8 := bool_and_right h8r
  have h7r := bool_and_left h8r
  have h7 := bool_and_right h7r
  have h6r := bool_and_left h7r
  have h6 := bool_and_right h6r
  have h5r := bool_and_left h6r
  have h5 := bool_and_right h5r
  have h4r := bool_and_left h5r
  have h4 := bool_and_right h4r
  have h3r := bool_and_left h4r
  have h3 := bool_and_right h3r
  have h2r := bool_and_left h3r
  have h2 := bool_and_right h2r
  have h1 := bool_and_left h2r
  refine ⟨⟨nat_beq_true_eq h1, nat_ble_true_le h2⟩,
          nat_ble_true_le h3,
          ⟨nonEmptyBandsCheck_sound h4, allBandsCheck_sound h5, nat_ble_true_le h6⟩,
          ⟨nat_ble_true_le h7, nat_ble_true_le h8, nat_ble_true_le h9⟩,
          ⟨nat_ble_true_le h10, nat_ble_true_le h11, nat_ble_true_le h12⟩⟩

def allLayersValid (cs : List LayerCert) : Prop :=
  match cs with
  | [] => True
  | c :: rest => pcwsc_layer_cert_valid c ∧ allLayersValid rest

def allLayersCheck (cs : List LayerCert) : Bool :=
  match cs with
  | [] => true
  | c :: rest => layerCertCheck c && allLayersCheck rest

theorem allLayersCheck_sound {cs : List LayerCert} (h : allLayersCheck cs = true) :
    allLayersValid cs := by
  induction cs with
  | nil => exact True.intro
  | cons c rest ih =>
      unfold allLayersCheck at h
      exact ⟨layerCertCheck_sound (bool_and_left h), ih (bool_and_right h)⟩
"""


def _format_band_lean(b: dict[str, Any]) -> str:
    return (
        "      { "
        f"lamBarNum := {require_exact_int(b['lam_bar_num'], 'EMIT_INT', 'lam_bar_num')}, "
        f"editEnergyNum := {require_exact_int(b['edit_energy_num'], 'EMIT_INT', 'edit_energy_num')}, "
        f"quantEnergyNum := {require_exact_int(b['quant_energy_num'], 'EMIT_INT', 'quant_energy_num')}, "
        f"youngP := {require_exact_int(b['young_p'], 'EMIT_INT', 'young_p')}, "
        f"youngQ := {require_exact_int(b['young_q'], 'EMIT_INT', 'young_q')}, "
        f"bandBoundNum := {require_exact_int(b['band_bound_num'], 'EMIT_INT', 'band_bound_num')} }}"
    )


def _format_layer_cert_lean(def_name: str, cert: dict[str, Any]) -> str:
    bands_str = ",\n".join(_format_band_lean(b) for b in cert["band_certs"])
    return (
        f"def {def_name} : LayerCert :=\n"
        f"  {{ layerId := {cert['layer_id']}\n"
        f"    mRows := {cert['m_rows']}\n"
        f"    kCols := {cert['k_cols']}\n"
        f"    bBits := {cert['b_bits']}\n"
        f"    scaleBits := {cert['scale_bits']}\n"
        f"    extraBits := {cert['extra_bits']}\n"
        f"    nominalRowBits := {cert['nominal_row_bits']}\n"
        f"    maxBiasedWeight := {cert['max_biased_weight']}\n"
        f"    empDriftNum := {cert['emp_drift_num']}\n"
        f"    empDriftDen := {cert['emp_drift_den']}\n"
        f"    certBoundNum := {cert['cert_bound_num']}\n"
        f"    certBoundDen := {cert['cert_bound_den']}\n"
        f"    slackCapNum := {cert['slack_cap_num']}\n"
        f"    slackCapDen := {cert['slack_cap_den']}\n"
        f"    bandCerts := [\n{bands_str}\n    ] }}\n"
    )


def emit_lean_cert_from_manifest(manifest_path: pathlib.Path, out_lean_path: pathlib.Path) -> dict[str, Any]:
    raw = manifest_path.read_bytes()
    env = _strict_load_manifest_json(raw)
    require_ok(isinstance(env, dict) and env.get("schema") == "pc_wsc.smollm2_360m_manifest.v1",
               "MANIFEST_SCHEMA", "Invalid manifest schema")
    man = env.get("manifest")
    require_ok(isinstance(man, dict), "MANIFEST_BODY", "Missing manifest body")
    expected_sha = sha256_hex(canonical_json_bytes(man))
    require_ok(env.get("payload_sha256") == expected_sha,
               "MANIFEST_SHA_MISMATCH", f"Manifest SHA mismatch: {env.get('payload_sha256')} != {expected_sha}")

    certs = man.get("certificates")
    require_ok(isinstance(certs, list) and len(certs) >= 8,
               "MANIFEST_CERT_COUNT", "Manifest must contain >= 8 compiled layer certificates")

    chunks: list[str] = [_LEAN_PREAMBLE]
    def_names: list[str] = []
    thm_names: list[str] = [
        "nat_ble_true_le", "nat_beq_true_eq", "bool_and_left", "bool_and_right",
        "nonEmptyBandsCheck_sound", "bandBoundCheck_sound", "allBandsCheck_sound",
        "layerCertCheck_sound", "allLayersCheck_sound",
    ]

    for rec in certs:
        require_ok(isinstance(rec, dict) and isinstance(rec.get("layer_cert"), dict),
                   "MANIFEST_REC", "Bad certificate record")
        lc = rec["layer_cert"]
        # Fail-closed exact-Q audit before emitting Lean!
        ver = verify_layer_cert_exact(lc)
        # Cross-check manifest float fields against exact-Q LayerCert values (P2-8)!
        emp_q = Fraction(lc["emp_drift_num"], lc["emp_drift_den"])
        bnd_q = Fraction(lc["cert_bound_num"], lc["cert_bound_den"])
        slk_q = bnd_q / emp_q
        emp_f = float(rec["emp_drift_f"])
        bnd_f = float(rec["cert_bound_f"])
        slk_f = float(rec["slack_ratio"])
        require_ok(
            emp_f <= float(emp_q) + 1e-9 * max(1.0, emp_f)
            and abs(float(emp_q) - emp_f) <= max(2.0 / float(lc["emp_drift_den"]), 1e-6 * max(1.0, emp_f)),
            "MANIFEST_EMP_FLOAT_MISMATCH",
            f"emp_drift_f {emp_f} inconsistent with exact-Q {emp_q}",
        )
        require_ok(
            abs(float(bnd_q) - bnd_f) <= 1e-9 * max(1.0, bnd_f),
            "MANIFEST_BOUND_FLOAT_MISMATCH",
            f"cert_bound_f {bnd_f} != exact-Q {float(bnd_q)}",
        )
        require_ok(
            abs(float(slk_q) - slk_f) <= 1e-9 * max(1.0, slk_f),
            "MANIFEST_SLACK_FLOAT_MISMATCH",
            f"slack_ratio {slk_f} != exact-Q {float(slk_q)}",
        )
        require_ok(ver["valid"] is True and rec.get("bound_holds") is True,
                   "MANIFEST_BOUND_FLAG", "Manifest bound_holds mismatch")
        l_idx = require_exact_int(rec["layer_index"], "EMIT_INT", "layer_index")
        b_bits = require_exact_int(rec["b_bits"], "EMIT_INT", "b_bits")
        proj_clean = re.sub(r"[^A-Za-z0-9_]", "_", str(rec["projection"]))
        arm_tag = re.sub(r"[^A-Za-z0-9_]", "_", str(rec.get("arm", "A8")))
        suffix = f"_{arm_tag}" if arm_tag != "A8" else ""
        def_name = f"cert_L{l_idx}_{proj_clean}_{b_bits}bit{suffix}"
        thm_name = f"smollm2_L{l_idx}_{proj_clean}_{b_bits}bit{suffix}_valid"
        def_names.append(def_name)
        thm_names.append(thm_name)
        chunks.append(_format_layer_cert_lean(def_name, lc))
        chunks.append(
            f"theorem {thm_name} : pcwsc_layer_cert_valid {def_name} :=\n"
            f"  layerCertCheck_sound rfl\n"
        )

    list_str = ", ".join(def_names)
    chunks.append(f"def smollm2AllLayerCerts : List LayerCert := [{list_str}]\n")
    chunks.append(
        "theorem smollm2_360m_all_layers_certified : allLayersValid smollm2AllLayerCerts :=\n"
        "  allLayersCheck_sound rfl\n"
    )
    thm_names.append("smollm2_360m_all_layers_certified")
    chunks.append("end PCWSCEmittedCert\n")

    lean_text = "\n".join(chunks)
    out_lean_path.parent.mkdir(parents=True, exist_ok=True)
    out_lean_path.write_bytes(lean_text.encode("utf-8"))
    lean_sha = sha256_hex(lean_text.encode("utf-8"))
    return {
        "manifest_sha256": expected_sha,
        "emitted_lean_sha256": lean_sha,
        "n_layer_certs": len(def_names),
        "n_total_theorems": len(thm_names),
        "theorem_names": thm_names,
    }


def _find_tool(name: str) -> str:
    local_bin = pathlib.Path.home() / ".local" / "bin" / name
    if local_bin.is_file() and os.access(str(local_bin), os.X_OK):
        return str(local_bin)
    found = shutil.which(name)
    require_ok(found is not None, "TOOL_MISSING", f"Required tool not found: {name}")
    return str(found)


def verify_standalone_lean_cert(lean_path: pathlib.Path, expected_theorems: list[str] | None = None) -> dict[str, Any]:
    """Compile standalone Pure-Init Lean file in isolated tempdir, verify #print axioms == []
    for EVERY public theorem, and run `leanchecker --fresh` (RC=0)."""
    lean_bin = _find_tool("lean")
    lake_bin = _find_tool("lake")
    leanchecker_bin = _find_tool("leanchecker")

    src_text = lean_path.read_text(encoding="utf-8")
    found_thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", src_text, flags=re.M)
    require_ok(len(found_thms) > 0, "LEAN_NO_THEOREMS", "No public theorems found in Lean file")
    if expected_theorems is not None:
        require_ok(set(found_thms) == set(expected_theorems),
                   "LEAN_THM_SET_MISMATCH", "Emitted theorem set mismatch")

    ns_match = re.search(r"^namespace\s+([A-Za-z0-9_]+)", src_text, flags=re.M)
    ns = ns_match.group(1) if ns_match else ""
    mod_name = "EmittedCertMod"

    with tempfile.TemporaryDirectory(prefix="pcwsc_lean_verify_") as tmp:
        tmp_dir = pathlib.Path(tmp)
        (tmp_dir / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
        (tmp_dir / "lakefile.toml").write_text(
            f'name = "pcwsc-emitted-check"\nversion = "0.1.0"\n'
            f'defaultTargets = ["{mod_name}", "VerifyEmitted"]\n\n'
            f'[[lean_lib]]\nname = "{mod_name}"\n\n'
            f'[[lean_lib]]\nname = "VerifyEmitted"\n',
            encoding="utf-8",
        )
        (tmp_dir / "lake-manifest.json").write_text(
            '{"version":"1.3.0","packagesDir":".lake/packages","packages":[],'
            '"name":"«pcwsc-emitted-check»","lakeDir":".lake","fixedToolchain":false}\n',
            encoding="utf-8",
        )
        (tmp_dir / f"{mod_name}.lean").write_text(src_text, encoding="utf-8")

        prefix = f"{ns}." if ns else ""
        verify_lines = [f"import {mod_name}"] + [f"#print axioms {prefix}{t}" for t in found_thms]
        (tmp_dir / "VerifyEmitted.lean").write_text("\n".join(verify_lines) + "\n", encoding="utf-8")

        # 1. Isolated lake build
        res_build = subprocess.run(
            [lake_bin, "build"], cwd=str(tmp_dir), capture_output=True, text=True, timeout=180
        )
        require_ok(res_build.returncode == 0, "LEAN_BUILD_FAIL", f"lake build failed: {res_build.stderr}")

        # 2. Live #print axioms verification (EVERY theorem must print literal `does not depend on any axioms`)
        res_ax = subprocess.run(
            [lake_bin, "env", lean_bin, "VerifyEmitted.lean"],
            cwd=str(tmp_dir), capture_output=True, text=True, timeout=120,
        )
        require_ok(res_ax.returncode == 0 and res_ax.stderr == "",
                   "LEAN_AXIOM_RUN_FAIL", f"VerifyEmitted failed: rc={res_ax.returncode} err={res_ax.stderr}")
        ax_lines = [ln.strip() for ln in res_ax.stdout.splitlines() if ln.strip()]
        require_ok(len(ax_lines) == len(found_thms),
                   "LEAN_AXIOM_COUNT_MISMATCH", f"Expected {len(found_thms)} axiom lines, got {len(ax_lines)}")
        bad_lines = [ln for ln in ax_lines if "does not depend on any axioms" not in ln]
        require_ok(len(bad_lines) == 0, "LEAN_DISALLOWED_AXIOMS", f"Non-empty axioms: {bad_lines[:5]}")

        # 3. leanchecker --fresh on both modules
        res_lc1 = subprocess.run(
            [lake_bin, "env", leanchecker_bin, "--fresh", mod_name],
            cwd=str(tmp_dir), capture_output=True, text=True, timeout=180,
        )
        require_ok(res_lc1.returncode == 0, "LEANCHECKER_MOD_FAIL", f"leanchecker {mod_name} failed: {res_lc1.stderr}")
        res_lc2 = subprocess.run(
            [lake_bin, "env", leanchecker_bin, "--fresh", "VerifyEmitted"],
            cwd=str(tmp_dir), capture_output=True, text=True, timeout=180,
        )
        require_ok(res_lc2.returncode == 0, "LEANCHECKER_VERIFY_FAIL", f"leanchecker VerifyEmitted failed: {res_lc2.stderr}")

    return {
        "theorems_verified": len(found_thms),
        "all_literal_empty_axioms": True,
        "lake_build_rc": 0,
        "leanchecker_fresh_mod_rc": 0,
        "leanchecker_fresh_verify_rc": 0,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="PC-WSC v1 Standalone Lean 4.36.0 Certificate Emitter")
    default_art = pathlib.Path(__file__).resolve().parent / "artifacts"
    parser.add_argument("--manifest", type=str, default=str(default_art / "smollm2_360m_manifest.json"))
    parser.add_argument("--out", type=str, default=str(default_art / "smollm2_360m_cert.lean"))
    parser.add_argument("--verify", action="store_true", help="Live compile and run leanchecker --fresh")
    args = parser.parse_args()

    emit_info = emit_lean_cert_from_manifest(pathlib.Path(args.manifest), pathlib.Path(args.out))
    out: dict[str, Any] = {"schema": "pc_wsc.cert_emitter.v1", "emit": emit_info}
    if args.verify:
        out["live_lean_verification"] = verify_standalone_lean_cert(
            pathlib.Path(args.out), expected_theorems=emit_info["theorem_names"]
        )
    sys.stdout.buffer.write(canonical_json_bytes(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
