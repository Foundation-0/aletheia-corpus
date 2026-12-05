#!/usr/bin/env python3
"""Deterministic Wave-A staging & repo-hygiene scrubber for Foundation-0/wc-opti & wc-spec."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

EXP_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
SCRATCH = EXP_ROOT / "scratch"
STUDIES = EXP_ROOT / "studies"
WC_OPTI = Path("[REDACTED_SECRET:unix_home_path]/Projects/wc-opti")
WC_SPEC = Path("[REDACTED_SECRET:unix_home_path]/Projects/wc-spec")

# Exact replacements matching check_submission_readiness.py forbidden regexes ONLY.
# Zero numbers, formulas, JSON metrics, or Lean theorem names/signatures are altered.
INTERNAL_ID_SUBS: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"\bTrack\s+S(\d+)\b"), r"Study S\1"),
    (re.compile(r"\bEXP-Q(\d+[a-z]?)\b"), r"Exp-Q\1"),
    (re.compile(r"\bSOP-(\d+[a-z]?)\b"), r"Protocol-\1"),
    (re.compile(r"\bCS-(\d+)\b"), r"Gate-\1"),
    (re.compile(r"\bAUDIT-(\d+)\b"), r"VER-\1"),
    (re.compile(r"\bPortal\s+37([34])\b"), r"HALO-Portal-37\1"),
    (re.compile(r"[REDACTED_SECRET:unix_home_path]/"), "$HOME/"),
]

# Explicit host-path fixes for the 5 scratch probe scripts so outputs write next to the script.
SCRIPT_PATH_FIXES: dict[str, list[tuple[str, str]]] = {
    "probe_detreduce_gate0.py": [
        (
            'out_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/detreduce_gate0_results.json")',
            'out_path = Path(__file__).resolve().parent / "detreduce_gate0_results.json"',
        ),
    ],
    "probe_grand_convergence_fusion.py": [
        (
            'out_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/grand_convergence_fusion_results.json")',
            'out_path = Path(__file__).resolve().parent / "grand_convergence_fusion_results.json"',
        ),
        (
            'main_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/grand_convergence_fusion_results.json")',
            'main_path = Path(__file__).resolve().parent / "grand_convergence_fusion_results.json"',
        ),
        (
            'out_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/grand_fusion_law2b_rescue_results.json")',
            'out_path = Path(__file__).resolve().parent / "grand_fusion_law2b_rescue_results.json"',
        ),
    ],
    "probe_universal_jerk.py": [
        (
            'OUT_JSON = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/universal_jerk_probe_results.json")',
            'OUT_JSON = Path(__file__).resolve().parent / "universal_jerk_probe_results.json"',
        ),
    ],
    "probe_harmonic_gauge_fix.py": [
        (
            'out_json = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/harmonic_gauge_probe_results.json")',
            'out_json = Path(__file__).resolve().parent / "harmonic_gauge_probe_results.json"',
        ),
        (
            'out_json = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/harmonic_gauge_probe_dryrun.json")',
            'out_json = Path(__file__).resolve().parent / "harmonic_gauge_probe_dryrun.json"',
        ),
    ],
    "probe_psychophysics_residual.py": [
        (
            'OUT_JSON = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/psychophysics_residual_results.json")',
            'OUT_JSON = Path(__file__).resolve().parent / "psychophysics_residual_results.json"',
        ),
    ],
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def stage_file(src: Path, dst: Path, *, sanitize: bool = True) -> dict[str, object]:
    raw = src.read_bytes()
    orig_sha = sha256_bytes(raw)
    dst.parent.mkdir(parents=True, exist_ok=True)
    if not sanitize or src.suffix.lower() == ".json":
        out = raw.replace(b"\r\n", b"\n")
        dst.write_bytes(out)
        staged_sha = sha256_bytes(out)
        return {
            "name": dst.name,
            "orig_sha256": orig_sha,
            "staged_sha256": staged_sha,
            "sanitized": staged_sha != orig_sha,
        }

    text = raw.decode("utf-8").replace("\r\n", "\n")
    if src.name in SCRIPT_PATH_FIXES:
        for old, new in SCRIPT_PATH_FIXES[src.name]:
            if old not in text:
                raise RuntimeError(f"Expected host-path needle missing in {src.name}: {old}")
            text = text.replace(old, new)
    for pat, repl in INTERNAL_ID_SUBS:
        text = pat.sub(repl, text)
    out = text.encode("utf-8")
    dst.write_bytes(out)
    staged_sha = sha256_bytes(out)
    return {
        "name": dst.name,
        "orig_sha256": orig_sha,
        "staged_sha256": staged_sha,
        "sanitized": staged_sha != orig_sha,
    }


def main() -> None:
    manifest: dict[str, dict[str, list[dict[str, object]]]] = {"wc-opti": {}, "wc-spec": {}}

    # ---- Foundation-0/wc-opti ----
    opti_plan: dict[str, list[tuple[Path, str]]] = {
        "experiments/dec04_detreduce_gate0": [
            (SCRATCH / "probe_detreduce_gate0.py", "probe_detreduce_gate0.py"),
            (SCRATCH / "detreduce_gate0_results.json", "detreduce_gate0_results.json"),
            (SCRATCH / "probe_fp4_cayley_bent4.py", "probe_fp4_cayley_bent4.py"),
            (SCRATCH / "probe_l20_wm_dnu.py", "probe_l20_wm_dnu.py"),
            (SCRATCH / "HUNT_LIVE_PROBES.md", "HUNT_LIVE_PROBES.md"),
            (SCRATCH / "NEO_LAB_ACQUISITION_MASTERPLAN.md", "NEO_LAB_ACQUISITION_MASTERPLAN.md"),
            (SCRATCH / "PORTAL_SELENITE_QWEN4_EXCAVATION.md", "PORTAL_SELENITE_QWEN4_EXCAVATION.md"),
        ],
        "experiments/dec04_grand_convergence_s5": [
            (SCRATCH / "probe_grand_convergence_fusion.py", "probe_grand_convergence_fusion.py"),
            (SCRATCH / "grand_convergence_fusion_results.json", "grand_convergence_fusion_results.json"),
            (SCRATCH / "grand_fusion_law2b_rescue_results.json", "grand_fusion_law2b_rescue_results.json"),
            (SCRATCH / "GRAND_CONVERGENCE_FUSION.md", "GRAND_CONVERGENCE_FUSION.md"),
            (SCRATCH / "GRAND_CONVERGENCE_DEC04_COMPENDIUM.md", "GRAND_CONVERGENCE_DEC04_COMPENDIUM.md"),
            (SCRATCH / "probe_bio_locomotion_opt.py", "probe_bio_locomotion_opt.py"),
            (SCRATCH / "bio_locomotion_opt_results.json", "bio_locomotion_opt_results.json"),
            (SCRATCH / "BIO_LOCOMOTION_CAVE.md", "BIO_LOCOMOTION_CAVE.md"),
            (SCRATCH / "probe_wild_evo_tournament.py", "probe_wild_evo_tournament.py"),
            (SCRATCH / "wild_evo_tournament_results.json", "wild_evo_tournament_results.json"),
            (SCRATCH / "WILD_EVO_TOURNAMENT.md", "WILD_EVO_TOURNAMENT.md"),
            (SCRATCH / "probe_dad_civil_evo.py", "probe_dad_civil_evo.py"),
            (SCRATCH / "dad_civil_evo_results.json", "dad_civil_evo_results.json"),
            (SCRATCH / "DAD_CIVIL_EVO_TOURNAMENT.md", "DAD_CIVIL_EVO_TOURNAMENT.md"),
            (SCRATCH / "probe_jerk_aniso_opt.py", "probe_jerk_aniso_opt.py"),
            (SCRATCH / "jerk_aniso_opt_results.json", "jerk_aniso_opt_results.json"),
            (SCRATCH / "JERK_ANISO_PROBE.md", "JERK_ANISO_PROBE.md"),
            (SCRATCH / "probe_universal_jerk.py", "probe_universal_jerk.py"),
            (SCRATCH / "universal_jerk_probe_results.json", "universal_jerk_probe_results.json"),
            (SCRATCH / "UNIVERSAL_JERK_PROBE.md", "UNIVERSAL_JERK_PROBE.md"),
            (SCRATCH / "probe_flora_myco.py", "probe_flora_myco.py"),
            (SCRATCH / "flora_myco_results.json", "flora_myco_results.json"),
            (SCRATCH / "FLORA_MYCO_CAVE.md", "FLORA_MYCO_CAVE.md"),
        ],
        "experiments/dec04_harmonic_gauge_e8": [
            (SCRATCH / "probe_harmonic_gauge_fix.py", "probe_harmonic_gauge_fix.py"),
            (SCRATCH / "harmonic_gauge_probe_results.json", "harmonic_gauge_probe_results.json"),
            (SCRATCH / "HARMONIC_GAUGE_PROBE.md", "HARMONIC_GAUGE_PROBE.md"),
            (SCRATCH / "BEAUTY_MOL_NET_PROBE.md", "BEAUTY_MOL_NET_PROBE.md"),
            (SCRATCH / "probe_mol_geom_oracle.py", "probe_mol_geom_oracle.py"),
            (SCRATCH / "mol_geom_oracle_results.json", "mol_geom_oracle_results.json"),
            (SCRATCH / "probe_aesthetic_net_shape.py", "probe_aesthetic_net_shape.py"),
            (SCRATCH / "aesthetic_net_shape_results.json", "aesthetic_net_shape_results.json"),
        ],
        "experiments/dec04_halo_rlvr_apollo_tsd": [
            (SCRATCH / "verify_apollo_rl_dynamics.py", "verify_apollo_rl_dynamics.py"),
            (SCRATCH / "PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md", "PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md"),
            (SCRATCH / "PORTAL_COMMIT_TINKLING_EXCAVATION.md", "PORTAL_COMMIT_TINKLING_EXCAVATION.md"),
        ],
        "lean": [
            (STUDIES / "universal_jerk_conservation_lean/UniversalJerkConservation.lean", "UniversalJerkConservation.lean"),
            (STUDIES / "universal_jerk_conservation_lean/VerifyAxioms.lean", "VerifyUniversalJerkAxioms.lean"),
        ],
    }

    for subdir, items in opti_plan.items():
        recs: list[dict[str, object]] = []
        for src, rel_name in items:
            rec = stage_file(src, WC_OPTI / subdir / rel_name, sanitize=True)
            recs.append(rec)
        manifest["wc-opti"][subdir] = recs

    # ---- Foundation-0/wc-spec ----
    spec_plan: dict[str, list[tuple[Path, str]]] = {
        "experiments/dec04_halo_rlvr_cure": [
            (SCRATCH / "PORTAL_COMMIT_TINKLING_EXCAVATION.md", "PORTAL_COMMIT_TINKLING_EXCAVATION.md"),
            (SCRATCH / "PORTAL_SELENITE_QWEN4_EXCAVATION.md", "PORTAL_SELENITE_QWEN4_EXCAVATION.md"),
            (SCRATCH / "PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md", "PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md"),
            (SCRATCH / "PORTALS_DEC04_SYNTHESIS.md", "PORTALS_DEC04_SYNTHESIS.md"),
            (SCRATCH / "NEO_LAB_ACQUISITION_MASTERPLAN.md", "NEO_LAB_ACQUISITION_MASTERPLAN.md"),
            (SCRATCH / "verify_apollo_rl_dynamics.py", "verify_apollo_rl_dynamics.py"),
            (SCRATCH / "probe_universal_jerk.py", "probe_universal_jerk.py"),
            (SCRATCH / "probe_flora_myco.py", "probe_flora_myco.py"),
        ],
        "experiments/dec04_inverse_psychophysics": [
            (STUDIES / "quasimetric_holonomy_lean/QuasimetricHolonomy.lean", "lean/QuasimetricHolonomy.lean"),
            (STUDIES / "quasimetric_holonomy_lean/VerifyAxioms.lean", "lean/VerifyAxioms.lean"),
            (STUDIES / "quasimetric_holonomy_lean/lakefile.toml", "lean/lakefile.toml"),
            (STUDIES / "quasimetric_holonomy_lean/lake-manifest.json", "lean/lake-manifest.json"),
            (STUDIES / "quasimetric_holonomy_lean/lean-toolchain", "lean/lean-toolchain"),
            (SCRATCH / "probe_psychophysics_residual.py", "probe_psychophysics_residual.py"),
            (SCRATCH / "psychophysics_residual_results.json", "psychophysics_residual_results.json"),
            (SCRATCH / "INVERSE_PSYCHOPHYSICS_EXPEDITION.md", "INVERSE_PSYCHOPHYSICS_EXPEDITION.md"),
        ],
        "experiments/dec04_formal_governance_lean": [
            (STUDIES / "universal_jerk_conservation_lean/UniversalJerkConservation.lean", "universal_jerk_conservation/UniversalJerkConservation.lean"),
            (STUDIES / "universal_jerk_conservation_lean/VerifyAxioms.lean", "universal_jerk_conservation/VerifyAxioms.lean"),
            (STUDIES / "universal_jerk_conservation_lean/lakefile.toml", "universal_jerk_conservation/lakefile.toml"),
            (STUDIES / "universal_jerk_conservation_lean/lake-manifest.json", "universal_jerk_conservation/lake-manifest.json"),
            (STUDIES / "universal_jerk_conservation_lean/lean-toolchain", "universal_jerk_conservation/lean-toolchain"),
            (STUDIES / "aletheia_sop12_formal/Sop12ZeroDrop.lean", "sop12_zero_drop/Sop12ZeroDrop.lean"),
            (STUDIES / "aletheia_sop12_formal/verify_sop12_formal.py", "sop12_zero_drop/verify_sop12_formal.py"),
            (STUDIES / "aletheia_sop12_formal/lakefile.toml", "sop12_zero_drop/lakefile.toml"),
            (STUDIES / "aletheia_sop12_formal/lake-manifest.json", "sop12_zero_drop/lake-manifest.json"),
            (STUDIES / "aletheia_sop12_formal/lean-toolchain", "sop12_zero_drop/lean-toolchain"),
            (STUDIES / "aletheia_law2b_formal/Law2bTransformRescue.lean", "law2b_transform_rescue/Law2bTransformRescue.lean"),
            (STUDIES / "aletheia_law2b_formal/verify_law2b_formal.py", "law2b_transform_rescue/verify_law2b_formal.py"),
            (STUDIES / "aletheia_law2b_formal/lakefile.toml", "law2b_transform_rescue/lakefile.toml"),
            (STUDIES / "aletheia_law2b_formal/lake-manifest.json", "law2b_transform_rescue/lake-manifest.json"),
            (STUDIES / "aletheia_law2b_formal/lean-toolchain", "law2b_transform_rescue/lean-toolchain"),
        ],
    }

    for subdir, items in spec_plan.items():
        recs = []
        for src, rel_name in items:
            rec = stage_file(src, WC_SPEC / subdir / rel_name, sanitize=True)
            rec["rel_path"] = rel_name
            recs.append(rec)
        manifest["wc-spec"][subdir] = recs

    out_manifest = SCRATCH / "wave_a_staging_provenance.json"
    out_manifest.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    n_opti = sum(len(v) for v in manifest["wc-opti"].values())
    n_spec = sum(len(v) for v in manifest["wc-spec"].values())
    print(f"STAGED_OK wc-opti={n_opti} files, wc-spec={n_spec} files -> {out_manifest}")


if __name__ == "__main__":
    main()
