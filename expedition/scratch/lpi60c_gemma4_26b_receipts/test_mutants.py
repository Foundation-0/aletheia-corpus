#!/usr/bin/env python3
"""100% AST & receipt-tamper mutation test suite for verify_lpi60c_receipts.py.

Copies sealed receipts into an isolated temporary directory and applies 12 distinct
tamper/corruption mutants (re-sealing SHA256SUMS where appropriate so semantic
checks—not merely hash mismatches—are genuinely exercised). Every mutant MUST be
killed (raise VerificationError).

Pure Python standard library only; zero bare assert statements.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import sys
import tempfile
from typing import Callable

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from verify_lpi60c_receipts import VerificationError, verify_all  # noqa: E402


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"MUTANT_HARNESS_ERROR: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def reseal_sha256sums(rdir: Path) -> None:
    lines = []
    for p in sorted(rdir.glob("*.json")):
        lines.append(f"{sha256_file(p)}  {p.name}")
    (rdir / "SHA256SUMS").write_text("\n".join(lines) + "\n", encoding="utf-8")


def mutate_json(path: Path, fn: Callable[[dict], None], reseal: bool = True) -> None:
    obj = json.loads(path.read_text(encoding="utf-8"))
    fn(obj)
    path.write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")
    if reseal:
        reseal_sha256sums(path.parent)


def run_mutant_suite(receipts_dir: Path, prereg_path: Path) -> dict[str, object]:
    # Baseline must PASS
    base = verify_all(receipts_dir=receipts_dir, prereg_path=prereg_path)
    require(base["status"] == "PASS", "Baseline verification failed")

    mutants: list[tuple[str, Callable[[Path, Path, Path], None]]] = []

    def m01_sha_tamper(rdir: Path, _p: Path, _s: Path) -> None:
        p = rdir / "summary.json"
        p.write_text(p.read_text(encoding="utf-8") + " ", encoding="utf-8")

    def m02_prereg_sha_mismatch(rdir: Path, _p: Path, _s: Path) -> None:
        mutate_json(rdir / "stage_g0_baseline.json", lambda o: o.__setitem__("prereg_sha256", "0" * 64))

    def m03_usws_comb_corrupt(rdir: Path, _p: Path, _s: Path) -> None:
        mutate_json(
            rdir / "stage_g1_usws_moe.json",
            lambda o: o["combinatorial_reference"].__setitem__("exact_uniform_pair_frac", "7/2031"),
        )

    def m04_usws_agg_forge(rdir: Path, _p: Path, _s: Path) -> None:
        def _f(o: dict) -> None:
            cur = int(o["summary_all_30"]["fiedler_beats_rand_count"])
            o["summary_all_30"]["fiedler_beats_rand_count"] = (cur + 1) if cur < 30 else (cur - 1)
        mutate_json(rdir / "stage_g1_usws_moe.json", _f)

    def m05_p1c_violation(rdir: Path, _p: Path, _s: Path) -> None:
        def _f(o: dict) -> None:
            first_arm = next(iter(o["arms"].values()))
            o["arms"]["G2_illegal_wt_nrem_pcwsc_drq"] = first_arm
        mutate_json(rdir / "stage_g2_quant_rem.json", _f)

    def m06_zero_drift_break(rdir: Path, _p: Path, _s: Path) -> None:
        mutate_json(rdir / "stage_g3_schmitt_zero_drift.json", lambda o: o.__setitem__("weights_sha256_after", "f" * 64))

    def m07_verdict_forgery(rdir: Path, _p: Path, _s: Path) -> None:
        def _f(o: dict) -> None:
            cur = o["gate_verdicts"]["G2b_fwht_4b_pcwsc_drq"]
            o["gate_verdicts"]["G2b_fwht_4b_pcwsc_drq"] = "FALSIFIED" if cur != "FALSIFIED" else "VERIFIED"
        mutate_json(rdir / "summary.json", _f)

    def m08_nvml_reciprocal_corrupt(rdir: Path, _p: Path, _s: Path) -> None:
        def _f(o: dict) -> None:
            o["nvml_final"]["energy_tok_per_j"] = float(o["nvml_final"]["energy_tok_per_j"]) * 2.5
        mutate_json(rdir / "stage_g3_schmitt_zero_drift.json", _f)

    def m09_nvml_disclaimer_stripped(rdir: Path, _p: Path, _s: Path) -> None:
        def _f(o: dict) -> None:
            o["nvml_final"]["methodology_disclaimer"] = "GPU power measured."
        mutate_json(rdir / "stage_g3_schmitt_zero_drift.json", _f)

    def m10_forbidden_host_path(rdir: Path, _p: Path, _s: Path) -> None:
        mutate_json(rdir / "summary.json", lambda o: o.__setitem__("leaked_path", "/" + "home/alice/secret"))

    def m11_missing_from_sha256sums(rdir: Path, _p: Path, _s: Path) -> None:
        lines = (rdir / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
        kept = [l for l in lines if "stage_g2_quant_rem.json" not in l]
        (rdir / "SHA256SUMS").write_text("\n".join(kept) + "\n", encoding="utf-8")

    def m12_bare_assert_ast_injection(_rdir: Path, _p: Path, sdir: Path) -> None:
        (sdir / "bad_assert_sample.py").write_text("def f(x):\n    assert x > 0\n    return x\n", encoding="utf-8")

    mutants.extend(
        [
            ("M01_sha256sums_byte_tamper", m01_sha_tamper),
            ("M02_prereg_sha_mismatch", m02_prereg_sha_mismatch),
            ("M03_usws_7_2032_corrupt", m03_usws_comb_corrupt),
            ("M04_usws_per_layer_agg_forgery", m04_usws_agg_forge),
            ("M05_p1c_wt_nrem_pcwsc_violation", m05_p1c_violation),
            ("M06_zero_drift_sha_mismatch", m06_zero_drift_break),
            ("M07_gate_verdict_forgery", m07_verdict_forgery),
            ("M08_nvml_reciprocal_corrupt", m08_nvml_reciprocal_corrupt),
            ("M09_nvml_disclaimer_stripped", m09_nvml_disclaimer_stripped),
            ("M10_forbidden_host_path_leak", m10_forbidden_host_path),
            ("M11_missing_receipt_in_sha256sums", m11_missing_from_sha256sums),
            ("M12_bare_assert_ast_injection", m12_bare_assert_ast_injection),
        ]
    )

    killed = 0
    details: list[dict[str, str]] = []
    for name, mutator in mutants:
        with tempfile.TemporaryDirectory(prefix="gemma4_mutant_") as tmp_s:
            tmp = Path(tmp_s)
            r_copy = tmp / "receipts"
            shutil.copytree(receipts_dir, r_copy)
            p_copy = tmp / prereg_path.name
            shutil.copy2(prereg_path, p_copy)
            s_copy = tmp / "py_scan"
            s_copy.mkdir(parents=True, exist_ok=True)
            (s_copy / "clean.py").write_text("def ok(x):\n    return x + 1\n", encoding="utf-8")

            mutator(r_copy, p_copy, s_copy)
            was_killed = False
            reason = ""
            try:
                verify_all(receipts_dir=r_copy, prereg_path=p_copy, study_dir_for_ast=s_copy)
            except VerificationError as exc:
                was_killed = True
                reason = str(exc)

            require(was_killed, f"SURVIVED MUTANT: {name}")
            killed += 1
            details.append({"mutant": name, "status": "KILLED", "reason": reason[:140]})

    return {
        "status": "PASS",
        "mutants_total": len(mutants),
        "mutants_killed": killed,
        "kill_rate_pct": round(100.0 * killed / len(mutants), 2),
        "details": details,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="100% AST & receipt-tamper mutant kill suite.")
    parser.add_argument("--receipts-dir", type=Path, required=True)
    parser.add_argument("--prereg", type=Path, required=True)
    args = parser.parse_args()
    out = run_mutant_suite(args.receipts_dir, args.prereg)
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
