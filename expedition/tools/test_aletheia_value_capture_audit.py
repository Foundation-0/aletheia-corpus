#!/usr/bin/env python3
"""Self-test suite for Aletheia Value-Capture and Stranded-Value Auditor (CS-25 Gate).

Verifies fail-closed detection across all required failure and success modes:
1. Positive clean state (rc=0)
2. Stranded track detection (rc=2)
3. Unpushed git repo detection (rc=2)
4. Unpublished HF safetensors detection (rc=2)
5. Unpromoted .cu/.rs SOP-14 candidate detection (rc=2)
6. Malformed ledger detection (rc=2)
7. CLI subprocess execution across Python execution modes.

No bare asserts, zero floats, zero absolute path leaks.
"""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Dict, Any, List

# Ensure tools directory is in sys.path even under -I isolated mode
sys.path.insert(0, str(Path(__file__).resolve().parent))

# Import directly from tool module
from aletheia_value_capture_audit import (
    run_value_capture_audit,
    ALLOWED_TERMINAL_STATES,
)


def create_base_mock_ledger() -> Dict[str, Any]:
    """Return a baseline valid ledger structure."""
    return {
        "version": "1.0.0",
        "schema": "ALETHEIA_VALUE_CAPTURE_LEDGER_V1",
        "allowed_terminal_states": sorted(list(ALLOWED_TERMINAL_STATES)),
        "tracks": {
            "track-s101-clean": {
                "status": "SHIPPED_MERGED",
                "url_or_ref": "Foundation-0/aletheia#92",
                "notes": "Verified clean track",
            }
        },
        "publish_repos": {
            "clean_repo": {
                "status": "SHIPPED_MERGED",
                "url_or_ref": "Foundation-0/aletheia#91",
            }
        },
        "hf_artifacts": {
            "clean_model": {
                "status": "SHIPPED_HF",
                "url_or_ref": "https://huggingface.co/ahrazzle/clean-model",
            }
        },
        "queue_items": {
            "EXP-Q01": {
                "status": "RUNNING",
                "url_or_ref": "PREREG-S106",
                "assigned_workers": "@worker-alpha",
            }
        },
    }


def write_json_file(path: Path, data: Any) -> None:
    """Helper to write formatted JSON."""
    with open(path, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)
        f.write("\n")


def test_positive_clean_state() -> None:
    """Test 1: Positive clean state returns rc=0 and PASS status."""
    print("Test 1: Positive clean state...")
    with tempfile.TemporaryDirectory() as tmpdir:
        exp_dir = Path(tmpdir) / "expedition"
        exp_dir.mkdir()
        (exp_dir / "cartography").mkdir()
        (exp_dir / "publish").mkdir()

        # Create clean track
        (exp_dir / "track-s101-clean").mkdir()
        with open(exp_dir / "track-s101-clean" / "README.md", "w") as f:
            f.write("# Clean Track\n")

        # Create HF release
        hf_dir = Path(tmpdir) / "hf-releases"
        hf_dir.mkdir()
        (hf_dir / "clean_model").mkdir()
        with open(hf_dir / "clean_model" / "model.safetensors", "wb") as f:
            f.write(b"MOCK_SAFETENSORS")

        # Write clean ledger
        ledger_path = exp_dir / "cartography" / "VALUE_CAPTURE_LEDGER.json"
        write_json_file(ledger_path, create_base_mock_ledger())

        rc, report = run_value_capture_audit(
            expedition_dir=exp_dir,
            hf_dirs=[hf_dir],
            ledger_path=ledger_path,
            check_live_git=False,
        )

        if rc != 0:
            raise AssertionError(f"Expected rc=0, got {rc}. Report: {report}")
        if report.get("status") != "PASS":
            raise AssertionError(f"Expected status PASS, got {report.get('status')}")
    print("  -> PASS")


def test_stranded_track() -> None:
    """Test 2: Stranded track returns rc=2 and flags the unlisted track."""
    print("Test 2: Stranded track detection...")
    with tempfile.TemporaryDirectory() as tmpdir:
        exp_dir = Path(tmpdir) / "expedition"
        exp_dir.mkdir()
        (exp_dir / "cartography").mkdir()
        (exp_dir / "publish").mkdir()

        (exp_dir / "track-s101-clean").mkdir()
        # Create unlisted stranded track
        (exp_dir / "track-s999-unlisted").mkdir()

        ledger_path = exp_dir / "cartography" / "VALUE_CAPTURE_LEDGER.json"
        write_json_file(ledger_path, create_base_mock_ledger())

        rc, report = run_value_capture_audit(
            expedition_dir=exp_dir,
            hf_dirs=[],
            ledger_path=ledger_path,
            check_live_git=False,
        )

        if rc != 2:
            raise AssertionError(f"Expected rc=2, got {rc}")
        if report.get("status") != "CS25_STRANDED_VALUE_ALERT":
            raise AssertionError(f"Expected CS25_STRANDED_VALUE_ALERT, got {report.get('status')}")
        stranded = [s["track"] for s in report.get("stranded_tracks", [])]
        if "track-s999-unlisted" not in stranded:
            raise AssertionError(f"track-s999-unlisted not found in stranded_tracks: {stranded}")
    print("  -> PASS")


def test_unpushed_git_repo() -> None:
    """Test 3: Unpushed git repo returns rc=2 and flags the repo."""
    print("Test 3: Unpushed git repo detection...")
    with tempfile.TemporaryDirectory() as tmpdir:
        exp_dir = Path(tmpdir) / "expedition"
        exp_dir.mkdir()
        (exp_dir / "cartography").mkdir()
        publish_dir = exp_dir / "publish"
        publish_dir.mkdir()

        (exp_dir / "track-s101-clean").mkdir()

        # Create real git repo under publish
        repo_dir = publish_dir / "unpushed_repo"
        repo_dir.mkdir()
        subprocess.run(["git", "init", "-q", str(repo_dir)], check=True)
        subprocess.run(["git", "-C", str(repo_dir), "config", "user.name", "Test"], check=True)
        subprocess.run(["git", "-C", str(repo_dir), "config", "user.email", "test@test.local"], check=True)
        with open(repo_dir / "test.txt", "w") as f:
            f.write("content\n")
        subprocess.run(["git", "-C", str(repo_dir), "add", "test.txt"], check=True)
        subprocess.run(["git", "-C", str(repo_dir), "commit", "-q", "-m", "Initial commit"], check=True)

        ledger_path = exp_dir / "cartography" / "VALUE_CAPTURE_LEDGER.json"
        write_json_file(ledger_path, create_base_mock_ledger())

        rc, report = run_value_capture_audit(
            expedition_dir=exp_dir,
            hf_dirs=[],
            ledger_path=ledger_path,
            check_live_git=True,
        )

        if rc != 2:
            raise AssertionError(f"Expected rc=2, got {rc}")
        if report.get("status") != "CS25_STRANDED_VALUE_ALERT":
            raise AssertionError(f"Expected CS25_STRANDED_VALUE_ALERT, got {report.get('status')}")
        unpushed = [u["repo"] for u in report.get("unpushed_publish_repos", [])]
        if "unpushed_repo" not in unpushed:
            raise AssertionError(f"unpushed_repo not in unpushed_publish_repos: {unpushed}")
    print("  -> PASS")


def test_unpublished_hf_safetensors() -> None:
    """Test 4: Unpublished HF safetensors artifact returns rc=2."""
    print("Test 4: Unpublished HF safetensors detection...")
    with tempfile.TemporaryDirectory() as tmpdir:
        exp_dir = Path(tmpdir) / "expedition"
        exp_dir.mkdir()
        (exp_dir / "cartography").mkdir()
        (exp_dir / "publish").mkdir()

        (exp_dir / "track-s101-clean").mkdir()

        hf_dir = Path(tmpdir) / "hf-releases"
        hf_dir.mkdir()
        # Create unlisted artifact with .safetensors
        (hf_dir / "unlisted_weights").mkdir()
        with open(hf_dir / "unlisted_weights" / "model.safetensors", "wb") as f:
            f.write(b"WEIGHTS")

        ledger_path = exp_dir / "cartography" / "VALUE_CAPTURE_LEDGER.json"
        write_json_file(ledger_path, create_base_mock_ledger())

        rc, report = run_value_capture_audit(
            expedition_dir=exp_dir,
            hf_dirs=[hf_dir],
            ledger_path=ledger_path,
            check_live_git=False,
        )

        if rc != 2:
            raise AssertionError(f"Expected rc=2, got {rc}")
        if report.get("status") != "CS25_STRANDED_VALUE_ALERT":
            raise AssertionError(f"Expected CS25_STRANDED_VALUE_ALERT, got {report.get('status')}")
        unpub = [u["artifact"] for u in report.get("unpublished_hf_artifacts", [])]
        if "unlisted_weights" not in unpub:
            raise AssertionError(f"unlisted_weights not in unpublished_hf_artifacts: {unpub}")
    print("  -> PASS")


def test_unpromoted_sop14_candidate() -> None:
    """Test 5: Unpromoted .cu/.rs candidate missing SOP-14 rationale returns rc=2."""
    print("Test 5: Unpromoted SOP-14 candidate detection...")
    with tempfile.TemporaryDirectory() as tmpdir:
        exp_dir = Path(tmpdir) / "expedition"
        exp_dir.mkdir()
        (exp_dir / "cartography").mkdir()
        (exp_dir / "publish").mkdir()

        # Create track with .cu kernel
        track_dir = exp_dir / "track-s200-cuda-kernels"
        track_dir.mkdir()
        with open(track_dir / "sm86_kernel.cu", "w") as f:
            f.write("__global__ void test() {}\n")

        # In ledger, register the track with valid status, but OMIT sop14_standalone_url and sop14_rationale
        ledger_data = create_base_mock_ledger()
        ledger_data["tracks"]["track-s200-cuda-kernels"] = {
            "status": "SHIPPED_MERGED",
            "url_or_ref": "Foundation-0/aletheia#95",
            # Missing sop14_standalone_url and sop14_rationale!
        }

        ledger_path = exp_dir / "cartography" / "VALUE_CAPTURE_LEDGER.json"
        write_json_file(ledger_path, ledger_data)

        rc, report = run_value_capture_audit(
            expedition_dir=exp_dir,
            hf_dirs=[],
            ledger_path=ledger_path,
            check_live_git=False,
        )

        if rc != 2:
            raise AssertionError(f"Expected rc=2, got {rc}")
        if report.get("status") != "CS25_STRANDED_VALUE_ALERT":
            raise AssertionError(f"Expected CS25_STRANDED_VALUE_ALERT, got {report.get('status')}")
        unprom = [u["track"] for u in report.get("unpromoted_sop14_candidates", [])]
        if "track-s200-cuda-kernels" not in unprom:
            raise AssertionError(f"track-s200-cuda-kernels not in unpromoted_sop14_candidates: {unprom}")
    print("  -> PASS")


def test_malformed_ledger() -> None:
    """Test 6: Malformed ledger JSON or invalid schema returns rc=2."""
    print("Test 6: Malformed ledger detection...")
    with tempfile.TemporaryDirectory() as tmpdir:
        exp_dir = Path(tmpdir) / "expedition"
        exp_dir.mkdir()
        (exp_dir / "cartography").mkdir()

        ledger_path = exp_dir / "cartography" / "VALUE_CAPTURE_LEDGER.json"

        # 6a: Corrupted JSON syntax
        with open(ledger_path, "w") as f:
            f.write("{ INVALID_JSON ")

        rc, report = run_value_capture_audit(
            expedition_dir=exp_dir,
            hf_dirs=[],
            ledger_path=ledger_path,
            check_live_git=False,
        )
        if rc != 2:
            raise AssertionError(f"Expected rc=2 on corrupt JSON, got {rc}")
        if report.get("status") != "LEDGER_MALFORMED":
            raise AssertionError(f"Expected LEDGER_MALFORMED, got {report.get('status')}")

        # 6b: Missing allowed_terminal_states
        bad_ledger = {"version": "1.0", "tracks": {}}
        write_json_file(ledger_path, bad_ledger)
        rc, report = run_value_capture_audit(
            expedition_dir=exp_dir,
            hf_dirs=[],
            ledger_path=ledger_path,
            check_live_git=False,
        )
        if rc != 2:
            raise AssertionError(f"Expected rc=2 on missing allowed_terminal_states, got {rc}")
        if report.get("status") != "LEDGER_MALFORMED":
            raise AssertionError(f"Expected LEDGER_MALFORMED, got {report.get('status')}")
    print("  -> PASS")


def test_cli_subprocess_parity() -> None:
    """Test 7: Verify CLI script invocation across Python execution modes."""
    print("Test 7: CLI subprocess execution parity...")
    script_path = Path(__file__).resolve().parent / "aletheia_value_capture_audit.py"

    with tempfile.TemporaryDirectory() as tmpdir:
        exp_dir = Path(tmpdir) / "expedition"
        exp_dir.mkdir()
        (exp_dir / "cartography").mkdir()
        (exp_dir / "publish").mkdir()

        (exp_dir / "track-s101-clean").mkdir()
        ledger_path = exp_dir / "cartography" / "VALUE_CAPTURE_LEDGER.json"
        write_json_file(ledger_path, create_base_mock_ledger())

        # Test across -I -B, -I -O -B, -I -B -W error
        modes = [
            ["-I", "-B"],
            ["-I", "-O", "-B"],
            ["-I", "-B", "-W", "error"],
        ]

        for mode_flags in modes:
            cmd = (
                [sys.executable]
                + mode_flags
                + [
                    str(script_path),
                    "--expedition-dir",
                    str(exp_dir),
                    "--ledger",
                    str(ledger_path),
                    "--hf-releases-dir",
                    "none",
                    "--hf-datasets-dir",
                    "none",
                    "--no-check-live-gh",
                    "--json",
                ]
            )
            res = subprocess.run(cmd, capture_output=True, text=True, check=False)
            if res.returncode != 0:
                raise AssertionError(
                    f"Subprocess failed in mode {mode_flags}: rc={res.returncode}\n{res.stderr}\n{res.stdout}"
                )
            output = json.loads(res.stdout)
            if output.get("status") != "PASS":
                raise AssertionError(f"Expected status PASS, got {output.get('status')} in mode {mode_flags}")

    print("  -> PASS (all 3 execution modes)")


def run_all_tests() -> None:
    """Execute complete test suite."""
    print("=" * 70)
    print("RUNNING CS-25 VALUE-CAPTURE AUDITOR SELF-TEST SUITE")
    print("=" * 70)
    test_positive_clean_state()
    test_stranded_track()
    test_unpushed_git_repo()
    test_unpublished_hf_safetensors()
    test_unpromoted_sop14_candidate()
    test_malformed_ledger()
    test_cli_subprocess_parity()
    print("=" * 70)
    print("ALL 7/7 VALUE-CAPTURE AUDITOR TESTS PASSED.")
    print("=" * 70)


if __name__ == "__main__":
    run_all_tests()
