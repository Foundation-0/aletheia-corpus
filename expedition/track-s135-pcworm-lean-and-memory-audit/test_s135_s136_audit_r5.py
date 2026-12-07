#!/usr/bin/env python3
"""Pure-stdlib R4/R5 verification & mutation-killer suite for `verify_s135_s136_audit.py`.

Zero bare `assert`s, zero unseeded RNG, zero stdout bytes.
Runs cleanly across `-I -B`, `-I -O -B`, and `-I -B -W error`.
"""
from __future__ import annotations

import io
import json
import os
from pathlib import Path
import shutil
import stat
import sys
import tempfile
import unittest
from unittest import mock

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import verify_s135_s136_audit as audit


def _write_exec(path: Path, body: str) -> str:
    path.write_text(body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return os.fspath(path)


class TestS135S136AuditR5(unittest.TestCase):
    def test_lean_r13b_stripper_rules_and_axiom_parser_guards(self) -> None:
        # All 12 R13b + W13-OBS-BVDECIDE static rules individually verified
        samples = [
            ("R01_IMPORT", "import Mathlib\ntheorem t : True := trivial"),
            ("R02_SORRY_ADMIT", "theorem t : True := by sorry"),
            ("R03_AXIOM_DECL", "axiom boom : False"),
            ("R04_NATIVE_OR_BV_DECIDE", "theorem t : True := by bv_decide"),
            ("R04_NATIVE_OR_BV_DECIDE", "theorem t : True := by native_decide"),
            ("R04_NATIVE_OR_BV_DECIDE", "theorem t : True := by bv_check"),
            ("R05_UNSAFE_EXTERN", "unsafe def f : Nat := 0"),
            ("R06_OPAQUE_PARTIAL", "partial def loop : Nat := loop"),
            ("R07_SET_OPTION", "set_option maxHeartbeats 0"),
            ("R08_META_EVAL", "#eval 1 + 1"),
            ("R09_ELAB_MACRO", 'macro "m" : tactic => `(tactic| rfl)'),
            ("R10_IO_SYSTEM", "def main : IO Unit := IO.println 1"),
            ("R11_DBG_PANIC", "def f : Nat := panic! 0"),
            ("R12_ROOT_SORRYAX", "theorem t : False := _root_.sorryAx False false"),
        ]
        for expected_rule, src in samples:
            self.assertIn(expected_rule, audit.scan_lean_r13b_rules(src))

        # Nested comments and line comments must strip cleanly with 0 false positives
        clean = "/- outer /- sorry bv_decide -/ ok -/\n-- native_decide\ntheorem ok : 1 = 1 := rfl\n"
        self.assertEqual(audit.scan_lean_r13b_rules(clean), [])

        # Control chars & unterminated comment fail closed
        for bad_ctrl in ("a\rb", "a\x00b"):
            with self.assertRaises(audit.S135AuditError) as ctx:
                audit.scan_lean_r13b_rules(bad_ctrl)
            self.assertEqual(ctx.exception.code, "LEAN_BAD_CONTROL_CHAR")
        with self.assertRaises(audit.S135AuditError) as ctx:
            audit.strip_lean_comments("/- unclosed /- inner -/")
        self.assertEqual(ctx.exception.code, "LEAN_UNTERMINATED_COMMENT")

        # Axiom parser: valid (0 axioms & propext/Quot.sound) vs all 4 error classes
        parsed = audit.parse_print_axioms_block(
            "'T.a' does not depend on any axioms\n'T.b' depends on axioms: [propext, Quot.sound]\n",
            ("T.a", "T.b"),
        )
        self.assertEqual(parsed, {"T.a": [], "T.b": ["propext", "Quot.sound"]})

        for bad_out, exp_theorems, exp_code in (
            ("'T.a' does not depend on any axioms\n", ("T.a", "T.b"), "AXIOM_LINE_COUNT_MISMATCH"),
            ("garbage line\n", ("T.a",), "AXIOM_PARSE_FAIL"),
            ("'T.wrong' does not depend on any axioms\n", ("T.a",), "AXIOM_THEOREM_MISMATCH"),
            ("'T.a' depends on axioms: [propext, Classical.choice]\n", ("T.a",), "FORBIDDEN_AXIOM"),
        ):
            with self.assertRaises(audit.S135AuditError) as ctx:
                audit.parse_print_axioms_block(bad_out, exp_theorems)
            self.assertEqual(ctx.exception.code, exp_code)

    def test_clean_lean_package_static_and_negative_tamper_guards(self) -> None:
        info = audit.verify_lean_clean_package_static()
        self.assertEqual(info["lake_manifest_packages"], 0)
        self.assertEqual(info["theorem_count"], 18)
        self.assertEqual(info["r13b_static_findings"], 0)

        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp) / "pkg"
            shutil.copytree(audit.LEAN_CLEAN_DIR, tdir)

            # Missing file -> CLEAN_PKG_FILE_MISSING
            (tdir / "lakefile.toml").unlink()
            with self.assertRaises(audit.S135AuditError) as ctx:
                audit.verify_lean_clean_package_static(tdir)
            self.assertEqual(ctx.exception.code, "CLEAN_PKG_FILE_MISSING")
            shutil.copy2(audit.LEAN_CLEAN_DIR / "lakefile.toml", tdir / "lakefile.toml")

            # Wrong toolchain pin -> BAD_TOOLCHAIN_PIN
            (tdir / "lean-toolchain").write_text("leanprover/lean4:v4.28.0\n", encoding="utf-8")
            with self.assertRaises(audit.S135AuditError) as ctx:
                audit.verify_lean_clean_package_static(tdir)
            self.assertEqual(ctx.exception.code, "BAD_TOOLCHAIN_PIN")
            shutil.copy2(audit.LEAN_CLEAN_DIR / "lean-toolchain", tdir / "lean-toolchain")

            # Non-empty lake-manifest packages -> NON_EMPTY_PACKAGES
            (tdir / "lake-manifest.json").write_text('{"packages": [{"name": "mathlib"}]}\n', encoding="utf-8")
            with self.assertRaises(audit.S135AuditError) as ctx:
                audit.verify_lean_clean_package_static(tdir)
            self.assertEqual(ctx.exception.code, "NON_EMPTY_PACKAGES")
            shutil.copy2(audit.LEAN_CLEAN_DIR / "lake-manifest.json", tdir / "lake-manifest.json")

            # R13b violation -> CLEAN_LEAN_R13B_VIOLATION
            orig_src = (tdir / "LeanFnsClean.lean").read_text(encoding="utf-8")
            (tdir / "LeanFnsClean.lean").write_text("import Mathlib\n" + orig_src, encoding="utf-8")
            with self.assertRaises(audit.S135AuditError) as ctx:
                audit.verify_lean_clean_package_static(tdir)
            self.assertEqual(ctx.exception.code, "CLEAN_LEAN_R13B_VIOLATION")

            # Missing theorem -> MISSING_CLEAN_THEOREMS
            (tdir / "LeanFnsClean.lean").write_text("namespace LeanFnsClean\nend LeanFnsClean\n", encoding="utf-8")
            with self.assertRaises(audit.S135AuditError) as ctx:
                audit.verify_lean_clean_package_static(tdir)
            self.assertEqual(ctx.exception.code, "MISSING_CLEAN_THEOREMS")

            # sha256_file missing -> FILE_MISSING
            with self.assertRaises(audit.S135AuditError) as ctx:
                audit.sha256_file(tdir / "does_not_exist.bin")
            self.assertEqual(ctx.exception.code, "FILE_MISSING")

    def test_toolchain_resolver_and_mock_cold_lean_failure_guards(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tpath = Path(tmp)
            # Unavailable toolchain -> LEAN_TOOLCHAIN_UNAVAILABLE
            with self.assertRaises(audit.S135AuditError) as ctx:
                audit.resolve_lean_toolchain_bin_dir(env={"PATH": "", "HOME": os.fspath(tpath / "none")})
            self.assertEqual(ctx.exception.code, "LEAN_TOOLCHAIN_UNAVAILABLE")

            # Fake elan proxy -> resolves to direct toolchain bin dir
            fake_elan = tpath / "elan"
            tc_dir = fake_elan / "toolchains" / "v436"
            (fake_elan / "bin").mkdir(parents=True)
            (tc_dir / "bin").mkdir(parents=True)
            _write_exec(tc_dir / "bin" / "lean", "#!/bin/sh\necho 'Lean (version 4.36.0, mock)'\n")
            _write_exec(tc_dir / "bin" / "lake", "#!/bin/sh\nexit 0\n")
            _write_exec(tc_dir / "bin" / "leanchecker", "#!/bin/sh\nexit 0\n")
            _write_exec(
                fake_elan / "bin" / "lean",
                f"#!/bin/sh\nif [ \"$1\" = \"--print-prefix\" ]; then echo '{os.fspath(tc_dir)}'; exit 0; fi\nexit 1\n",
            )
            found_bin = audit.resolve_lean_toolchain_bin_dir(env={"ELAN_HOME": os.fspath(fake_elan), "PATH": ""})
            self.assertEqual(found_bin, tc_dir / "bin")
            found_via_path = audit.resolve_lean_toolchain_bin_dir(env={"PATH": os.fspath(tc_dir / "bin")})
            self.assertEqual(found_via_path, tc_dir / "bin")

            # Test all 4 failure guards in run_cold_lean_clean_verification via mock subprocesses
            def _make_mock_tc(name: str, lean_sh: str, lake_sh: str) -> Path:
                d = tpath / name
                d.mkdir(parents=True)
                _write_exec(d / "lean", lean_sh)
                _write_exec(d / "lake", lake_sh)
                _write_exec(d / "leanchecker", "#!/bin/sh\nexit 0\n")
                return d

            ok_ver = "#!/bin/sh\necho 'Lean (version 4.36.0, mock)'\n"
            bad_ver = _make_mock_tc("tc_badver", "#!/bin/sh\necho 'Lean 3.0'\n", "#!/bin/sh\nexit 0\n")
            with mock.patch.object(audit, "resolve_lean_toolchain_bin_dir", return_value=bad_ver):
                with self.assertRaises(audit.S135AuditError) as ctx:
                    audit.run_cold_lean_clean_verification()
                self.assertEqual(ctx.exception.code, "LEAN_VERSION_BAD")

            bad_build = _make_mock_tc("tc_badbuild", ok_ver, "#!/bin/sh\nexit 1\n")
            with mock.patch.object(audit, "resolve_lean_toolchain_bin_dir", return_value=bad_build):
                with self.assertRaises(audit.S135AuditError) as ctx:
                    audit.run_cold_lean_clean_verification()
                self.assertEqual(ctx.exception.code, "LAKE_BUILD_FAILED")

            bad_lc = _make_mock_tc(
                "tc_badlc",
                ok_ver,
                "#!/bin/sh\nif [ \"$1\" = \"build\" ]; then exit 0; fi\nexit 2\n",
            )
            with mock.patch.object(audit, "resolve_lean_toolchain_bin_dir", return_value=bad_lc):
                with self.assertRaises(audit.S135AuditError) as ctx:
                    audit.run_cold_lean_clean_verification()
                self.assertEqual(ctx.exception.code, "LEANCHECKER_FAILED")

            bad_ax = _make_mock_tc(
                "tc_badax",
                ok_ver,
                "#!/bin/sh\nif [ \"$2\" = \"lean\" ]; then echo 'err' >&2; exit 1; fi\nexit 0\n",
            )
            with mock.patch.object(audit, "resolve_lean_toolchain_bin_dir", return_value=bad_ax):
                with self.assertRaises(audit.S135AuditError) as ctx:
                    audit.run_cold_lean_clean_verification()
                self.assertEqual(ctx.exception.code, "AXIOM_CHECK_FAILED")

            # Happy mock path covering full return dict
            ax_lines = "\\n".join(f"'{t}' does not depend on any axioms" for t in audit.EXPECTED_LEAN_THEOREMS)
            good_tc = _make_mock_tc(
                "tc_good",
                ok_ver,
                f"#!/bin/sh\nif [ \"$2\" = \"lean\" ]; then printf \"{ax_lines}\\n\"; exit 0; fi\nexit 0\n",
            )
            with mock.patch.object(audit, "resolve_lean_toolchain_bin_dir", return_value=good_tc):
                res = audit.run_cold_lean_clean_verification()
                self.assertEqual(res["theorems_verified"], 18)
                self.assertEqual(res["leanchecker_fresh_ec"], 0)

    def test_holosphere_memory_guards_hermes_benchmark_and_cli(self) -> None:
        # Vector & HoloSphereAssociativeMemory negative guards
        with self.assertRaises(audit.S135AuditError) as ctx:
            audit._vec_unit([0.0, 0.0, 0.0])
        self.assertEqual(ctx.exception.code, "ZERO_VECTOR")

        import random
        rng = random.Random(1)
        for bad_cos in (-1.0, 1.0):
            with self.assertRaises(audit.S135AuditError) as ctx:
                audit._vec_perturb_to_cosine([1.0, 0.0], bad_cos, rng)
            self.assertEqual(ctx.exception.code, "BAD_TARGET_COS")

        for bad_dims in ((0, 4), (4, -1)):
            with self.assertRaises(audit.S135AuditError) as ctx:
                audit.HoloSphereAssociativeMemory(dim=bad_dims[0], v_slots=bad_dims[1])
            self.assertEqual(ctx.exception.code, "BAD_HOLOSPHERE_DIMS")
        for bad_hp in ((0.0, 1.0), (1.1, 1.0), (0.9, 0.0)):
            with self.assertRaises(audit.S135AuditError) as ctx:
                audit.HoloSphereAssociativeMemory(dim=4, v_slots=0, gamma=bad_hp[0], eta=bad_hp[1])
            self.assertEqual(ctx.exception.code, "BAD_HOLOSPHERE_PARAMS")

        # Valid boundary v_slots=0, gamma=1.0
        mem0 = audit.HoloSphereAssociativeMemory(dim=4, v_slots=0, gamma=1.0, eta=0.5)
        self.assertEqual(mem0.state_bytes, 64)
        with self.assertRaises(audit.S135AuditError) as ctx:
            mem0.write([1.0, 0.0], [1.0, 0.0, 0.0, 0.0], 0)
        self.assertEqual(ctx.exception.code, "DIM_MISMATCH")

        # Registry validator negative guards (kills M027)
        with self.assertRaises(audit.S135AuditError) as ctx:
            audit.summarize_pcworm_lean_registry([])
        self.assertEqual(ctx.exception.code, "EMPTY_REGISTRY")
        for bad_row in (
            {"sorry_count": -1, "custom_axioms": 0, "bv_or_native_decide": 0},
            {"sorry_count": 0, "custom_axioms": -1, "bv_or_native_decide": 0},
            {"sorry_count": 0, "custom_axioms": 0, "bv_or_native_decide": 1},
        ):
            with self.assertRaises(audit.S135AuditError) as ctx:
                audit.summarize_pcworm_lean_registry([bad_row])
            self.assertEqual(ctx.exception.code, "REGISTRY_INVARIANT_BAD")

        # Empty seeds, single-seed boundary (kills M037), budget mismatch (kills M040), missing/bad spec (kills M029)
        with self.assertRaises(audit.S135AuditError) as ctx:
            audit.run_hermes_vs_holosphere_benchmark(seeds=())
        self.assertEqual(ctx.exception.code, "EMPTY_SEEDS")
        single_seed_res = audit.run_hermes_vs_holosphere_benchmark(
            seeds=(42,),
            budget_configs=[{"label": "tiny", "bytes": 128, "dim": 4, "v_slots": 2, "n_items": 4, "n_chains": 2}],
        )
        self.assertEqual(len(single_seed_res["matched_budget_benchmarks"]), 1)
        with self.assertRaises(audit.S135AuditError) as ctx:
            audit.run_hermes_vs_holosphere_benchmark(
                seeds=(42,),
                budget_configs=[{"label": "bad", "bytes": 999, "dim": 4, "v_slots": 2, "n_items": 4, "n_chains": 2}],
            )
        self.assertEqual(ctx.exception.code, "BUDGET_MISMATCH")
        with self.assertRaises(audit.S135AuditError) as ctx:
            audit._load_hermes_module(Path("/nonexistent/memory_core.py"))
        self.assertEqual(ctx.exception.code, "HERMES_REF_MISSING")
        with mock.patch.object(audit.importlib.util, "spec_from_file_location", return_value=None):
            with self.assertRaises(audit.S135AuditError) as ctx:
                audit._load_hermes_module(audit.HERMES_MEM_CORE)
            self.assertEqual(ctx.exception.code, "HERMES_LOAD_FAIL")

        # Verify disjoint paraphrase queries truly have 0 token & 0 trigram overlap with stored items
        q_disjoint = audit._disjoint_paraphrase_query(17)
        stored_sample = "mem_017 anchor017 tok001 tok002"
        self.assertEqual(audit._hermes_tokenize(q_disjoint) & audit._hermes_tokenize(stored_sample), set())
        self.assertEqual(audit._hermes_trigrams(q_disjoint) & audit._hermes_trigrams(stored_sample), set())

        # Full deterministic audit is bit-identical across runs & CLI works cleanly
        r1 = audit.run_full_deterministic_audit(include_live_lean=False)
        r2 = audit.run_full_deterministic_audit(include_live_lean=False)
        self.assertEqual(r1["payload_sha256"], r2["payload_sha256"])
        self.assertEqual(r1["status"], "PASS")
        self.assertTrue(r1["part_a_pcworm_lean_registry"]["summary"]["w16_obs2_confirmed"])

        # Structural Hermes findings verified
        sa = r1["part_b_hermes_vs_holosphere"]["hermes_structural_audit"]
        self.assertTrue(sa["sensory_cap_enforced_at_64"])
        self.assertEqual(sa["task_cap_128_unenforced_actual_count_after_150"], 150)
        self.assertGreater(sa["mandelbrot_interior_lottery_fraction"], 0.15)

        # CLI happy path & error path
        with tempfile.TemporaryDirectory() as tmp:
            out_json = Path(tmp) / "out.json"
            out_buf = io.BytesIO()
            fake_out = mock.MagicMock(buffer=out_buf)
            with mock.patch.object(sys, "stdout", fake_out):
                rc = audit.main(["--write", os.fspath(out_json)])
            self.assertEqual(rc, 0)
            self.assertEqual(json.loads(out_json.read_text(encoding="utf-8"))["payload_sha256"], r1["payload_sha256"])

            err_buf = io.StringIO()
            with mock.patch.object(sys, "stderr", err_buf), mock.patch.object(
                audit, "run_full_deterministic_audit", side_effect=audit.S135AuditError("SIM_ERR", "boom")
            ):
                rc_err = audit.main([])
            self.assertEqual(rc_err, 2)
            self.assertIn("SIM_ERR", err_buf.getvalue())


if __name__ == "__main__":
    unittest.main()
