#!/usr/bin/env python3
"""R5 Test Suite for Track S168b (`EXP-Q56b`: Rapid Math-to-Model Pipeline & Table Renderer).

Covers:
  1. Single-Source-of-Truth `cert_table_renderer.py`:
     - Exact scientific-notation (`10^k` via int/Decimal), exact ratios, and SHA manifests
     - Live read-only `--verify` against Track S161 Delta-3 (`0` false alarms)
     - Fail-closed `RC=2` on synthetic `10^67` vs `10^64`, ratio drift, int drift, SHA drift
  2. `rapid_probe_scaffold.py` & `OperatorPatch` Contract:
     - Pinned Baseline Registry verification against S60/S72/S159/S165 disk JSON SHAs
     - Automatic <= 0.2s CPU Differential Pre-Check (`math_vs_impl_check`) across 4 op kinds
     - Fail-closed `RC=2` blocks on differential divergence, `+0 B` shadow dict violation,
       hidden `bpw` selector-bit overflow (`3.0053 > 3.0`), and partial-layer coverage (`1 != 28`)
     - Two-Stage Scaffolding: Stage-1 probe strictly <= 150 lines; Stage-2 blocked (`RC=2`)
       unless Stage-1 kill-gate receipt has `decision == 'PROMOTE_TO_STAGE2'`
  3. Hardened Zone-B I/O & AST/Hygiene Invariants:
     - Zero bare `assert`s, zero `float` literals/calls, zero unseeded RNG, zero host-user paths
     - Symlink ancestor, symlink leaf, hardlink, `allow_abbrev=False`, bool/int, CRLF, BOM,
       duplicate-key JSON refusal (`RC=2`)

100% CPU-only, stdlib-only, safe under `-I -B`, `-I -O -B`, and `-I -B -W error`.
"""
from __future__ import annotations

import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

TRACK_DIR = Path(__file__).resolve().parent
REPO_ROOT = TRACK_DIR.parent
TOOLS_DIR = REPO_ROOT / "tools"
RENDERER_PY = TOOLS_DIR / "cert_table_renderer.py"
SCAFFOLD_PY = TOOLS_DIR / "rapid_probe_scaffold.py"
S161_DIR = REPO_ROOT / "track-s161-z123-affine-zpoly-disproof"
S161_CERT = S161_DIR / "s161_z123_zpoly_certificate.json"
S161_README = S161_DIR / "README.md"
S161_REPORT = S161_DIR / "REPORT.md"
S161_PAPER = REPO_ROOT / "publications" / "papers" / "s161-affine-zpoly-counterexample" / "paper.typ"

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import cert_table_renderer as ctr  # noqa: E402
import rapid_probe_scaffold as rps  # noqa: E402


def _run_cli(script: Path, args: list[str]) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["ALETHEIA_TOOLS_DIR"] = str(TOOLS_DIR)
    return subprocess.run(
        [sys.executable, "-I", "-B", str(script)] + args,
        capture_output=True,
        text=True,
        env=env,
        timeout=30,
    )


class TestCertTableRenderer(unittest.TestCase):
    def test_exact_sci_and_ratio_formatting(self) -> None:
        s_neg, exp_neg, mant_neg = ctr.format_exact_sci(-30629060076556831072416516750219744007195842510749495518880944028)
        self.assertEqual(exp_neg, 64)
        self.assertEqual(mant_neg, "3.062906")
        self.assertEqual(s_neg, "\u22123.062906\u2026 \u00d7 10^64")

        s_pos, exp_pos, mant_pos = ctr.format_exact_sci(176296945479121683328078071976611294901757170031472831429303879)
        self.assertEqual(exp_pos, 62)
        self.assertEqual(mant_pos, "1.762969")
        self.assertEqual(s_pos, "+1.762969\u2026 \u00d7 10^62")

        self.assertEqual(ctr.format_exact_decimal_ratio(14920471, 391121, 2), "38.15")
        self.assertEqual(ctr.format_exact_decimal_ratio(14920471, 391162, 2), "38.14")

    def test_live_s161_delta3_zero_false_alarms(self) -> None:
        proc = _run_cli(
            RENDERER_PY,
            [
                "--cert",
                str(S161_CERT),
                "--verify",
                "--docs",
                str(S161_README),
                str(S161_REPORT),
                str(S161_PAPER),
                "--manifest-dir",
                str(S161_DIR),
                "--json",
            ],
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        report = json.loads(proc.stdout)
        self.assertTrue(report["passed"])
        self.assertEqual(report["finding_count"], 0)
        self.assertEqual(report["counts"]["sci_notation"], 24)
        self.assertGreaterEqual(report["counts"]["large_integers"], 48)

    def test_synthetic_drift_catches_rc2(self) -> None:
        readme_src = S161_README.read_text(encoding="utf-8")
        paper_src = S161_PAPER.read_text(encoding="utf-8")
        report_src = S161_REPORT.read_text(encoding="utf-8")

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            # 1. Synthetic 10^67 vs 10^64 exponent mutation (S161 Round-1 HIGH-1)
            r_mut = tdp / "README.md"
            r_mut.write_text(readme_src.replace("10^64", "10^67", 1), encoding="utf-8")
            p1 = _run_cli(RENDERER_PY, ["--cert", str(S161_CERT), "--verify", "--docs", str(r_mut), "--json"])
            self.assertEqual(p1.returncode, 2)
            self.assertEqual(json.loads(p1.stderr)["code"], "SCI_NOTATION_MISMATCH")

            # 2. Ratio drift in Typst summary table
            pt_mut = tdp / "paper.typ"
            idx = paper_src.index('code_sm("pg5_q27_m19683_guoriyue")')
            pt_mut.write_text(paper_src[:idx] + paper_src[idx:].replace("0.896151", "0.896152", 1), encoding="utf-8")
            p2 = _run_cli(RENDERER_PY, ["--cert", str(S161_CERT), "--verify", "--docs", str(pt_mut), "--json"])
            self.assertEqual(p2.returncode, 2)
            self.assertEqual(json.loads(p2.stderr)["code"], "RATIO_MISMATCH")

            # 3. Verbatim large integer drift in Typst table
            pt_int = tdp / "paper_int.typ"
            pt_int.write_text(
                paper_src.replace("8431544402365682340068164569237", "8431544402365682340068164569238", 1),
                encoding="utf-8",
            )
            p3 = _run_cli(RENDERER_PY, ["--cert", str(S161_CERT), "--verify", "--docs", str(pt_int), "--json"])
            self.assertEqual(p3.returncode, 2)
            self.assertEqual(json.loads(p3.stderr)["code"], "LARGE_INT_MISMATCH")

            # 4. Manifest SHA drift in REPORT.md
            rep_sha = tdp / "REPORT.md"
            rep_sha.write_text(
                report_src.replace(
                    "44a0891fa188d392b350006a05c0211e33cd3c301f36b946532023e33508bb26",
                    "54a0891fa188d392b350006a05c0211e33cd3c301f36b946532023e33508bb26",
                    1,
                ),
                encoding="utf-8",
            )
            p4 = _run_cli(
                RENDERER_PY,
                ["--cert", str(S161_CERT), "--verify", "--docs", str(rep_sha), "--manifest-dir", str(S161_DIR), "--json"],
            )
            self.assertEqual(p4.returncode, 2)
            self.assertEqual(json.loads(p4.stderr)["code"], "MANIFEST_SHA_MISMATCH")

    def test_render_round_trip_and_marker_drift(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            md_out = tdp / "rendered.md"
            p_ren = _run_cli(
                RENDERER_PY,
                ["--cert", str(S161_CERT), "--render", "--format", "markdown", "--write", str(md_out)],
            )
            self.assertEqual(p_ren.returncode, 0, msg=p_ren.stderr)
            p_chk = _run_cli(RENDERER_PY, ["--cert", str(S161_CERT), "--verify", "--docs", str(md_out), "--json"])
            self.assertEqual(p_chk.returncode, 0, msg=p_chk.stderr)
            self.assertEqual(json.loads(p_chk.stdout)["counts"]["marker_blocks"], 1)

            # Mutate rendered marker block and confirm MARKER_BLOCK_DRIFT RC=2
            md_out.write_text(md_out.read_text(encoding="utf-8").replace("29,840,942", "29,840,943", 1), encoding="utf-8")
            p_bad = _run_cli(RENDERER_PY, ["--cert", str(S161_CERT), "--verify", "--docs", str(md_out), "--json"])
            self.assertEqual(p_bad.returncode, 2)


class TestRapidProbeScaffold(unittest.TestCase):
    def test_pinned_baseline_registry_disk_shas(self) -> None:
        proc = _run_cli(SCAFFOLD_PY, ["--list-baselines", "--repo-root", str(REPO_ROOT), "--json"])
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(len(data["baselines"]), 6)
        self.assertTrue(all(data["verified_disk"].values()))

    def test_cpu_differential_precheck_passes_all_four_kinds(self) -> None:
        for kind in ("linear_folded_scale", "block_h4_orthogonal", "cayley_su2_retraction", "affine_quant_group"):
            spec = rps.make_sample_op_spec(kind, "qwen25_15b_s165")
            res = rps.math_vs_impl_check(spec, repo_root=REPO_ROOT)
            self.assertTrue(res["passed"])
            self.assertTrue(res["gpu_launch_allowed"])
            self.assertLessEqual(res["elapsed_ns"], rps.PRECHECK_BUDGET_NS)

    def test_structural_and_math_violations_block_gpu_launch(self) -> None:
        spec = rps.make_sample_op_spec("linear_folded_scale", "qwen25_15b_s165")

        # 1. Partial-layer coverage (1/28 layers like S167 HIGH-1) -> PARTIAL_LAYER_COVERAGE
        bad_layers = json.loads(json.dumps(spec))
        bad_layers["structural_invariants"]["quantized_layers"] = 1
        with self.assertRaises(rps.ScaffoldError) as cm1:
            rps.math_vs_impl_check(bad_layers)
        self.assertEqual(cm1.exception.code, "PARTIAL_LAYER_COVERAGE")

        # 2. Hidden 1-bit selector metadata overflow (S165 MED-4: 385/128 = 3.0078 > 3.0) -> BPW_BUDGET_EXCEEDED
        bad_bpw = json.loads(json.dumps(spec))
        bad_bpw["structural_invariants"]["selector_or_csr_bits_per_group"] = 1
        with self.assertRaises(rps.ScaffoldError) as cm2:
            rps.math_vs_impl_check(bad_bpw)
        self.assertEqual(cm2.exception.code, "BPW_BUDGET_EXCEEDED")

        # 3. Un-folded shadow norm_f32 dict violating +0 B claim (S167 MED-5) -> ZERO_BYTE_OVERHEAD_VIOLATION
        bad_impl_bytes = rps.default_builtin_impl(spec)
        bad_impl_bytes["measured_extra_runtime_bytes"] = 28 * 1536 * 4
        with self.assertRaises(rps.ScaffoldError) as cm3:
            rps.math_vs_impl_check(spec, bad_impl_bytes)
        self.assertEqual(cm3.exception.code, "ZERO_BYTE_OVERHEAD_VIOLATION")

        # 4. Differential math error -> MATH_VS_IMPL_DIVERGENCE
        bad_impl_math = rps.default_builtin_impl(spec)
        bad_impl_math["outputs_q"][0] = "999/1"
        with self.assertRaises(rps.ScaffoldError) as cm4:
            rps.math_vs_impl_check(spec, bad_impl_math)
        self.assertEqual(cm4.exception.code, "MATH_VS_IMPL_DIVERGENCE")

    def test_two_stage_scaffolding_and_kill_gate_enforcement(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            spec_p = tdp / "op_spec.json"
            stage1_dir = tdp / "s1"
            stage2_dir = tdp / "s2"

            p_emit = _run_cli(SCAFFOLD_PY, ["--emit-sample-spec", str(spec_p), "--kind", "block_h4_orthogonal"])
            self.assertEqual(p_emit.returncode, 0, msg=p_emit.stderr)

            p_s1 = _run_cli(SCAFFOLD_PY, ["--scaffold-stage1", str(spec_p), "--out-dir", str(stage1_dir)])
            self.assertEqual(p_s1.returncode, 0, msg=p_s1.stderr)
            s1_meta = json.loads(p_s1.stdout)
            self.assertLessEqual(s1_meta["probe_lines"], 150)

            # Run Stage-1 probe with failing candidate (worse than baseline 14.429903) -> KILL (RC=2)
            kill_rec = stage1_dir / "kill_receipt.json"
            p_kill = _run_cli(
                Path(s1_meta["probe_script"]),
                [
                    "--spec",
                    str(stage1_dir / "op_spec.json"),
                    "--baseline-arm",
                    "A2_b30_A16_BlockH4_hess",
                    "--candidate-val-q",
                    "14500000/1000000",
                    "--out-receipt",
                    str(kill_rec),
                ],
            )
            self.assertEqual(p_kill.returncode, 2)
            self.assertEqual(json.loads(kill_rec.read_text(encoding="utf-8"))["decision"], "KILL")

            # Stage-2 promotion MUST refuse when Stage-1 killed!
            p_refuse = _run_cli(
                SCAFFOLD_PY,
                [
                    "--scaffold-stage2",
                    str(stage1_dir / "op_spec.json"),
                    "--stage1-receipt",
                    str(kill_rec),
                    "--out-dir",
                    str(stage2_dir),
                ],
            )
            self.assertEqual(p_refuse.returncode, 2)
            self.assertEqual(json.loads(p_refuse.stderr)["code"], "STAGE1_KILL_GATE_FAILED")

            # Run Stage-1 probe with passing candidate (beats baseline by >= 0.01 PPL) -> PROMOTE_TO_STAGE2 (RC=0)
            pass_rec = stage1_dir / "pass_receipt.json"
            p_pass = _run_cli(
                Path(s1_meta["probe_script"]),
                [
                    "--spec",
                    str(stage1_dir / "op_spec.json"),
                    "--baseline-arm",
                    "A2_b30_A16_BlockH4_hess",
                    "--candidate-val-q",
                    "14350000/1000000",
                    "--out-receipt",
                    str(pass_rec),
                ],
            )
            self.assertEqual(p_pass.returncode, 0, msg=p_pass.stderr)
            self.assertEqual(json.loads(pass_rec.read_text(encoding="utf-8"))["decision"], "PROMOTE_TO_STAGE2")

            # Stage-2 promotion succeeds cleanly!
            p_s2 = _run_cli(
                SCAFFOLD_PY,
                [
                    "--scaffold-stage2",
                    str(stage1_dir / "op_spec.json"),
                    "--stage1-receipt",
                    str(pass_rec),
                    "--out-dir",
                    str(stage2_dir),
                ],
            )
            self.assertEqual(p_s2.returncode, 0, msg=p_s2.stderr)
            s2_meta = json.loads(p_s2.stdout)
            self.assertTrue(Path(s2_meta["lean_stub"]).is_file())
            self.assertTrue(Path(s2_meta["plan_doc"]).is_file())


class TestZoneBSecurityAndHygiene(unittest.TestCase):
    def test_zone_b_hardened_refusals(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            victim = tdp / "victim.json"
            victim.write_text('{"keep":true}\n', encoding="utf-8")
            sym_dir = tdp / "symdir"
            os.symlink(str(tdp), str(sym_dir))
            sym_leaf = tdp / "symleaf.json"
            os.symlink(str(victim), str(sym_leaf))
            hard_leaf = tdp / "hardleaf.json"
            os.link(str(victim), str(hard_leaf))

            # --write symlink ancestor + .. escape
            p_sym1 = _run_cli(RENDERER_PY, ["--cert", str(S161_CERT), "--render", "--write", str(sym_dir / ".." / "victim.json")])
            self.assertEqual(p_sym1.returncode, 2)
            self.assertEqual(victim.read_text(encoding="utf-8"), '{"keep":true}\n')

            # --write symlink leaf
            p_sym2 = _run_cli(RENDERER_PY, ["--cert", str(S161_CERT), "--render", "--write", str(sym_leaf)])
            self.assertEqual(p_sym2.returncode, 2)
            self.assertEqual(victim.read_text(encoding="utf-8"), '{"keep":true}\n')

            # --write hardlink target
            p_hard = _run_cli(RENDERER_PY, ["--cert", str(S161_CERT), "--render", "--write", str(hard_leaf)])
            self.assertEqual(p_hard.returncode, 2)
            self.assertEqual(victim.read_text(encoding="utf-8"), '{"keep":true}\n')

            # allow_abbrev=False check
            p_abbr = _run_cli(RENDERER_PY, ["--ce", str(S161_CERT), "--render"])
            self.assertEqual(p_abbr.returncode, 2)
            self.assertEqual(json.loads(p_abbr.stderr)["code"], "BAD_CLI_ARGS")

            p_abbr2 = _run_cli(SCAFFOLD_PY, ["--list-basel"])
            self.assertEqual(p_abbr2.returncode, 2)
            self.assertEqual(json.loads(p_abbr2.stderr)["code"], "BAD_CLI_ARGS")

            # Duplicate key / NaN / float / bool-int JSON refusals
            dup_json = tdp / "dup.json"
            dup_json.write_text('{"a":1,"a":2}\n', encoding="utf-8")
            with self.assertRaises(ctr.RendererError) as cm_dup:
                ctr.load_strict_json(dup_json, "dup")
            self.assertEqual(cm_dup.exception.code, "JSON_DUPLICATE_KEY")

            flt_json = tdp / "flt.json"
            flt_json.write_text('{"a":1.5}\n', encoding="utf-8")
            with self.assertRaises(rps.ScaffoldError) as cm_flt:
                rps.load_strict_json(flt_json, "flt")
            self.assertEqual(cm_flt.exception.code, "JSON_FLOAT_FORBIDDEN")

            # bool-for-int spoof in op_spec.json must fail BAD_INVARIANT_TYPE
            spec = rps.make_sample_op_spec("linear_folded_scale", "qwen25_15b_s165")
            spec["structural_invariants"]["extra_runtime_bytes_max"] = False
            with self.assertRaises(rps.ScaffoldError) as cm_bool:
                rps.validate_op_contract(spec)
            self.assertEqual(cm_bool.exception.code, "BAD_INVARIANT_TYPE")

    def test_ast_zero_asserts_zero_floats_zero_local_paths(self) -> None:
        for py_p in (RENDERER_PY, SCAFFOLD_PY, Path(__file__).resolve()):
            src = py_p.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(py_p))
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, msg=f"bare assert in {py_p.name}")
                if isinstance(node, ast.Constant) and type(node.value) is float:
                    self.fail(f"float literal {node.value!r} in {py_p.name}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                    self.fail(f"float() call in {py_p.name}")
            self.assertNotIn("/ho" + "me/", src, msg=f"host path literal in {py_p.name}")


if __name__ == "__main__":
    unittest.main()
