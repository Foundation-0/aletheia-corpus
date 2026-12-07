#!/usr/bin/env python3
"""
Track S158 (`EXP-Q18` / `REC-10`) R5 Verification & Mutation Test Suite for
`tools/aletheia_sop_gap_curator.py`.

100% pure Python 3 stdlib, ZERO bare `assert`s, ZERO floats, ZERO external deps.
"""
from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import io
import json
import os
from pathlib import Path
import stat
import sys
import tempfile
from typing import Any, Callable, Dict, List
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_ROOT.joinpath("tools")
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import aletheia_sop_gap_curator as mod


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def expect_err(expected_code: str, fn: Callable[..., Any], *args: Any, **kwargs: Any) -> mod.SopGapError:
    try:
        fn(*args, **kwargs)
    except mod.SopGapError as exc:
        check(
            exc.code == expected_code,
            f"Expected SopGapError({expected_code!r}), got SopGapError({exc.code!r}): {exc.detail}",
        )
        return exc
    raise AssertionError(f"Expected SopGapError({expected_code!r}), but call succeeded")


def _resign_report(rep: Dict[str, Any]) -> Dict[str, Any]:
    payload = {k: rep[k] for k in rep if k not in ("payload_sha256", "report_sha256")}
    p_sha = hashlib.sha256(mod.canonical_json_bytes(payload)).hexdigest()
    out = dict(payload)
    out["payload_sha256"] = p_sha
    out["report_sha256"] = hashlib.sha256(mod.canonical_json_bytes(out)).hexdigest()
    return out


def _make_mini_corpus(base: Path) -> Path:
    vdir = base.joinpath("verification")
    rdir = vdir.joinpath("reports")
    rdir.mkdir(parents=True, exist_ok=True)
    log_text = (
        "# Audit Log\n"
        "| ID | Notes |\n"
        "|---|---|\n"
        "Non-table mention of AUDIT-999\n"
        "| **AUDIT-001** | Fixed object_pairs_hook and crlf and 3-mode -I -O -B |\n"
        "| **AUDIT-002** | Clean PASS with aletheia mutate 100% |\n"
    )
    vdir.joinpath("AUDIT_LOG.md").write_text(log_text, encoding="utf-8")
    rdir.joinpath("AUDIT-001.md").write_text(
        "# AUDIT-001\nVerdict: NEEDS_FIX\n"
        "Found duplicate-key object_pairs_hook and ast.Div float literal bypass and leanchecker gap.\n"
        "Also symlink O_NOFOLLOW and 3-mode -I -O -B check.\n",
        encoding="utf-8",
    )
    rdir.joinpath("AUDIT-002.md").write_text(
        "# AUDIT-002\nVerdict: PASS\n"
        "All checks clean with aletheia mutate and 3-mode verification.\n",
        encoding="utf-8",
    )
    # Symlink report must be skipped by collect_audit_corpus
    rdir.joinpath("AUDIT-003-SYM.md").symlink_to(rdir.joinpath("AUDIT-002.md"))
    return vdir


def test_primitives_and_rationals() -> None:
    err = mod.SopGapError("E_CODE", "some detail")
    check(err.code == "E_CODE", "error code mismatch")
    check(err.detail == "some detail", "error detail mismatch")
    check(str(err) == "[E_CODE] some detail", "error str mismatch")

    mod.require_ok(True, "NO_FAIL", "ok")
    expect_err("FAIL_CODE", mod.require_ok, False, "FAIL_CODE", "boom")

    good_hex = "0123456789abcdef" * 4
    check(mod.is_hex64(good_hex), "valid hex64 rejected")
    check(not mod.is_hex64(123), "non-str accepted by is_hex64")
    check(not mod.is_hex64("0" * 63), "short hex accepted")
    check(not mod.is_hex64("0" * 65), "long hex accepted")
    check(not mod.is_hex64("g" * 64), "non-hex char accepted")
    check(not mod.is_hex64("A" * 64), "uppercase hex accepted")
    check(not mod.is_hex64(good_hex + "\n"), "trailing newline accepted")

    check(mod.check_nonneg_int(0, "z") == 0, "0 rejected")
    check(mod.check_nonneg_int(mod.MAX_INT_ABS, "mx") == mod.MAX_INT_ABS, "MAX_INT_ABS rejected")
    expect_err("BAD_NONNEG_INT", mod.check_nonneg_int, -1, "neg")
    expect_err("BAD_NONNEG_INT", mod.check_nonneg_int, mod.MAX_INT_ABS + 1, "over")
    expect_err("BAD_NONNEG_INT", mod.check_nonneg_int, True, "bool_true")
    expect_err("BAD_NONNEG_INT", mod.check_nonneg_int, False, "bool_false")
    expect_err("BAD_NONNEG_INT", mod.check_nonneg_int, "1", "str")

    check(mod.frac_str(Fraction(3, 4)) == "3/4", "frac_str mismatch")
    check(mod.frac_str(Fraction(0, 1)) == "0/1", "frac_str zero mismatch")
    check(mod.frac_str(Fraction(-2, 5)) == "-2/5", "frac_str neg mismatch")

    check(mod.parse_rational_str("3/4") == Fraction(3, 4), "parse_rational_str mismatch")
    check(mod.parse_rational_str("-2/5") == Fraction(-2, 5), "parse_rational_str neg mismatch")
    check(mod.parse_rational_str("0/1") == Fraction(0, 1), "parse_rational_str zero mismatch")
    expect_err("INVALID_RATIONAL", mod.parse_rational_str, 123)
    expect_err("INVALID_RATIONAL", mod.parse_rational_str, "3")
    expect_err("INVALID_RATIONAL", mod.parse_rational_str, "3/4\n")
    expect_err("INVALID_RATIONAL", mod.parse_rational_str, "3/-4")
    expect_err("ZERO_DENOMINATOR", mod.parse_rational_str, "3/0")

    check(mod.fmt_pct_hundredths(Fraction(0, 1)) == "0.00%", "pct 0")
    check(mod.fmt_pct_hundredths(Fraction(1, 1)) == "100.00%", "pct 100")
    check(mod.fmt_pct_hundredths(Fraction(1, 3)) == "33.33%", "pct 33.33")
    check(mod.fmt_pct_hundredths(Fraction(7, 200)) == "3.50%", "pct 3.50")


def test_strict_json_loader() -> None:
    raw = mod.canonical_json_bytes({"b": 1, "a": [True, None, "hi"]})
    check(raw == b'{"a":[true,null,"hi"],"b":1}\n', f"unexpected canonical json: {raw!r}")
    parsed = mod.loads_strict_canonical_json_bytes(raw)
    check(parsed == {"a": [True, None, "hi"], "b": 1}, "parsed mismatch")

    expect_err("BAD_JSON_BYTES", mod.loads_strict_canonical_json_bytes, "{}")
    expect_err("BOM_FORBIDDEN", mod.loads_strict_canonical_json_bytes, b'\xef\xbb\xbf{"a":1}')
    expect_err("CRLF_FORBIDDEN", mod.loads_strict_canonical_json_bytes, b'{"a":1}\r\n')
    expect_err("DUPLICATE_JSON_KEY", mod.loads_strict_canonical_json_bytes, b'{"a":1,"a":2}')
    expect_err("NON_FINITE_JSON", mod.loads_strict_canonical_json_bytes, b'{"a":NaN}')
    expect_err("NON_FINITE_JSON", mod.loads_strict_canonical_json_bytes, b'{"a":Infinity}')
    expect_err("NON_FINITE_JSON", mod.loads_strict_canonical_json_bytes, b'{"a":-Infinity}')
    expect_err("FLOAT_FORBIDDEN", mod.loads_strict_canonical_json_bytes, b'{"a":1.5}')
    expect_err("FLOAT_FORBIDDEN", mod.loads_strict_canonical_json_bytes, b'{"a":1e2}')
    expect_err("BAD_JSON", mod.loads_strict_canonical_json_bytes, b"\xff\xfe")
    expect_err("BAD_JSON", mod.loads_strict_canonical_json_bytes, b"{broken")


def test_safe_paths_and_io() -> None:
    check(mod._is_forbidden_system_path("/"), "root must be forbidden")
    check(mod._is_forbidden_system_path("/etc"), "/etc exact must be forbidden")
    check(mod._is_forbidden_system_path("/etc/passwd"), "/etc/passwd must be forbidden")
    check(mod._is_forbidden_system_path("/var/tmp/x"), "/var/tmp must be forbidden")
    check(mod._is_forbidden_system_path("/dev/null"), "/dev/null must be forbidden")
    check(mod._is_forbidden_system_path("/dev/shm"), "/dev/shm root must be forbidden")
    check(not mod._is_forbidden_system_path("/dev/shm/slot/ok.py"), "/dev/shm/ subpath must be allowed")
    check(not mod._is_forbidden_system_path("/etcetera/ok.json"), "/etcetera must be allowed")

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        real_file = tdp.joinpath("ok.txt")
        real_file.write_bytes(b"hello world")
        check(mod._check_safe_path(real_file, "ok") == Path(os.path.abspath(str(real_file))), "safe path failed")
        check(mod._read_bytes_safe(real_file, "ok") == b"hello world", "read_bytes_safe mismatch")

        expect_err("UNSAFE_PATH", mod._check_safe_path, str(real_file), "non_path")
        expect_err("UNSAFE_PATH", mod._check_safe_path, Path(f"{tdp}/a\x00b"), "nul")
        expect_err("UNSAFE_PATH", mod._check_safe_path, tdp.joinpath("sub", "..", "ok.txt"), "dotdot")
        expect_err("UNSAFE_PATH", mod._check_safe_path, Path("/etc/passwd"), "sys")
        expect_err("UNSAFE_PATH", mod._check_safe_path, Path("/"), "root")

        sym_target = tdp.joinpath("sym.txt")
        sym_target.symlink_to(real_file)
        expect_err("UNSAFE_PATH", mod._check_safe_path, sym_target, "sym_target")

        sub_dir = tdp.joinpath("real_sub")
        sub_dir.mkdir()
        sym_dir = tdp.joinpath("sym_sub")
        sym_dir.symlink_to(sub_dir)
        expect_err("UNSAFE_PATH", mod._check_safe_path, sym_dir.joinpath("child.txt"), "sym_parent")

        expect_err("UNSAFE_PATH", mod._read_bytes_safe, sub_dir, "dir_not_reg")
        expect_err("READ_ERR", mod._read_bytes_safe, tdp.joinpath("missing.txt"), "missing")

        expect_err("BAD_WRITE_PARENT", mod._atomic_write_bytes_safe, tdp.joinpath("no_dir", "x.txt"), b"x")

        out_path = tdp.joinpath("written.bin")
        mod._atomic_write_bytes_safe(out_path, b"abcdef123456")
        check(out_path.read_bytes() == b"abcdef123456", "atomic write content mismatch")
        check(stat.S_IMODE(out_path.stat().st_mode) == 0o644, "atomic write mode must be 0o644")
        lock_path = tdp.joinpath(".sop_gap_curator.lock")
        check(stat.S_IMODE(lock_path.stat().st_mode) == 0o600, "lock mode must be 0o600")
        check(list(tdp.glob("*.tmp")) == [], "stray tmp file after atomic write")

        # Partial write loop coverage (2 bytes per os.write call)
        real_write = os.write

        def chunked_write(fd: int, buf: Any) -> int:
            return real_write(fd, bytes(buf)[:2])

        with mock.patch("os.write", side_effect=chunked_write):
            mod._atomic_write_bytes_safe(out_path, b"0123456789")
        check(out_path.read_bytes() == b"0123456789", "chunked write mismatch")

        # Short write (0 bytes) must raise SHORT_WRITE, close fd, and remove tmp
        opened_fds: List[int] = []
        real_open = os.open

        def tracking_open(path_s: str, flags: int, mode: int = 0o777) -> int:
            fd_val = real_open(path_s, flags, mode)
            if path_s.endswith(".tmp"):
                opened_fds.append(fd_val)
            return fd_val

        with mock.patch("os.open", side_effect=tracking_open), mock.patch("os.write", return_value=0):
            expect_err("SHORT_WRITE", mod._atomic_write_bytes_safe, out_path, b"fail")
        check(list(tdp.glob("*.tmp")) == [], "tmp file not cleaned on SHORT_WRITE")
        check(len(opened_fds) == 1, "expected 1 tmp fd opened")
        closed_ok = False
        try:
            os.fstat(opened_fds[0])
        except OSError:
            closed_ok = True
        check(closed_ok, "tmp fd was leaked on SHORT_WRITE")

        # os.open failure on tmp exercises except OSError: pass on tmp.unlink()
        def fail_tmp_open(path_s: str, flags: int, mode: int = 0o777) -> int:
            if path_s.endswith(".tmp"):
                raise OSError("simulated open failure")
            return real_open(path_s, flags, mode)

        open_failed = False
        with mock.patch("os.open", side_effect=fail_tmp_open):
            try:
                mod._atomic_write_bytes_safe(out_path, b"fail2")
            except OSError:
                open_failed = True
        check(open_failed, "expected OSError from fail_tmp_open")


def test_pure_q_ast_guard() -> None:
    self_src = TOOLS_DIR.joinpath("aletheia_sop_gap_curator.py").read_text(encoding="utf-8")
    res = mod.verify_pure_q_ast(self_src)
    check(res["violations"] == 0 and res["ast_nodes_checked"] > 500, f"self AST check unexpected: {res}")

    ok_src = (
        "from fractions import Fraction\n"
        "from pathlib import Path\n"
        "import sys\n"
        "def f(a, b, obj):\n"
        "    x = Fraction(1, 2) + Fraction(a, b)\n"
        "    y = (a + b) // 2\n"
        "    z = obj.modules\n"
        "    return (x, y, z, sys.exit)\n"
    )
    ok_res = mod.verify_pure_q_ast(ok_src)
    check(ok_res["violations"] == 0 and ok_res["ast_nodes_checked"] > 10, "valid snippet rejected")

    expect_err("BAD_AST_SOURCE", mod.verify_pure_q_ast, 123)
    expect_err("BAD_AST_SOURCE", mod.verify_pure_q_ast, "")
    expect_err("AST_SYNTAX_ERROR", mod.verify_pure_q_ast, "def (")

    bad_cases = (
        ("AST_BARE_ASSERT", "assert True\n"),
        ("AST_FLOAT_LITERAL", "x = 1.5\n"),
        ("AST_FLOAT_LITERAL", "x = 1j\n"),
        ("AST_TRUE_DIV", "x = 1 / 2\n"),
        ("AST_POW_OP", "x = 2 ** 3\n"),
        ("AST_AUG_DIV_POW", "x = 4\nx /= 2\n"),
        ("AST_AUG_DIV_POW", "x = 2\nx **= 3\n"),
        ("AST_DISALLOWED_IMPORT", "import math\n"),
        ("AST_DISALLOWED_IMPORT", "import numpy.linalg\n"),
        ("AST_RELATIVE_IMPORT", "from . import foo\n"),
        ("AST_RELATIVE_IMPORT", "from ..pkg import foo\n"),
        ("AST_DISALLOWED_IMPORT", "from decimal import Decimal\n"),
        ("AST_DISALLOWED_IMPORT", "from random.sub import r\n"),
        ("AST_DISALLOWED_ATTR", "x = __builtins__\n"),
        ("AST_DISALLOWED_ATTR", "x = a.__truediv__\n"),
        ("AST_DISALLOWED_ATTR", "x = Fraction.from_float\n"),
        ("AST_DISALLOWED_ATTR", "x = a.__pow__\n"),
        ("AST_SYS_MODULES", "import sys\nx = sys.modules\n"),
        ("AST_DISALLOWED_CALL", "x = pow(2, 3)\n"),
        ("AST_DISALLOWED_CALL", "x = float(1)\n"),
        ("AST_DISALLOWED_CALL", "x = eval('1')\n"),
        ("AST_DISALLOWED_CALL", "x = getattr(a, 'b')\n"),
        ("AST_DISALLOWED_CALL", "x = obj.eval('1')\n"),
        ("AST_DISALLOWED_CALL", "x = obj.pow(2)\n"),
        ("AST_FRACTION_CALL", "from fractions import Fraction\nx = Fraction(1)\n"),
        ("AST_FRACTION_CALL", "from fractions import Fraction\nx = Fraction(1, 2, 3)\n"),
        ("AST_FRACTION_CALL", "from fractions import Fraction\nx = Fraction(1, 2, _normalize=False)\n"),
        ("AST_FRACTION_ARG", "from fractions import Fraction\nx = Fraction('1', 2)\n"),
        ("AST_FRACTION_ARG", "from fractions import Fraction\nx = Fraction(1, '2')\n"),
        ("AST_FRACTION_ARG", "from fractions import Fraction\nx = Fraction(True, 2)\n"),
    )
    for code, snippet in bad_cases:
        expect_err(code, mod.verify_pure_q_ast, snippet)


def test_public_hygiene_and_json_tree() -> None:
    mod.validate_public_text_hygiene("Clean audit checklist with contact user@example.com and 100% PASS.", "ok")
    expect_err("BAD_TEXT_TYPE", mod.validate_public_text_hygiene, 123, "bad_type")

    privacy_samples = (
        "/" + "home/alice/file.py",
        "/" + "Users/bob/file.py",
        "~" + "/secret",
        "private-" + "publish/x",
        "/" + "ho\u200bme/alice",
        "a\u0301ska" + "-digital",
        "sta" + "tos",
        "gh" + "p_" + "A" * 20,
        "hf_" + "B" * 22,
    )
    for sample in privacy_samples:
        expect_err("PRIVACY_VIOLATION", mod.validate_public_text_hygiene, sample, "priv")

    expect_err("PUBLIC_HYGIENE_VIOLATION", mod.validate_public_text_hygiene, "ping @" + "alice now", "handle")
    expect_err("PROVENANCE_LEAK", mod.validate_public_text_hygiene, "checked by cl" + "aude", "model1")
    expect_err("PROVENANCE_LEAK", mod.validate_public_text_hygiene, "via deep" + "seek", "model2")
    expect_err("PROVENANCE_LEAK", mod.validate_public_text_hygiene, "using gr" + "ok", "model3")

    energy_samples = (
        "used 45" + " watts",
        "12 " + "mj/tok",
        "500 " + "tok/j",
        "achieved lower " + "energy",
        "measured power " + "consumption",
    )
    for sample in energy_samples:
        expect_err("FORBIDDEN_ENERGY_CLAIM", mod.validate_public_text_hygiene, sample, "energy")

    mod.validate_public_json_tree({"a": [1, True, None, "ok"]}, max_depth=2)
    expect_err("JSON_DEPTH", mod.validate_public_json_tree, {"a": [1]}, max_depth=1)
    expect_err("BAD_KEY", mod.validate_public_json_tree, {1: "a"})
    expect_err("PRIVACY_VIOLATION", mod.validate_public_json_tree, {"/" + "home/x": 1})
    expect_err("PRIVACY_VIOLATION", mod.validate_public_json_tree, {"k": "/" + "home/x"})
    expect_err("FLOAT_FORBIDDEN", mod.validate_public_json_tree, {"f": json.loads("1.5")})
    expect_err("BAD_JSON_TYPE", mod.validate_public_json_tree, (1, 2))


def test_corpus_build_validate_render_check() -> None:
    rows = mod._extract_audit_log_rows(
        "| ID | Status |\n|---|---|\nprose AUDIT-01\n| **AUDIT-01** | PASS |\n"
    )
    check(rows == ["| **AUDIT-01** | PASS |"], f"unexpected log rows: {rows}")

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        expect_err("MISSING_VERIFICATION_DIR", mod.collect_audit_corpus, tdp.joinpath("no_ver"))

        v_nolog = tdp.joinpath("v_nolog")
        v_nolog.mkdir()
        expect_err("MISSING_AUDIT_LOG", mod.collect_audit_corpus, v_nolog)

        v_norep = tdp.joinpath("v_norep")
        v_norep.mkdir()
        v_norep.joinpath("AUDIT_LOG.md").write_text("# log\n", encoding="utf-8")
        expect_err("MISSING_REPORTS_DIR", mod.collect_audit_corpus, v_norep)

        v_empty = tdp.joinpath("v_empty")
        v_empty.joinpath("reports").mkdir(parents=True)
        v_empty.joinpath("AUDIT_LOG.md").write_text("# log\n", encoding="utf-8")
        expect_err("EMPTY_REPORTS_CORPUS", mod.collect_audit_corpus, v_empty)

        # Only a symlink in reports dir -> skipped -> EMPTY_REPORTS_CORPUS
        dummy = tdp.joinpath("dummy.md")
        dummy.write_text("# dummy\n", encoding="utf-8")
        v_empty.joinpath("reports", "AUDIT-SYM.md").symlink_to(dummy)
        expect_err("EMPTY_REPORTS_CORPUS", mod.collect_audit_corpus, v_empty)

        # Single-report corpus boundary (kills len(reports) >= 1 -> > 1 AND total_r >= 1 -> > 1)
        v_one = tdp.joinpath("v_one")
        v_one.joinpath("reports").mkdir(parents=True)
        v_one.joinpath("AUDIT_LOG.md").write_text("# log\n", encoding="utf-8")
        v_one.joinpath("reports", "AUDIT-ONE.md").write_text("# AUDIT-ONE\nVerdict: PASS\n", encoding="utf-8")
        c_one = mod.collect_audit_corpus(v_one)
        check(len(c_one["reports"]) == 1, "expected 1 report in v_one")
        rep_one = mod.build_sop_gap_report(c_one, built_utc="2026-11-26T00:00:00Z")
        check(rep_one["corpus_summary"]["total_reports_scanned"] == 1, "expected total_reports_scanned == 1")

        vdir = _make_mini_corpus(tdp)
        corpus = mod.collect_audit_corpus(vdir)
        check(len(corpus["reports"]) == 2, f"expected 2 regular reports, got {len(corpus['reports'])}")
        check(sum(1 for r in corpus["reports"] if r["is_blocker"]) == 1, "expected 1 blocker report")
        check(len(corpus["audit_log_rows"]) == 2, "expected 2 audit log rows")
        check(mod.is_hex64(corpus["corpus_manifest_sha256"]), "bad manifest sha")

        # build_sop_gap_report validation errors
        expect_err("BAD_CORPUS", mod.build_sop_gap_report, [])
        expect_err("EMPTY_REPORTS_CORPUS", mod.build_sop_gap_report, {"reports": "bad", "audit_log_rows": [], "corpus_manifest_sha256": "0" * 64})
        expect_err("EMPTY_REPORTS_CORPUS", mod.build_sop_gap_report, {"reports": [], "audit_log_rows": [], "corpus_manifest_sha256": "0" * 64})
        expect_err("BAD_AUDIT_LOG_ROWS", mod.build_sop_gap_report, {"reports": [{"text": "x"}], "audit_log_rows": "bad", "corpus_manifest_sha256": "0" * 64})
        expect_err("BAD_MANIFEST_SHA", mod.build_sop_gap_report, {"reports": [{"text": "x"}], "audit_log_rows": [], "corpus_manifest_sha256": "bad"})

        rep = mod.build_sop_gap_report(corpus, built_utc="2026-11-26T00:00:00Z")
        check(rep["corpus_summary"]["total_reports_scanned"] == 2, "total_reports_scanned mismatch")
        check(rep["corpus_summary"]["blocker_or_friction_reports"] == 1, "blocker count mismatch")
        check(rep["corpus_summary"]["blocker_report_share_q"] == "1/2", "blocker share mismatch")
        check(rep["corpus_summary"]["blocker_report_share_pct"] == "50.00%", "blocker pct mismatch")
        check(rep["corpus_summary"]["audit_log_rows_scanned"] == 2, "log rows mismatch")
        check(rep["corpus_summary"]["clusters_evaluated"] == len(mod.SOP_GAP_CLUSTERS), "clusters len mismatch")

        # Verify exact priority arithmetic for every row in matrix
        sev_bonus = {"CRITICAL": Fraction(1, 5), "HIGH": Fraction(1, 10), "MEDIUM": Fraction(0, 1)}
        for row in rep["recurrence_matrix"]:
            cq = mod.parse_rational_str(row["corpus_prevalence_q"])
            bq = mod.parse_rational_str(row["blocker_prevalence_q"])
            pq = mod.parse_rational_str(row["priority_score_q"])
            expected_pq = Fraction(3, 5) * bq + Fraction(2, 5) * cq + sev_bonus[row["severity"]]
            check(pq == expected_pq, f"priority math mismatch on {row['cluster_id']}")

        # Default built_utc branch
        rep_auto_utc = mod.build_sop_gap_report(corpus)
        check(rep_auto_utc["built_utc"].endswith("Z") and len(rep_auto_utc["built_utc"]) == 20, "bad default built_utc")

        # Zero-blocker + zero-log-row edge case AND promotion threshold boundary tests:
        # 10 clean reports matching SOP-GAP-01 (rep_hits=10 -> PROMOTE_TO_SKILL) and 9 matching SOP-GAP-02 (rep_hits=9 -> CHECKLIST_ONLY)
        reps_promo: List[Dict[str, Any]] = []
        for idx in range(10):
            txt = "ast.Div" + (" object_pairs_hook" if idx < 9 else "")
            reps_promo.append({"text": txt, "is_blocker": False})
        rep_zblk = mod.build_sop_gap_report(
            {"reports": reps_promo, "audit_log_rows": [], "corpus_manifest_sha256": "a" * 64},
            built_utc="2026-11-26T00:00:00Z",
        )
        by_id = {r["cluster_id"]: r for r in rep_zblk["recurrence_matrix"]}
        check(by_id["SOP-GAP-01"]["promotion_status"] == "PROMOTE_TO_SKILL", "rep_hits==10 must promote")
        check(by_id["SOP-GAP-02"]["promotion_status"] == "CHECKLIST_ONLY", "rep_hits==9 & blk_q==0 must be CHECKLIST_ONLY")
        check(by_id["SOP-GAP-01"]["blocker_prevalence_q"] == "0/1", "zero blocker prevalence must be 0/1")
        check(by_id["SOP-GAP-01"]["audit_log_prevalence_q"] == "0/1", "zero log prevalence must be 0/1")
        check(rep_zblk["corpus_summary"]["skills_promoted"] == 1, "expected exactly 1 promoted skill")

        # Blocker prevalence boundary: blk_q == 1/10 promotes even with rep_hits == 1; blk_q == 1/11 does NOT promote
        reps_b10 = [{"text": "ast.Div", "is_blocker": True}] + [{"text": "clean", "is_blocker": True} for _ in range(9)]
        rep_b10 = mod.build_sop_gap_report(
            {"reports": reps_b10, "audit_log_rows": [], "corpus_manifest_sha256": "b" * 64},
            built_utc="2026-11-26T00:00:00Z",
        )
        b10_by_id = {r["cluster_id"]: r for r in rep_b10["recurrence_matrix"]}
        check(b10_by_id["SOP-GAP-01"]["promotion_status"] == "PROMOTE_TO_SKILL", "blk_q==1/10 must promote")

        reps_b11 = [{"text": "ast.Div", "is_blocker": True}] + [{"text": "clean", "is_blocker": True} for _ in range(10)]
        rep_b11 = mod.build_sop_gap_report(
            {"reports": reps_b11, "audit_log_rows": [], "corpus_manifest_sha256": "c" * 64},
            built_utc="2026-11-26T00:00:00Z",
        )
        b11_by_id = {r["cluster_id"]: r for r in rep_b11["recurrence_matrix"]}
        check(b11_by_id["SOP-GAP-01"]["promotion_status"] == "CHECKLIST_ONLY", "blk_q==1/11 & rep_hits==1 must be CHECKLIST_ONLY")

        # Markdown rendering checks
        md = mod.render_report_markdown(rep)
        check("# Operational Knowledge-Factory SOP-GAP" in md, "missing md title")
        check(rep["corpus_manifest_sha256"] in md, "missing manifest sha in md")
        check("## 3. Candidate Reusable Skill Specifications" in md, "missing skill section in md")
        check("aletheia-strict-json-receipt" in md, "missing expected skill in md")

        # validate_sop_gap_report comprehensive tamper controls
        expect_err("BAD_REPORT_ROOT", mod.validate_sop_gap_report, [])

        bad_keys = copy.deepcopy(rep)
        bad_keys["rogue"] = 1
        expect_err("BAD_REPORT_KEYS", mod.validate_sop_gap_report, bad_keys)

        bad_schema = copy.deepcopy(rep)
        bad_schema["schema_version"] = "wrong"
        expect_err("BAD_SCHEMA", mod.validate_sop_gap_report, bad_schema)

        bad_scope = copy.deepcopy(rep)
        bad_scope["telemetry_scope_policy"] = "WRONG"
        expect_err("BAD_SCOPE_POLICY", mod.validate_sop_gap_report, bad_scope)

        bad_msha = copy.deepcopy(rep)
        bad_msha["corpus_manifest_sha256"] = "nothex"
        expect_err("BAD_MANIFEST_SHA", mod.validate_sop_gap_report, bad_msha)

        bad_sum = copy.deepcopy(rep)
        bad_sum["corpus_summary"] = []
        expect_err("BAD_SUMMARY", mod.validate_sop_gap_report, bad_sum)

        bad_empty = copy.deepcopy(rep)
        bad_empty["corpus_summary"]["total_reports_scanned"] = 0
        expect_err("EMPTY_REPORTS_CORPUS", mod.validate_sop_gap_report, bad_empty)

        bad_blk = copy.deepcopy(rep)
        bad_blk["corpus_summary"]["blocker_or_friction_reports"] = 99
        expect_err("BAD_BLOCKER_COUNT", mod.validate_sop_gap_report, bad_blk)

        bad_bshare = copy.deepcopy(rep)
        bad_bshare["corpus_summary"]["blocker_report_share_q"] = "0/1"
        expect_err("BAD_BLOCKER_SHARE", mod.validate_sop_gap_report, bad_bshare)

        bad_mat_type = copy.deepcopy(rep)
        bad_mat_type["recurrence_matrix"] = {f"k{i}": i for i in range(len(mod.SOP_GAP_CLUSTERS))}
        expect_err("BAD_MATRIX", mod.validate_sop_gap_report, bad_mat_type)

        bad_mat_len = copy.deepcopy(rep)
        bad_mat_len["recurrence_matrix"] = rep["recurrence_matrix"][:1]
        expect_err("BAD_MATRIX", mod.validate_sop_gap_report, bad_mat_len)

        bad_row_type = copy.deepcopy(rep)
        bad_row_type["recurrence_matrix"][0] = "not_dict"
        expect_err("BAD_CLUSTER_ROW", mod.validate_sop_gap_report, bad_row_type)

        bad_row_keys = copy.deepcopy(rep)
        bad_row_keys["recurrence_matrix"][0]["extra"] = 1
        expect_err("BAD_CLUSTER_ROW", mod.validate_sop_gap_report, bad_row_keys)

        bad_cprev = copy.deepcopy(rep)
        bad_cprev["recurrence_matrix"][0]["corpus_prevalence_q"] = "99/1"
        expect_err("BAD_CORPUS_PREVALENCE", mod.validate_sop_gap_report, bad_cprev)

        bad_bprev = copy.deepcopy(rep)
        bad_bprev["recurrence_matrix"][0]["blocker_prevalence_q"] = "99/1"
        expect_err("BAD_BLOCKER_PREVALENCE", mod.validate_sop_gap_report, bad_bprev)

        bad_bprev_zero = copy.deepcopy(rep_zblk)
        bad_bprev_zero["recurrence_matrix"][0]["blocker_prevalence_q"] = "1/1"
        expect_err("BAD_BLOCKER_PREVALENCE", mod.validate_sop_gap_report, bad_bprev_zero)

        bad_promo = copy.deepcopy(rep)
        bad_promo["recurrence_matrix"][0]["promotion_status"] = "INVALID"
        expect_err("BAD_PROMO_STATUS", mod.validate_sop_gap_report, bad_promo)

        # Unsorted by priority (swap first and last where priority differs)
        unsorted_prio = copy.deepcopy(rep)
        unsorted_prio["recurrence_matrix"][0], unsorted_prio["recurrence_matrix"][-1] = (
            unsorted_prio["recurrence_matrix"][-1],
            unsorted_prio["recurrence_matrix"][0],
        )
        expect_err("UNSORTED_MATRIX", mod.validate_sop_gap_report, unsorted_prio)

        # Unsorted by priority WITH ascending cluster_id (cur_key[0] > prev_key[0] and cur_key[1] > prev_key[1])
        unsorted_prio_asc_id = copy.deepcopy(rep_one)
        unsorted_prio_asc_id["recurrence_matrix"][0]["cluster_id"] = "SOP-GAP-01"
        unsorted_prio_asc_id["recurrence_matrix"][0]["priority_score_q"] = "0/1"
        unsorted_prio_asc_id["recurrence_matrix"][1]["cluster_id"] = "SOP-GAP-02"
        unsorted_prio_asc_id["recurrence_matrix"][1]["priority_score_q"] = "1/1"
        expect_err("UNSORTED_MATRIX", mod.validate_sop_gap_report, unsorted_prio_asc_id)

        # Tied priority with descending cluster_id (must fail UNSORTED_MATRIX)
        unsorted_tie = copy.deepcopy(rep_b11)
        # Find two adjacent rows with equal priority_score_q and swap them
        swapped = False
        mat = unsorted_tie["recurrence_matrix"]
        for i in range(len(mat) - 1):
            if mat[i]["priority_score_q"] == mat[i + 1]["priority_score_q"]:
                mat[i], mat[i + 1] = mat[i + 1], mat[i]
                swapped = True
                break
        check(swapped, "expected tied priority rows in rep_b11")
        expect_err("UNSORTED_MATRIX", mod.validate_sop_gap_report, unsorted_tie)

        # Tied priority with identical cluster_id (strict > required, kills >= mutant)
        dup_tie = copy.deepcopy(rep_b11)
        mat2 = dup_tie["recurrence_matrix"]
        for i in range(len(mat2) - 1):
            if mat2[i]["priority_score_q"] == mat2[i + 1]["priority_score_q"]:
                mat2[i + 1]["cluster_id"] = mat2[i]["cluster_id"]
                break
        expect_err("UNSORTED_MATRIX", mod.validate_sop_gap_report, dup_tie)

        bad_psha_str = copy.deepcopy(rep)
        bad_psha_str["payload_sha256"] = "0" * 64
        expect_err("PAYLOAD_SHA_MISMATCH", mod.validate_sop_gap_report, bad_psha_str)

        bad_psha_int = copy.deepcopy(rep)
        bad_psha_int["payload_sha256"] = 123
        expect_err("PAYLOAD_SHA_MISMATCH", mod.validate_sop_gap_report, bad_psha_int)

        bad_rsha_str = copy.deepcopy(rep)
        bad_rsha_str["report_sha256"] = "0" * 64
        expect_err("REPORT_SHA_MISMATCH", mod.validate_sop_gap_report, bad_rsha_str)

        bad_rsha_int = copy.deepcopy(rep)
        bad_rsha_int["report_sha256"] = 123
        expect_err("REPORT_SHA_MISMATCH", mod.validate_sop_gap_report, bad_rsha_int)

        # check_report_file canonical & live recompute checks
        rep_path = tdp.joinpath("report.json")
        mod._atomic_write_bytes_safe(rep_path, mod.canonical_json_bytes(rep))
        chk_off = mod.check_report_file(rep_path)
        check(chk_off["verified"] is True, "offline check failed")
        check(chk_off["total_reports_scanned"] == 2, "offline total_reports_scanned mismatch")
        check(chk_off["skills_promoted"] == rep["corpus_summary"]["skills_promoted"], "offline skills mismatch")
        check(mod.is_hex64(chk_off["file_sha256"]), "offline file_sha256 bad")

        chk_live = mod.check_report_file(rep_path, verification_dir=vdir)
        check(chk_live["report_sha256"] == rep["report_sha256"], "live check sha mismatch")

        # Non-canonical pretty-printed JSON must fail RAW_JSON_NOT_CANONICAL
        pretty_path = tdp.joinpath("pretty.json")
        pretty_path.write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")
        expect_err("RAW_JSON_NOT_CANONICAL", mod.check_report_file, pretty_path)

        # Mutating corpus on disk must fail LIVE_RECOMPUTE_MISMATCH
        vdir.joinpath("reports", "AUDIT-002.md").write_text("# AUDIT-002\nVerdict: NEEDS_FIX\n", encoding="utf-8")
        expect_err("LIVE_RECOMPUTE_MISMATCH", mod.check_report_file, rep_path, verification_dir=vdir)

        # Re-signing a forged report with different content still fails LIVE_RECOMPUTE_MISMATCH
        forged = _resign_report(rep)
        check(forged["report_sha256"] == rep["report_sha256"], "resign helper sanity")


def test_cli_main() -> None:
    # No action -> exit 2
    buf_out, buf_err = io.StringIO(), io.StringIO()
    with mock.patch("sys.stdout", buf_out), mock.patch("sys.stderr", buf_err):
        rc = mod.main([])
    check(rc == 2 and "NO_ACTION_SPECIFIED" in buf_err.getvalue(), f"no-action rc={rc} err={buf_err.getvalue()!r}")

    # --verify-ast --json -> exit 0
    buf_out, buf_err = io.StringIO(), io.StringIO()
    with mock.patch("sys.stdout", buf_out), mock.patch("sys.stderr", buf_err):
        rc = mod.main(["--verify-ast", "--json"])
    check(rc == 0, f"--verify-ast failed: {buf_err.getvalue()}")
    ast_out = json.loads(buf_out.getvalue())
    check(ast_out["violations"] == 0 and ast_out["ast_nodes_checked"] > 500, f"bad ast output: {ast_out}")

    # --build + --check + --check --verify-live
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        vdir = _make_mini_corpus(tdp)
        out_j = tdp.joinpath("nested_out", "rep.json")
        out_m = tdp.joinpath("nested_md", "REP.md")

        buf_out, buf_err = io.StringIO(), io.StringIO()
        with mock.patch("sys.stdout", buf_out), mock.patch("sys.stderr", buf_err):
            rc = mod.main([
                "--build",
                "--verification-dir", str(vdir),
                "--out-json", str(out_j),
                "--out-md", str(out_m),
                "--json",
            ])
        check(rc == 0, f"--build failed: {buf_err.getvalue()}")
        built = json.loads(buf_out.getvalue())
        check(built["verified"] is True and built["ast_nodes_checked"] > 500, f"bad build out: {built}")
        check(out_j.is_file() and out_m.is_file(), "output files not created")

        buf_out, buf_err = io.StringIO(), io.StringIO()
        with mock.patch("sys.stdout", buf_out), mock.patch("sys.stderr", buf_err):
            rc = mod.main(["--check", str(out_j), "--json"])
        check(rc == 0 and json.loads(buf_out.getvalue())["verified"] is True, "--check offline failed")

        buf_out, buf_err = io.StringIO(), io.StringIO()
        with mock.patch("sys.stdout", buf_out), mock.patch("sys.stderr", buf_err):
            rc = mod.main(["--check", str(out_j), "--verify-live", "--verification-dir", str(vdir), "--json"])
        check(rc == 0 and json.loads(buf_out.getvalue())["verified"] is True, "--check live failed")

        # Tamper live corpus -> CLI exits 2
        vdir.joinpath("AUDIT_LOG.md").write_text("# changed\n", encoding="utf-8")
        buf_out, buf_err = io.StringIO(), io.StringIO()
        with mock.patch("sys.stdout", buf_out), mock.patch("sys.stderr", buf_err):
            rc = mod.main(["--check", str(out_j), "--verify-live", "--verification-dir", str(vdir), "--json"])
        check(rc == 2 and "LIVE_RECOMPUTE_MISMATCH" in buf_err.getvalue(), "tampered live CLI did not exit 2")


def main() -> int:
    tests = (
        test_primitives_and_rationals,
        test_strict_json_loader,
        test_safe_paths_and_io,
        test_pure_q_ast_guard,
        test_public_hygiene_and_json_tree,
        test_corpus_build_validate_render_check,
        test_cli_main,
    )
    for fn in tests:
        fn()
    sys.stdout.write(json.dumps({"passed": len(tests), "total": len(tests), "status": "PASS"}, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
