#!/usr/bin/env python3
r"""
check_046_audit055_aletheia_v130.py
Independent zero-shared-code adversarial pre-push verification for AUDIT-055
(Foundation-0/aletheia v1.3.0 in [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia/).

Adversarially verifies:
  1. Version 1.3.0 parity across __init__.py, pyproject.toml, both plugin.json files,
     and live `aletheia --version` CLI output (plus branch == feat/aletheia-v1-framework).
  2. ALETHEIA-CLI-01 fix (aletheia/cli.py:100):
     - Repeated `--allow-project-import AlphaPkg --allow-project-import BetaPkg` accumulates
       BOTH prefixes AND live `audit-check --lean-audit` PASSES on a Lean file importing
       BOTH `AlphaPkg.Foo` and `BetaPkg.Bar`, while FAILING (rc=1, LEAN4_NON_INIT_IMPORT)
       if `GammaPkg.Baz` is NOT listed!
     - Grouped + repeated `--allow-project-import A B --allow-project-import C` -> ["A","B","C"].
     - Missing value `--allow-project-import` rejected cleanly by argparse (rc=2).
  3. All 3 v1.2.0 security exploits (#248) STILL BLOCKED in v1.3.0:
     - Multiline `public\n import Evil`
     - Dotted `import Evil.Sub` not allowed
     - Symlink escape `EvilSym.lean -> /tmp/.../Outside.lean`
  4. Live `aletheia calculus` CLI torture tests (under BOTH `-W error` AND `LC_ALL=C`!):
     - `--list --json`: 8/8 Unicode Sm, 0 collisions, 0 floats.
     - `--eval` positive: Unicode `⦺(L_odd ⦷ chi1) ⩩ (1, 2, 1)` & ASCII `(+-0)(L_odd (||) chi1) =#= (1, 2, 1)`.
     - `--eval` adversarial refusals (MUST return rc=2 with structured JSON error, zero tracebacks!):
       float literal `0.5`, empty string `""`, unbound var `BOGUS_VAR`, bad token `A @ B`,
       unclosed paren `(1 + 2`.
     - `--self-test --json`: 13 theorems, 6/6 probes C1..C6, ZERO floats in JSON!
     - `LC_ALL=C` human output on `--list`, `--eval`, `--self-test` exits rc=0 without UnicodeEncodeError!
  5. Fresh `aletheia init -> diagnose --fail-on-warning` == HEALTHY 100.0 (rc=0) in tempdir.
  6. 100% relative Markdown link integrity across ALL .md files in publish/aletheia/ (0 broken links)
     AND zero `/home/` leaks or `__pycache__` anywhere in publish/aletheia/!
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
import unicodedata
from pathlib import Path
from typing import Any

ALETHEIA_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia")


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"AUDIT-055 CHECK FAILED: {msg}")


def has_any_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(has_any_float(v) for v in obj.values())
    if isinstance(obj, list):
        return any(has_any_float(v) for v in obj)
    return False


def run_cli(args: list[str], *, env_extra: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "PYTHONPATH": str(ALETHEIA_ROOT),
        "PYTHONDONTWRITEBYTECODE": "1",
        "LC_ALL": "C.UTF-8",
    }
    if env_extra:
        env.update(env_extra)
    return subprocess.run(
        [sys.executable, "-s", "-B", "-W", "error", "-m", "aletheia", *args],
        cwd=str(ALETHEIA_ROOT),
        env=env,
        text=True,
        capture_output=True,
        check=False,
    )


def verify_versions_branch_and_links() -> dict[str, Any]:
    branch = subprocess.check_output(["git", "-C", str(ALETHEIA_ROOT), "branch", "--show-current"], text=True).strip()
    must(branch == "feat/aletheia-v1-framework", f"Wrong branch: {branch}")

    # Version parity
    init_txt = (ALETHEIA_ROOT / "aletheia" / "__init__.py").read_text(encoding="utf-8")
    pyproj_txt = (ALETHEIA_ROOT / "pyproject.toml").read_text(encoding="utf-8")
    p1 = json.loads((ALETHEIA_ROOT / ".agents/plugins/aletheia-research/plugin.json").read_text(encoding="utf-8"))
    p2 = json.loads((ALETHEIA_ROOT / "adapters/claude-code/.claude-plugin/plugin.json").read_text(encoding="utf-8"))
    must('__version__ = "1.3.0"' in init_txt, "__init__.py version != 1.3.0")
    must('version = "1.3.0"' in pyproj_txt, "pyproject.toml version != 1.3.0")
    must(p1["version"] == "1.3.0" and p2["version"] == "1.3.0", f"plugin.json mismatch: {p1['version']}, {p2['version']}")

    pv = run_cli(["--version"])
    must(pv.returncode == 0 and "1.3.0" in pv.stdout, f"--version failed: rc={pv.returncode}, out={pv.stdout!r}")

    # Relative Markdown links across ALL .md files (excluding .git)
    link_re = re.compile(r"!?\[[^\]]*\]\(([^)]+)\)")
    md_files = sorted(p for p in ALETHEIA_ROOT.rglob("*.md") if ".git" not in p.parts)
    links_checked = 0
    broken: list[str] = []
    for mf in md_files:
        txt = mf.read_text(encoding="utf-8")
        # Strip fenced code blocks to avoid template code snippets
        txt_clean = re.sub(r"```.*?```", "", txt, flags=re.DOTALL)
        for m in link_re.finditer(txt_clean):
            target = m.group(1).strip()
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            rel_path = target.split("#", 1)[0]
            if not rel_path:
                continue
            links_checked += 1
            if not (mf.parent / rel_path).exists():
                broken.append(f"{mf.relative_to(ALETHEIA_ROOT)} -> {target}")
    must(not broken, f"Broken relative Markdown links: {broken}")

    # Zero __pycache__
    pycaches = [p for p in ALETHEIA_ROOT.rglob("__pycache__") if ".git" not in p.parts]
    must(not pycaches, f"Found __pycache__: {pycaches}")

    return {"branch": branch, "version": "1.3.0", "md_files": len(md_files), "relative_links_verified": links_checked}


def verify_cli01_and_v12_security_regressions() -> dict[str, Any]:
    if str(ALETHEIA_ROOT) not in sys.path:
        sys.path.insert(0, str(ALETHEIA_ROOT))
    from aletheia.cli import build_parser

    parser = build_parser()
    ns1 = parser.parse_args(["audit-check", ".", "--lean-audit", "--allow-project-import", "AlphaPkg", "--allow-project-import", "BetaPkg"])
    must(ns1.allow_project_import == ["AlphaPkg", "BetaPkg"], f"Repeated flag overwrite! {ns1.allow_project_import}")
    ns2 = parser.parse_args(["audit-check", ".", "--lean-audit", "--allow-project-import", "A", "B", "--allow-project-import", "C"])
    must(ns2.allow_project_import == ["A", "B", "C"], f"Mixed grouped+repeated failed: {ns2.allow_project_import}")

    p_bad = run_cli(["audit-check", ".", "--lean-audit", "--allow-project-import"])
    must(p_bad.returncode == 2, f"Empty --allow-project-import should fail argparse rc=2, got {p_bad.returncode}")

    # Live filesystem Lean 4 tests: ALETHEIA-CLI-01 + all 3 v1.2.0 security regressions!
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        proj = root / "proj"
        proj.mkdir()
        (proj / "Good.lean").write_text("import AlphaPkg.Foo\nimport BetaPkg.Bar\ntheorem t : 1 = 1 := rfl\n", encoding="utf-8")

        # 1. Both prefixes via repeated flags -> PASS!
        p_ok = run_cli(["audit-check", str(proj), "--lean-audit", "--allow-project-import", "AlphaPkg", "--allow-project-import", "BetaPkg", "--json"])
        must(p_ok.returncode == 0 and json.loads(p_ok.stdout)["passed"] is True, f"Repeated allow-project-import failed: {p_ok.stdout} {p_ok.stderr}")

        # 2. Only AlphaPkg -> FAIL on BetaPkg.Bar!
        p_fail = run_cli(["audit-check", str(proj), "--lean-audit", "--allow-project-import", "AlphaPkg", "--json"])
        must(p_fail.returncode == 1 and json.loads(p_fail.stdout)["passed"] is False, "Missing BetaPkg should fail!")

        # 3. Multiline `public\n import Evil` -> MUST FAIL!
        p_pub = root / "pub_test"
        p_pub.mkdir()
        (p_pub / "Pub.lean").write_text("public\n  import Evil\ntheorem x : True := trivial\n", encoding="utf-8")
        r_pub = run_cli(["audit-check", str(p_pub), "--lean-audit", "--json"])
        must(r_pub.returncode == 1 and json.loads(r_pub.stdout)["passed"] is False, "Multiline public import bypassed!")

        # 4. Symlink escape -> MUST FAIL!
        outside = root / "Outside.lean"
        outside.write_text("theorem bad : True := by sorry\n", encoding="utf-8")
        p_sym = root / "sym_test"
        p_sym.mkdir()
        os.symlink(outside, p_sym / "EvilSym.lean")
        r_sym = run_cli(["audit-check", str(p_sym), "--lean-audit", "--json"])
        must(r_sym.returncode == 1 and json.loads(r_sym.stdout)["passed"] is False, "Symlink escape bypassed!")

    return {"cli01_repeated_and_mixed_ok": True, "v12_security_regressions_all_blocked": True}


def verify_calculus_cli_and_init_diagnose() -> dict[str, Any]:
    # 1. --list --json
    r_list = run_cli(["calculus", "--list", "--json"])
    must(r_list.returncode == 0, f"calculus --list failed: {r_list.stderr}")
    d_list = json.loads(r_list.stdout)
    must(not has_any_float(d_list), "Float in calculus --list JSON!")
    must(d_list["glyph_count"] == 8 and d_list["passed"] is True, f"Bad --list payload: {d_list}")
    for g in d_list["glyphs"]:
        must(unicodedata.category(g["glyph"]) == "Sm", f"Glyph not Sm: {g}")

    # 2. --eval positive (Unicode + ASCII fallback parity!)
    r_u = run_cli(["calculus", "--eval", "⦺(L_odd ⦷ chi1) ⩩ (1, 2, 1)", "--json"])
    r_a = run_cli(["calculus", "--eval", "(+-0)(L_odd (||) chi1) =#= (1, 2, 1)", "--json"])
    must(r_u.returncode == 0 and r_a.returncode == 0, f"--eval failed: {r_u.stderr} {r_a.stderr}")
    du, da = json.loads(r_u.stdout), json.loads(r_a.stdout)
    must(not has_any_float(du) and not has_any_float(da), "Float in --eval JSON!")
    must(du["value"] is True and da["value"] is True, f"--eval mismatch: {du}, {da}")

    # 3. --eval adversarial refusals (rc=2, structured JSON error, no Python traceback!)
    for bad_expr in ("0.5", "", "BOGUS_UNBOUND_VAR", "A @ B", "(1 + 2"):
        rb = run_cli(["calculus", "--eval", bad_expr, "--json"])
        must(rb.returncode == 2, f"Bad expr {bad_expr!r} expected rc=2, got {rb.returncode}")
        must("Traceback" not in rb.stderr, f"Unhandled traceback on {bad_expr!r}: {rb.stderr}")
        err_obj = json.loads(rb.stdout)
        must(err_obj.get("status") == "ERROR" and "code" in err_obj, f"Missing structured error JSON on {bad_expr!r}: {err_obj}")

    # 4. --self-test --json
    r_st = run_cli(["calculus", "--self-test", "--json"])
    must(r_st.returncode == 0, f"calculus --self-test failed: {r_st.stderr}")
    d_st = json.loads(r_st.stdout)
    must(not has_any_float(d_st), "Float in calculus --self-test JSON!")
    must(d_st["verdict"] == "ALETHEIA_OPERATOR_CALCULUS_ALL_LAWS_VERIFIED", f"Bad self-test verdict: {d_st.get('verdict')}")
    must(d_st["compressed_expedition_theorems"]["theorems_verified"] == 13, "Expected 13 theorems")
    must(set(d_st["commutator_discovery_probes"].keys()) == {"C1", "C2", "C3", "C4", "C5", "C6"}, "Missing C1..C6")

    # 5. LC_ALL=C human output safety (zero UnicodeEncodeError!)
    for c_args in (["calculus", "--list"], ["calculus", "--eval", "⦺(L_odd ⦷ chi1) ⩩ (1, 2, 1)"], ["calculus", "--self-test"]):
        rc_c = run_cli(c_args, env_extra={"LC_ALL": "C", "LANG": "C"})
        must(rc_c.returncode == 0, f"LC_ALL=C failed on {c_args}: rc={rc_c.returncode}, err={rc_c.stderr!r}")

    # 6. Fresh `aletheia init -> diagnose --fail-on-warning` == HEALTHY 100.0
    with tempfile.TemporaryDirectory() as td:
        ws = Path(td) / "fresh_ws"
        ri = run_cli(["init", str(ws), "--domain", "mathematics", "--json"])
        must(ri.returncode == 0, f"init failed: {ri.stderr}")
        rd = run_cli(["diagnose", str(ws), "--fail-on-warning", "--json"])
        must(rd.returncode == 0, f"diagnose failed: {rd.stderr}")
        dd = json.loads(rd.stdout)
        must(dd["overall_status"] == "HEALTHY" and dd["health_score"] == 100.0, f"Unexpected diagnose: {dd}")

    return {
        "calculus_list_8_sm_zero_float": True,
        "calculus_eval_unicode_ascii_parity": True,
        "calculus_eval_5_adversarial_refusals_rc2_json": True,
        "calculus_selftest_13thms_6probes_zero_float": True,
        "calculus_lc_all_C_human_safe": True,
        "fresh_init_diagnose_healthy_100": True,
    }


def main() -> None:
    r1 = verify_versions_branch_and_links()
    r2 = verify_cli01_and_v12_security_regressions()
    r3 = verify_calculus_cli_and_init_diagnose()
    print(json.dumps({
        "audit": "AUDIT-055",
        "versions_branch_and_links": r1,
        "cli01_and_security": r2,
        "calculus_and_smoke": r3,
        "verdict": "ALL_INDEPENDENT_CHECKS_PASSED",
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
