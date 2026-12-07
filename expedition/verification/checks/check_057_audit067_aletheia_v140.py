#!/usr/bin/env python3
"""Independent zero-shared-code verifier & red-team audit for AUDIT-067 (aletheia v1.4.0).

Verifies:
  1. Git state, version 1.4.0 parity across package/plugins/specs, 0 broken relative .md links
  2. Clean-room 4-mode isolated -I R4 on tests/run_all.py and examples/worked_resonance_cycle/run_demo.py
  3. Live CLI execution of all v1.4 features: --version, audit-check --lean-audit --strict-ancestors,
     calculus --list/--eval/--self-test, mutate auto-detecting local wrappers on untouched
     warp-drive-pr1/studies/expedition-bareiss-gram-cert/bareiss_gram_gate.py (74 mutants)
  4. Adversarial red-team probes on all 4 v1.4 upgrades:
     - CS12-REGEX-MISS: diagnose CS-12 on standalone `r'^[0-9a-f]{64}$'` pattern (without JSON flag)
     - WRAPPER-FP-RETURN-NONE: discover_local_refusal_wrappers on non-refusal `if not x: return None`
     - CASE-STUDY-FACTUAL-ERR: evidence/symbiosis-round6-warp-drive-case-study.md AUDIT-063R2 accuracy
     - STALE-SPEC-VERSION: spec/LAWS_AND_GATES.md v1.3 vs v1.4 parity
     - Strict JSON/JSONL & ancestor permission red-team suite (all must fail closed)

Pure Python 3 stdlib, zero bare asserts, 3-mode R4 bit-identical (-B, -O -B, -B -W error).
"""

from __future__ import annotations

import ast
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any

sys.dont_write_bytecode = True

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ALETHEIA = ROOT / "publish" / "aletheia"
PR1_GATE = ROOT / "symbiosis" / "round6" / "repos" / "warp-drive-pr1" / "studies" / "expedition-bareiss-gram-cert" / "bareiss_gram_gate.py"

if str(ALETHEIA) not in sys.path:
    sys.path.insert(0, str(ALETHEIA))

import aletheia  # noqa: E402
from aletheia import (  # noqa: E402
    AletheiaError,
    audit_ancestor_dir_permissions,
    diagnose_expedition,
    discover_local_refusal_wrappers,
    init_workspace,
    load_strict_jsonl_file,
    loads_strict_json,
    run_audit_check,
    verify_ancestor_dir_modes,
)
from aletheia.mutator import discover_mutant_sites  # noqa: E402


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"check_057 FAILURE: {msg}")


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _check_git_and_versions() -> dict[str, Any]:
    branch = subprocess.check_output(["git", "-C", str(ALETHEIA), "branch", "--show-current"], text=True).strip()
    head = subprocess.check_output(["git", "-C", str(ALETHEIA), "rev-parse", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(["git", "-C", str(ALETHEIA), "status", "--porcelain"], text=True).strip()
    _req(branch == "feat/aletheia-v1-framework", f"wrong branch: {branch}")
    _req(dirty == "", f"dirty working tree: {dirty!r}")

    pyproject = (ALETHEIA / "pyproject.toml").read_text(encoding="utf-8")
    p1 = json.loads((ALETHEIA / ".agents/plugins/aletheia-research/plugin.json").read_text(encoding="utf-8"))
    p2 = json.loads((ALETHEIA / "adapters/claude-code/.claude-plugin/plugin.json").read_text(encoding="utf-8"))
    _req(aletheia.__version__ == "1.4.0", f"__version__={aletheia.__version__}")
    _req('version = "1.4.0"' in pyproject, "pyproject version != 1.4.0")
    _req(p1["version"] == "1.4.0" and p2["version"] == "1.4.0", "plugin.json version != 1.4.0")

    # Relative markdown link audit across entire repo
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    md_files = sorted(p for p in ALETHEIA.rglob("*.md") if ".git" not in p.parts)
    total_links = 0
    broken_links: list[str] = []
    for mf in md_files:
        txt = mf.read_text(encoding="utf-8")
        for m in link_re.finditer(txt):
            target = m.group(1).strip()
            if not target or target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            path_part = target.split("#", 1)[0]
            if not path_part:
                continue
            total_links += 1
            resolved = (mf.parent / path_part).resolve()
            if not resolved.exists():
                broken_links.append(f"{mf.relative_to(ALETHEIA)} -> {target}")
    _req(len(broken_links) == 0, f"broken relative links: {broken_links}")

    return {
        "branch": branch,
        "head_sha": head,
        "dirty_count": 0,
        "version_parity_1_4_0": True,
        "md_files_checked": len(md_files),
        "relative_links_checked": total_links,
        "broken_links": broken_links,
    }


def _check_r4_and_cli() -> dict[str, Any]:
    # 1. 4-mode isolated -I R4 on tests/run_all.py and examples/worked_resonance_cycle/run_demo.py
    modes = (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"], ["-I", "-O", "-B", "-W", "error"])
    test_hashes = []
    demo_hashes = []
    for flags in modes:
        p1 = subprocess.run(
            [sys.executable, *flags, str(ALETHEIA / "tests" / "run_all.py")],
            cwd=str(ALETHEIA),
            capture_output=True,
            check=False,
        )
        _req(p1.returncode == 0, f"tests/run_all.py failed under {flags}: {p1.stderr.decode('utf-8', 'replace')}")
        test_hashes.append(_sha256_bytes(p1.stdout))

        p2 = subprocess.run(
            [sys.executable, *flags, str(ALETHEIA / "examples" / "worked_resonance_cycle" / "run_demo.py")],
            cwd=str(ALETHEIA),
            capture_output=True,
            check=False,
        )
        _req(p2.returncode == 0, f"run_demo.py failed under {flags}: {p2.stderr.decode('utf-8', 'replace')}")
        demo_hashes.append(_sha256_bytes(p2.stdout))

    _req(len(set(test_hashes)) == 1, f"tests/run_all.py R4 hash mismatch: {test_hashes}")
    _req(len(set(demo_hashes)) == 1, f"run_demo.py R4 hash mismatch: {demo_hashes}")

    # 2. Live CLI commands under -s -B -W error
    env = dict(os.environ)
    env["PYTHONPATH"] = str(ALETHEIA)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["LC_ALL"] = "C"

    def _cli(*args: str) -> tuple[int, str, str]:
        proc = subprocess.run(
            [sys.executable, "-s", "-B", "-W", "error", "-m", "aletheia", *args],
            cwd=str(ALETHEIA),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        return proc.returncode, proc.stdout, proc.stderr

    rc_v, out_v, _ = _cli("--version")
    _req(rc_v == 0 and out_v.strip() == "aletheia 1.4.0", f"--version bad: {rc_v} {out_v!r}")

    rc_ac, out_ac, err_ac = _cli("audit-check", ".", "--lean-audit", "--strict-ancestors", "--json")
    _req(rc_ac == 0, f"audit-check failed: rc={rc_ac} err={err_ac} out={out_ac[:400]}")
    ac_obj = loads_strict_json(out_ac, require_object=True)
    _req(ac_obj["passed"] is True, f"audit-check passed=False: {ac_obj['failures']}")

    rc_calc, out_calc, err_calc = _cli("calculus", "--self-test", "--json")
    _req(rc_calc == 0, f"calculus --self-test failed: {err_calc}")
    calc_obj = loads_strict_json(out_calc, allow_float=False, require_object=True)
    _req(calc_obj["passed"] is True, "calculus self-test passed=False")

    # 3. Live AST local-wrapper discovery on untouched warp-drive-pr1 bareiss_gram_gate.py
    _req(PR1_GATE.is_file(), f"missing PR1 gate: {PR1_GATE}")
    pr1_src = PR1_GATE.read_text(encoding="utf-8")
    pr1_tree, pr1_sites = discover_mutant_sites(pr1_src, include_boundaries=True)
    pr1_wrappers = discover_local_refusal_wrappers(pr1_tree)
    _req(pr1_wrappers == {"_req": "require"}, f"expected {{'_req': 'require'}}, got {pr1_wrappers}")
    _req(len(pr1_sites) == 74, f"expected 74 mutants on bareiss_gram_gate.py, got {len(pr1_sites)}")

    return {
        "tests_run_all_4mode_sha256": test_hashes[0],
        "run_demo_4mode_sha256": demo_hashes[0],
        "cli_version": out_v.strip(),
        "audit_check_files_scanned": ac_obj["summary"]["files_scanned"],
        "audit_check_passed": ac_obj["passed"],
        "strict_ancestors_checked_dirs": ac_obj["ancestor_permissions"]["checked_dirs"],
        "pr1_bareiss_wrappers": pr1_wrappers,
        "pr1_bareiss_mutants_discovered": len(pr1_sites),
    }


def _check_security_and_red_team() -> dict[str, Any]:
    # 1. Verify strict JSON / JSONL & ancestor gates block adversarial vectors
    strict_json_attacks_blocked = 0
    for bad in (
        '{"k": 1, "k": 2}',
        '{"a": {"b": 1, "b": 2}}',
        '[{"x": 1, "x": 2}]',
        '{"x": NaN}',
        '{"x": Infinity}',
        '{"x": -Infinity}',
        "",
        "   ",
    ):
        try:
            loads_strict_json(bad)
            _req(False, f"loads_strict_json accepted: {bad!r}")
        except AletheiaError:
            strict_json_attacks_blocked += 1

    try:
        loads_strict_json('{"e": 1e5}', allow_float=False)
        _req(False, "loads_strict_json(allow_float=False) accepted 1e5")
    except AletheiaError:
        strict_json_attacks_blocked += 1

    with tempfile.TemporaryDirectory(prefix="check057_rt_") as td:
        troot = Path(td)
        # JSONL attacks: whitespace-only, blank interior line, trailing blank line, duplicate key, NaN, CRLF
        jsonl_cases = [
            ("ws.jsonl", b"   \n\t\n"),
            ("blank_mid.jsonl", b'{"a":1}\n\n{"b":2}\n'),
            ("dup.jsonl", b'{"a":1,"a":2}\n'),
            ("nan.jsonl", b'{"a":NaN}\n'),
            ("crlf.jsonl", b'{"a":1}\r\n'),
        ]
        jsonl_attacks_blocked = 0
        for name, content in jsonl_cases:
            p = troot / name
            p.write_bytes(content)
            try:
                load_strict_jsonl_file(p)
                _req(False, f"load_strict_jsonl_file accepted {name}")
            except AletheiaError:
                jsonl_attacks_blocked += 1

        # Ancestor dir modes attacks
        anc_cases: list[Any] = [
            [],
            [("/", 0o755), ("//etc", 0o755)],
            [("/", 0o755), ("/etc", 0o755), ("/etc/warp/keys", 0o700)],
            [("/", 0o755), ("/etc", False)],
            [("/", 0o755), ("/etc", 0o775)],
            [("/", 0o755), ("/etc", 0o757)],
            [("/", 0o755), ("/etc\n/warp", 0o755)],
            [("/", 0o755), ("/etc/../var", 0o755)],
            [("/etc", 0o755)],
        ]
        anc_attacks_blocked = 0
        for ch in anc_cases:
            res = verify_ancestor_dir_modes(ch)
            _req(res["passed"] is False, f"verify_ancestor_dir_modes accepted {ch!r}")
            anc_attacks_blocked += 1

        # ------------------------------------------------------------------
        # RED-TEAM DEFECT 1 [HIGH]: CS-12 _TRAILING_NEWLINE_DIGEST_RE misses
        # lowercase `r'^[0-9a-f]{64}$'` pattern (the exact warp-drive / test_14 regex!)
        # ------------------------------------------------------------------
        ws_cs12 = troot / "ws_cs12_only_regex"
        init_workspace(ws_cs12, domain="systems")
        (ws_cs12 / "probes" / "systems" / "sha_re.py").write_text(
            "import re\nSHA256_RE = re." + "compile(r'^[0-9a-f]{64}$')\nCOMMIT40_RE = re." + "compile(r'^[0-9a-f]{40}$')\n",
            encoding="utf-8",
        )
        diag_only_re = diagnose_expedition(ws_cs12)
        cs12_pat = [p for p in diag_only_re["patterns"] if p["id"] == "CS-12"][0]
        defect1_cs12_misses_lowercase_hex_re = cs12_pat["status"] != "ALERT"

        # ------------------------------------------------------------------
        # RED-TEAM DEFECT 2 [MEDIUM]: discover_local_refusal_wrappers flags
        # non-refusal `if not x: return None` utility helpers as `"require"` wrappers
        # ------------------------------------------------------------------
        util_src = (
            "def normalize_opt(x):\n"
            "    if not x:\n"
            "        return None\n"
            "    return x.strip()\n"
        )
        util_wrappers = discover_local_refusal_wrappers(ast.parse(util_src))
        defect2_wrapper_fp_return_none = "normalize_opt" in util_wrappers

        # ------------------------------------------------------------------
        # RED-TEAM DEFECT 3 [MEDIUM]: Factual errors in Case Study V
        # (AUDIT-063R2 had 18/18 controls & CTRL-BYPASS-6 regressed_control
        # promotion, NOT 17/17 & "unauthenticated split leak")
        # ------------------------------------------------------------------
        cs5_text = (ALETHEIA / "evidence" / "symbiosis-round6-warp-drive-case-study.md").read_text(encoding="utf-8")
        defect3_case_study_factual_err = (
            "17/17 adversarial controls" in cs5_text or "unauthenticated split leak" in cs5_text
        )

        # ------------------------------------------------------------------
        # RED-TEAM DEFECT 4 [LOW]: Stale v1.3 CLI reference in spec/LAWS_AND_GATES.md:4
        # ------------------------------------------------------------------
        spec_text = (ALETHEIA / "spec" / "LAWS_AND_GATES.md").read_text(encoding="utf-8")
        defect4_stale_spec_v13 = "aletheia` v1.3 CLI" in spec_text or "aletheia v1.3 CLI" in spec_text

    defects = {
        "DEFECT-01_cs12_regex_misses_lowercase_hex_dollar": {
            "active": defect1_cs12_misses_lowercase_hex_re,
            "cs12_status_on_lowercase_hex_re": cs12_pat["status"],
            "cs12_risk_score": cs12_pat["risk_score"],
        },
        "DEFECT-02_local_wrapper_fp_on_return_none_helper": {
            "active": defect2_wrapper_fp_return_none,
            "detected_on_normalize_opt": util_wrappers,
        },
        "DEFECT-03_case_study_v_audit063r2_factual_error": {
            "active": defect3_case_study_factual_err,
        },
        "DEFECT-04_stale_v13_in_spec_laws_and_gates_l4": {
            "active": defect4_stale_spec_v13,
        },
    }
    return {
        "strict_json_attacks_blocked": strict_json_attacks_blocked,
        "jsonl_attacks_blocked": jsonl_attacks_blocked,
        "ancestor_attacks_blocked": anc_attacks_blocked,
        "active_defect_count": sum(1 for d in defects.values() if d["active"]),
        "defects": defects,
    }


def main() -> int:
    report = {
        "check_id": "check_057_audit067_aletheia_v140",
        "git_and_versions": _check_git_and_versions(),
        "r4_and_cli": _check_r4_and_cli(),
        "security_and_red_team": _check_security_and_red_team(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
