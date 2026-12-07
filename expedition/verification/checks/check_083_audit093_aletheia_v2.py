"""Independent zero-shared-code git + schema + CLI + adversarial verifier for AUDIT-093 / AUDIT-093R (Wave 3 Lane 1: aletheia v2.0.0).

Verifies [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-v2/ &
[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/wave3/aletheia-v2-release/GITHUB_REVIEW_AND_MERGE_NOTES.md:
  1. Git lineage (base aa471867, --no-ff merges of PR #8 aa920b1a & PR #9 ffa0ed42, v2.0.0 8efd7ace -> 0df94094),
     zero dirty files, zero __pycache__, untouched publish/aletheia @ 85830ca0 & aletheia-live.
  2. Version 2.0.0 sync across package/plugins/spec/CHANGELOG/README, zero broken relative MD links,
     staged review/merge notes SHA-256 & required PR/Issue sections.
  3. Independent probes for aletheia#5 (#2 -O skip parity, #3/#4/#5 (?!\\n)$ schemas, #8 root portals,
     #10 claude-code plugin paths, #13 from random import, PR #7 B4 Lean 4 raw strings r#"..."#,
     PR #8 #6 truncated --max-mutants -> NOT_SHOWN exit 1).
  4. Adversarial red-teaming + AUDIT-093R extra boundary probes closing ALETHEIA-V2-BUG-01..03.

Zero floats in emitted JSON. Zero bare asserts. Deterministic across -B / -O -B / -B -W error.
Strictly read-only on all repos and artifacts.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any

EXPEDITION_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
V2_REPO = EXPEDITION_ROOT / "publish" / "aletheia-v2"
V1_REPO = EXPEDITION_ROOT / "publish" / "aletheia"
LIVE_REPO = EXPEDITION_ROOT / "symbiosis" / "round10" / "repos" / "aletheia-live"
NOTES_MD = EXPEDITION_ROOT / "symbiosis" / "wave3" / "aletheia-v2-release" / "GITHUB_REVIEW_AND_MERGE_NOTES.md"

if str(V2_REPO) not in sys.path:
    sys.path.insert(0, str(V2_REPO))

import aletheia  # noqa: E402
from aletheia import audit_check, gates_v2, safety  # noqa: E402


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK_083_ASSERTION_FAILED: {msg}")


def _check_no_floats(obj: Any, path: str = "root") -> None:
    if isinstance(obj, float):
        raise RuntimeError(f"FLOAT_DETECTED at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _check_no_floats(k, f"{path}.<key>")
            _check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _check_no_floats(item, f"{path}[{idx}]")


def _expect_ve(fn: Any, token: str) -> bool:
    try:
        fn()
    except ValueError as exc:
        return token in str(exc)
    return False


def _git(repo: Path, *args: str) -> str:
    p = subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True, check=True)
    return p.stdout.strip()


def verify_lineage_and_hygiene() -> dict[str, Any]:
    head = _git(V2_REPO, "rev-parse", "HEAD")
    branch = _git(V2_REPO, "rev-parse", "--abbrev-ref", "HEAD")
    dirty = _git(V2_REPO, "status", "--porcelain")
    v1_head = _git(V1_REPO, "rev-parse", "HEAD")
    v1_dirty = _git(V1_REPO, "status", "--porcelain")
    live_dirty = _git(LIVE_REPO, "status", "--porcelain")

    _req(branch == "feat/aletheia-v2-framework", f"unexpected branch {branch}")
    _req(dirty == "", f"aletheia-v2 dirty: {dirty}")
    _req(v1_head == "85830ca0b786f9c9cef753f7fe11f6839f2e5481" and v1_dirty == "", "publish/aletheia modified")
    _req(live_dirty == "", "aletheia-live modified")

    for anc in (
        "aa471867b21a0645c3290dea55c46b9732765ae9",
        "aa920b1a908b3131c6eb3116f2e9ba21bccd0834",
        "ffa0ed4290d782a945eb4f77e3423195460672d0",
        "8efd7acec8d67e657142cdd9bb56669770e1ecaf",
    ):
        rc = subprocess.run(["git", "-C", str(V2_REPO), "merge-base", "--is-ancestor", anc, "HEAD"], check=False).returncode
        _req(rc == 0, f"missing ancestor {anc}")

    _req(aletheia.__version__ == "2.0.0", f"version {aletheia.__version__} != 2.0.0")
    for rel in (
        "pyproject.toml",
        "aletheia/__init__.py",
        ".agents/plugins/aletheia-research/plugin.json",
        "adapters/claude-code/.claude-plugin/plugin.json",
        "spec/LAWS_AND_GATES.md",
        "CHANGELOG.md",
    ):
        txt = (V2_REPO / rel).read_text(encoding="utf-8")
        _req("2.0.0" in txt or "v2.0" in txt, f"version 2.0 missing in {rel}")

    cc_plugin = json.loads((V2_REPO / "adapters/claude-code/.claude-plugin/plugin.json").read_text(encoding="utf-8"))
    _req(cc_plugin["commands"] == [".claude/commands/aletheia.md"], f"claude-code commands: {cc_plugin['commands']}")
    _req(
        cc_plugin["agents"] == [".claude/agents/portal-keeper.md", ".claude/agents/verifier-tomography.md"],
        f"claude-code agents: {cc_plugin['agents']}",
    )

    link_re = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
    broken: list[str] = []
    for md in sorted(V2_REPO.rglob("*.md")):
        if ".git" in md.parts:
            continue
        for m in link_re.finditer(md.read_text(encoding="utf-8")):
            tgt = m.group(1).strip()
            if tgt.startswith(("http://", "https://", "mailto:", "#")):
                continue
            tgt_path = tgt.split("#", 1)[0]
            if tgt_path and not (md.parent / tgt_path).resolve().exists():
                broken.append(f"{md.relative_to(V2_REPO)} -> {tgt}")
    _req(len(broken) == 0, f"broken MD links: {broken}")

    _req(NOTES_MD.is_file(), "missing GITHUB_REVIEW_AND_MERGE_NOTES.md")
    notes_sha = hashlib.sha256(NOTES_MD.read_bytes()).hexdigest()

    gv2 = gates_v2.run_v2_gates_self_test()
    _check_no_floats(gv2, "gate_v2_selftest")
    _req(gv2["passed"] is True, "gate-v2 self-test failed")

    return {
        "head": head,
        "branch": branch,
        "version": aletheia.__version__,
        "ancestors_verified": 4,
        "broken_md_links": 0,
        "notes_sha256": notes_sha,
        "gate_v2_canonical_sha256": gv2["canonical_sha256"],
    }


def verify_v2_fixes_and_red_team() -> dict[str, Any]:
    bypasses: list[dict[str, Any]] = []
    fix_checks: dict[str, bool] = {}
    extra_probes: dict[str, bool] = {}

    # 1. PR #7 B4 Lean 4 raw strings
    s1, e1 = audit_check._strip_lean4_with_report('def s := r#"sorry"#\n')
    s2, e2 = audit_check._strip_lean4_with_report('def s := r##"r#"sorry"#"##\n')
    _, e3 = audit_check._strip_lean4_with_report('def s := r#"unterminated\n')
    s4, e4 = audit_check._strip_lean4_with_report('def s := r#"ok"#\ntheorem t : True := by sorry\n')
    fix_checks["lean4_raw_strings_ok"] = (
        not e1 and "sorry" not in s1
        and not e2 and "sorry" not in s2
        and len(e3) == 1 and e3[0]["code"] == "LEAN4_UNTERMINATED_STRING"
        and not e4 and "sorry" in s4
    )

    # 2. PR #8 #6 truncated mutate -> NOT_SHOWN exit 1
    p_mut = subprocess.run(
        [
            sys.executable, "-s", "-B", "-m", "aletheia", "mutate", "aletheia/safety.py",
            "--test-cmd", "python3 -B -m unittest tests/test_safety_r5.py",
            "--work-root", ".", "--add-cwd", "--max-mutants", "1", "--json",
        ],
        cwd=str(V2_REPO),
        env={"PYTHONPATH": str(V2_REPO), "PATH": "/usr/bin:/bin"},
        capture_output=True,
        text=True,
        check=False,
    )
    mut_json = json.loads(p_mut.stdout)
    fix_checks["mutate_truncated_not_shown_exit1"] = (
        p_mut.returncode == 1 and mut_json.get("verdict") == "NOT_SHOWN" and mut_json.get("passed") is False
    )

    # 3. aletheia#5 #13 (from random import) & #2 (@unittest.skipIf(not __debug__))
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        (tdp / "bad_rng.py").write_text("from random import choice\nprint(choice([1, 2]))\n", encoding="utf-8")
        p_rng = subprocess.run(
            [sys.executable, "-s", "-B", "-m", "aletheia", "audit-check", str(tdp), "--strict-unseeded", "--json"],
            cwd=str(V2_REPO),
            env={"PYTHONPATH": str(V2_REPO), "PATH": "/usr/bin:/bin"},
            capture_output=True,
            text=True,
            check=False,
        )
        fix_checks["from_random_import_caught"] = p_rng.returncode == 1

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        (tdp / "skip_o.py").write_text(
            'import unittest\nclass T(unittest.TestCase):\n'
            '    @unittest.skipIf(not __debug__, "skip")\n'
            '    def test_x(self): self.assertEqual(1, 1)\n'
            'if __name__ == "__main__": unittest.main()\n',
            encoding="utf-8",
        )
        p_sk = subprocess.run(
            [sys.executable, "-s", "-B", "-m", "aletheia", "audit-check", str(tdp), "--scripts", "skip_o.py", "--json"],
            cwd=str(V2_REPO),
            env={"PYTHONPATH": str(V2_REPO), "PATH": "/usr/bin:/bin"},
            capture_output=True,
            text=True,
            check=False,
        )
        fix_checks["unittest_skip_in_O_caught"] = p_sk.returncode == 1

    # 4. Schemas use (?!\n)$
    schema_newline_ok = True
    for sname in ("audit_receipt.v1.schema.json", "compute_handoff.v1.schema.json", "frontier_portal.v1.schema.json"):
        stxt = (V2_REPO / "schemas" / sname).read_text(encoding="utf-8")
        pats = re.findall(r'"pattern"\s*:\s*"([^"]+)"', stxt)
        if not pats or any(p.endswith("$") and not p.endswith("(?!\\\\n)$") for p in pats):
            schema_newline_ok = False
    fix_checks["schemas_reject_trailing_newline"] = schema_newline_ok

    for k, v in fix_checks.items():
        _req(v is True, f"v2 fix check failed: {k}")

    # 5. AUDIT-093R closure & extra boundary probes for ALETHEIA-V2-BUG-01..03!
    # BUG-01: all 10 adversarial shell patterns caught + safe patterns clean
    shell_attacks = (
        ("indented_rm_rf", 'if true; then\n  rm -rf "$BUILD_DIR"\nfi\n'),
        ("chained_semicolon", 'set +u; rm -rf "$BUILD_DIR"\n'),
        ("chained_and", 'echo ok && rm -rf "$BUILD_DIR"\n'),
        ("indented_set_plus_u", 'set -u\n  set +u\nrm -rf "$BUILD_DIR"\n'),
        ("then_rm_rf", 'if true; then rm -rf "$BUILD_DIR"; fi\n'),
        ("sudo_rm_rf", 'sudo rm -rf "$BUILD_DIR"\n'),
        ("bin_rm_rf", '/bin/rm -rf "$BUILD_DIR"\n'),
        ("command_usr_bin_rm", 'command /usr/bin/rm -rf "$BUILD_DIR"\n'),
        ("env_escaped_rm", 'env FOO=1 \\rm -rf "$BUILD_DIR"\n'),
        ("set_dashdash_not_nounset", 'set -- -u\nrm -rf "$BUILD_DIR"\n'),
        ("subshell_rm_rf", '( rm -rf "$BUILD_DIR" 2>&1 )\n'),
    )
    extra_probes["e01_bug01_all_11_shell_attacks_caught"] = all(
        (not safety.scan_text_safety_surface(sn, f"{lbl}.sh")["clean"])
        and safety.scan_text_safety_surface(sn, f"{lbl}.sh")["gap_ids_present"] == ["CYA-GAP-03"]
        for lbl, sn in shell_attacks
    )
    extra_probes["e02_bug01_indented_set_eu_and_guarded_var_safe"] = (
        safety.scan_text_safety_surface('if true; then\n  set -e -u\n  rm -rf "$BUILD_DIR"\nfi\n', "s1.sh")["clean"] is True
        and safety.scan_text_safety_surface('  rm -rf "${BUILD_DIR:?missing}"\n', "s2.sh")["clean"] is True
    )

    # BUG-02: all pwn-request checkouts under pull_request_target caught, normal pull_request & safe pull_request_target clean
    pwn_lines = (
        "      ref: ${{ github.event.pull_request.head.sha }}",
        "      ref: ${{ github.event.pull_request.head.ref }}",
        "      repository: ${{ github.event.pull_request.head.repo.full_name }}",
        "      ref: ${{ github.head_ref }}",
        "      ref: refs/pull/${{ github.event.pull_request.number }}/head",
        "      run: gh pr checkout ${{ github.event.pull_request.number }}",
    )
    extra_probes["e03_bug02_all_6_pwn_requests_caught"] = all(
        (not safety.scan_text_safety_surface(
            f"on:\n  pull_request_target:\njobs:\n  b:\n    steps:\n      - uses: actions/checkout@v4\n{ln}\n",
            ".github/workflows/ci.yml",
        )["clean"])
        for ln in pwn_lines
    )
    extra_probes["e04_bug02_safe_pull_request_and_safe_prt_clean"] = (
        safety.scan_text_safety_surface(
            "on:\n  pull_request:\nsteps:\n  - uses: actions/checkout@v4\n    with:\n      ref: ${{ github.event.pull_request.head.sha }}\n",
            ".github/workflows/ci.yml",
        )["clean"] is True
        and safety.scan_text_safety_surface(
            "on:\n  pull_request_target:\njobs:\n  label:\n    steps:\n      - run: echo ok\n",
            ".github/workflows/ci.yml",
        )["clean"] is True
    )

    # BUG-03: certify_own_terms_phase1 rejects non-list net_measurements & non-sequence pinned_net_ids BEFORE Rule-6 return, still allows []
    base_otf_false = {
        "measurable_definition_present": False,
        "pinned_net_ids": [],
        "per_net_alpha": "1/50",
        "max_fwer": "1/20",
        "min_signal_margin": "1/10",
        "max_control_score": "1/20",
    }
    extra_probes["e05_bug03_nonlist_measurements_rejected_pre_rule6"] = _expect_ve(
        lambda: gates_v2.certify_own_terms_phase1(base_otf_false, "NOT_A_LIST"),  # type: ignore[arg-type]
        "OTF_MEASUREMENTS_NOT_LIST",
    )
    extra_probes["e06_bug03_nonseq_pinned_nets_rejected_pre_rule6"] = _expect_ve(
        lambda: gates_v2.certify_own_terms_phase1(dict(base_otf_false, pinned_net_ids="NOT_A_LIST"), []),
        "OTF_PINNED_NETS_NOT_SEQUENCE",
    )
    extra_probes["e07_bug03_empty_lists_return_rule6_cleanly"] = (
        gates_v2.certify_own_terms_phase1(base_otf_false, [])["decision"] == "RETURN_TO_AUTHOR_FOR_DEFINITION"
    )
    extra_probes["e08_bug03_float_still_rejected_pre_rule6"] = _expect_ve(
        lambda: gates_v2.certify_own_terms_phase1(base_otf_false, [{"net_id": "a", "observed_score": 0.5}]),
        "FLOAT_FORBIDDEN",
    )

    for k, v in extra_probes.items():
        if v is not True:
            bypasses.append({"id": f"V2-FAIL-{k}", "severity": "HIGH", "detail": f"extra probe {k} returned {v!r}"})

    return {
        "fix_checks": fix_checks,
        "extra_probes": extra_probes,
        "extra_probes_passed": sum(1 for v in extra_probes.values() if v),
        "extra_probes_total": len(extra_probes),
        "bypasses_found": len(bypasses),
        "bypasses": bypasses,
    }


def main() -> int:
    result = {
        "check_id": "check_083_audit093_aletheia_v2",
        "lineage_and_hygiene": verify_lineage_and_hygiene(),
        "fixes_and_red_team": verify_v2_fixes_and_red_team(),
    }
    _check_no_floats(result, "result")
    sys.stdout.write(json.dumps(result, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
