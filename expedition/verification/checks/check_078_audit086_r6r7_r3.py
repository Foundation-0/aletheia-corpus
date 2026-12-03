"""Independent zero-shared-code SymPy + git-archive + adversarial verifier for AUDIT-086 (Arm R10-3).

Verifies symbiosis/round10/arm3-gates-r6r7-cli/ independently using:
  1. Direct read-only git rev-parse & SHA-256 verification of all 5 aletheia-live refs
     and all 8 Round-10 portal files + verbatim anchors.
  2. Live read-only git-archive verification of key empirical claims on aa471867 (PR#7)
     and aa920b1a (PR#8): 3-mode R4 tests/run_all.py hashes, stale cc8c3b8 SHA in pr_8.md,
     PR#7 B4 raw-string edge case r#"has " quote"#, al#5 #1/#4/#5/#10/#13 reproducers.
  3. Zero-shared-code SymPy exact rational verification of Record B 3734/5, Gate-8
     col(Phi) orthogonal projection (sin^2(theta)=4/5, orthogonality & Pythagorean 0).
  4. Adversarial red-teaming of aletheia_r6r7_r3_gate_audit.py.

Zero floats in emitted JSON. Zero bare asserts. Deterministic across -B / -O -B / -B -W error.
Strictly read-only on all external/staged artifacts.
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

import sympy as sp

EXPEDITION_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ROUND10_ROOT = EXPEDITION_ROOT / "symbiosis" / "round10"
ARM3_DIR = ROUND10_ROOT / "arm3-gates-r6r7-cli"
PORTALS_DIR = ROUND10_ROOT / "portals" / "aletheia"
ALETHEIA_LIVE = ROUND10_ROOT / "repos" / "aletheia-live"

if str(ARM3_DIR) not in sys.path:
    sys.path.insert(0, str(ARM3_DIR))

import aletheia_r6r7_r3_gate_audit as gmod  # noqa: E402


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK_078_ASSERTION_FAILED: {msg}")


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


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


def verify_refs_portals_and_live_empirical() -> dict[str, Any]:
    # 1. Verify all 5 git refs directly via git rev-parse
    for ref, exp_sha in gmod.PINNED_ALETHEIA_LIVE_REFS.items():
        p = subprocess.run(["git", "-C", str(ALETHEIA_LIVE), "rev-parse", ref], capture_output=True, text=True, check=False)
        _req(p.returncode == 0 and p.stdout.strip() == exp_sha, f"ref {ref} mismatch: {p.stdout.strip()}")

    # Confirm stale cc8c3b8 does NOT exist in aletheia-live while pr_8.md cites it
    p_stale = subprocess.run(["git", "-C", str(ALETHEIA_LIVE), "cat-file", "-t", "cc8c3b8"], capture_output=True, text=True, check=False)
    _req(p_stale.returncode != 0, "expected cc8c3b8 to not exist in aletheia-live")
    _req("`cc8c3b8`" in (PORTALS_DIR / "pr_8.md").read_text(encoding="utf-8"), "pr_8.md missing cc8c3b8")

    # 2. Verify all 8 portal files & anchors
    for rel, exp_sha in gmod.PINNED_PORTAL_SHA256.items():
        fp = PORTALS_DIR / rel
        _req(fp.is_file(), f"missing portal {rel}")
        got = _sha256_file(fp)
        _req(got == exp_sha, f"portal SHA mismatch {rel}: {got} != {exp_sha}")
        txt = fp.read_text(encoding="utf-8")
        for sn in gmod.PORTAL_VERBATIM_ANCHORS.get(rel, ()):
            _req(sn in txt, f"missing anchor in {rel}: {sn}")

    # Count actual table rows in issue_4.md (table under "## 1. Sentences to change" or main table)
    i4_lines = (PORTALS_DIR / "issue_4.md").read_text(encoding="utf-8").splitlines()
    i4_table_rows = [ln for ln in i4_lines if ln.startswith("| `") or ln.startswith("| AUDIT-") or ln.startswith("| check_")]

    # 3. Live read-only git-archive verification on aa471867 & aa920b1a
    pr7_run_sha = ""
    pr8_run_sha = ""
    raw_string_errs: list[str] = []
    schema_dollar_count = 0
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        for tag, sha in (("pr7", "aa471867b21a0645c3290dea55c46b9732765ae9"), ("pr8", "aa920b1a908b3131c6eb3116f2e9ba21bccd0834")):
            out_dir = td_path / tag
            out_dir.mkdir()
            tar_p = subprocess.run(["git", "-C", str(ALETHEIA_LIVE), "archive", sha], capture_output=True, check=False)
            _req(tar_p.returncode == 0, f"git archive {tag} failed")
            ext_p = subprocess.run(["tar", "-xf", "-", "-C", str(out_dir)], input=tar_p.stdout, capture_output=True, check=False)
            _req(ext_p.returncode == 0, f"tar extract {tag} failed")
            run_p = subprocess.run(
                [sys.executable, "-I", "-B", str(out_dir / "tests" / "run_all.py")],
                cwd=str(out_dir),
                capture_output=True,
                check=False,
            )
            _req(run_p.returncode == 0, f"run_all.py {tag} failed: {run_p.stderr.decode('utf-8', 'replace')}")
            h = hashlib.sha256(run_p.stdout).hexdigest()
            if tag == "pr7":
                pr7_run_sha = h
                # Verify PR#7 B4 raw string edge case r#"has " quote"# directly
                probe_code = (
                    "import sys; sys.path.insert(0, '.'); "
                    "from aletheia.audit_check import _strip_lean4_with_report; "
                    "stripped, errs = _strip_lean4_with_report('def s := r#\"has \" quote\"#'); "
                    "import json; print(json.dumps({'errs': errs}))"
                )
                rp = subprocess.run([sys.executable, "-I", "-B", "-c", probe_code], cwd=str(out_dir), capture_output=True, text=True, check=False)
                _req(rp.returncode == 0, f"raw-string probe failed: {rp.stderr}")
                raw_string_errs = json.loads(rp.stdout)["errs"]
                # Count $-ending regexes in schemas/*.json (finding #5)
                for spath in sorted((out_dir / "schemas").glob("*.json")):
                    sdata = json.loads(spath.read_text(encoding="utf-8"))
                    def _count_pat(obj: Any) -> int:
                        c = 0
                        if isinstance(obj, dict):
                            for k, v in obj.items():
                                if k == "pattern" and isinstance(v, str) and v.endswith("$") and not v.endswith("(?!\\n)$"):
                                    c += 1
                                c += _count_pat(v)
                        elif isinstance(obj, list):
                            for it in obj:
                                c += _count_pat(it)
                        return c
                    schema_dollar_count += _count_pat(sdata)
            else:
                pr8_run_sha = h

    _req(pr7_run_sha == "1a1c0035cdcf3795d8e017a0358bc8785e054dc049f9c0362b181ad290fa9f53", f"pr7 run_all sha mismatch: {pr7_run_sha}")
    _req(pr8_run_sha == "27a6df31d8b079f2a71abe3a7cdd5493c1261e1e855e0c9d05e7f2141880ac32", f"pr8 run_all sha mismatch: {pr8_run_sha}")
    _req(any(isinstance(e, dict) and e.get("code") == "LEAN4_UNTERMINATED_STRING" for e in raw_string_errs), f"expected LEAN4_UNTERMINATED_STRING, got {raw_string_errs}")
    _req(schema_dollar_count == 12, f"expected 12 $-ending regexes, got {schema_dollar_count}")

    # 4. Verify live cert == disk cert
    cert_disk = json.loads((ARM3_DIR / "aletheia_r6r7_r3_certificate.json").read_text(encoding="utf-8"))
    _check_no_floats(cert_disk, "cert_disk")
    cert_live = gmod.run_full_audit(standalone=False, round10_root=ROUND10_ROOT)
    cert_standalone = gmod.run_full_audit(standalone=True)
    _check_no_floats(cert_live, "cert_live")
    _check_no_floats(cert_standalone, "cert_standalone")
    _req(cert_disk == cert_live, "cert_live diverges from disk")

    return {
        "refs_verified": len(gmod.PINNED_ALETHEIA_LIVE_REFS),
        "portals_verified": len(gmod.PINNED_PORTAL_SHA256),
        "pr7_run_all_sha256": pr7_run_sha,
        "pr8_run_all_sha256": pr8_run_sha,
        "pr8_cc8c3b8_nonexistent_confirmed": True,
        "pr7_b4_raw_string_false_positive_confirmed": True,
        "schema_dollar_regex_count": schema_dollar_count,
        "issue4_data_rows_observed": len(i4_table_rows),
        "live_cert_sha256": cert_live["certificate_sha256"],
        "standalone_cert_sha256": cert_standalone["certificate_sha256"],
    }


def verify_math_sympy(cert: dict[str, Any]) -> dict[str, Any]:
    # Record B squared norm: 27^2 + 4^2 + (3/5)^2 + (6/5)^2 = 3734/5
    sq = sp.Rational(27) ** 2 + sp.Rational(4) ** 2 + sp.Rational(3, 5) ** 2 + sp.Rational(6, 5) ** 2
    _req(sq == sp.Rational(3734, 5), f"Record B norm {sq} != 3734/5")

    # Gate-8 subspace latch via SymPy exact projection P = Phi_ind (Phi_ind^T Phi_ind)^{-1} Phi_ind^T
    phi = sp.Matrix([[1, 0, 2], [0, 1, 3], [0, 0, 0], [0, 0, 0]])
    _, pivots = phi.rref()
    phi_ind = phi[:, list(pivots)]
    proj = phi_ind * (phi_ind.T * phi_ind).inv() * phi_ind.T
    a_ob = sp.Matrix([1, 0, 2, 0])
    a_par = proj * a_ob
    a_perp = a_ob - a_par
    sin2 = sp.Rational(a_perp.dot(a_perp), a_ob.dot(a_ob))
    _req(a_par.dot(a_perp) == 0 and sin2 == sp.Rational(4, 5), f"Gate-8 oblique mismatch: {sin2}")

    # Verify non-orthogonal column basis too (extra SymPy cross-check against gmod!)
    phi_nonorth = [["1", "1", "0", "0"], ["0", "1", "1", "0"], ["1", "2", "1", "0"]]
    a_vec = ["1", "0", "0", "2"]
    g_res = gmod.certify_gate8_subspace_latch(phi_nonorth, a_vec, "5", "2")
    p2 = sp.Matrix([[1, 0, 1], [1, 1, 2], [0, 1, 1], [0, 0, 0]])
    _, piv2 = p2.rref()
    pi2 = p2[:, list(piv2)]
    pr2 = pi2 * (pi2.T * pi2).inv() * pi2.T
    av2 = sp.Matrix([1, 0, 0, 2])
    ap2 = av2 - pr2 * av2
    sin2_2 = sp.Rational(ap2.dot(ap2), av2.dot(av2))
    _req(g_res["phi_rank"] == 2 and g_res["sin2_theta_attenuation"] == f"{sin2_2.p}/{sin2_2.q}", f"nonorth Gate-8 mismatch: {g_res} vs {sin2_2}")

    return {
        "record_b_sq_norm": "3734/5",
        "gate8_oblique_sin2": "4/5",
        "gate8_nonorth_extra_sin2": f"{sin2_2.p}/{sin2_2.q}",
    }


def run_adversarial_red_team() -> dict[str, Any]:
    bypasses: list[dict[str, Any]] = []

    # Probe 1 (R6R7-BUG-01 [HIGH]): Blind audit vector a in col(Phi) (sin^2(theta)==0) returns WITHIN_POSTFIT_BUDGET & halt=False!
    phi = [["1", "0", "0", "0"], ["0", "1", "0", "0"], ["2", "3", "0", "0"]]
    r1 = gmod.certify_gate8_subspace_latch(phi, ["3", "4", "0", "0"], "1", "2")
    if r1["sin2_theta_attenuation"] == "0" and (r1["halt"] is False or r1["decision"] == "WITHIN_POSTFIT_BUDGET"):
        bypasses.append(
            {
                "id": "R6R7-BUG-01",
                "severity": "HIGH",
                "target": "aletheia_r6r7_r3_gate_audit.certify_gate8_subspace_latch (L736-745, L818)",
                "detail": "Audit vector wholly inside col(Phi) (sin^2(theta)==0, zero post-fit visibility!) returns decision='WITHIN_POSTFIT_BUDGET' and halt=False, violating aletheia#3 sec 8 ('An alarm that clears after adaptation is not evidence that the gap closed').",
                "observed": r1,
            }
        )

    # Probe 2 (R6R7-BUG-02 [MED]): certify_two_direction_r3 certifies passed=True on unmutated noop copy of rejected_case & duplicate labels!
    sha_ok = "a" * 64
    accepted = {"require_multi_oracle": True, "oracle_verdict": "VERIFIED", "artifact_sha256": sha_ok, "score_int": 1}
    rejected = {"require_multi_oracle": True, "oracle_verdict": "FAILED", "artifact_sha256": sha_ok, "score_int": 1}
    try:
        r2 = gmod.certify_two_direction_r3(
            gmod.hardened_r3_multi_oracle_gate,
            accepted,
            rejected,
            [("dup_lbl", {**accepted, "require_multi_oracle": 1}), ("dup_lbl", {**accepted, "score_int": "1"})],
            [("noop_unmutated_rejected", dict(rejected))],
        )
        if r2["passed"] is True:
            bypasses.append(
                {
                    "id": "R6R7-BUG-02",
                    "severity": "MED",
                    "target": "aletheia_r6r7_r3_gate_audit.certify_two_direction_r3 (L467-506)",
                    "detail": "Accepts unmutated noop copy of rejected_case in Direction (ii) AND duplicate labels in Direction (i), certifying passed=True without testing any real Direction (ii) re-spelling.",
                    "observed": r2,
                }
            )
    except ValueError:
        pass

    # Probe 3 (R6R7-BUG-03 [LOW]): issue_4 row count drift ("16_sentence_corrections" vs actual 17 table rows in issue_4.md)
    i4_text = (PORTALS_DIR / "issue_4.md").read_text(encoding="utf-8")
    # Count rows in the main "Sentences to change" table (lines between "| Target" and next "## ")
    sec_start = i4_text.find("| Place |")
    if sec_start == -1:
        sec_start = i4_text.find("|---|")
    sec_end = i4_text.find("\n## ", sec_start)
    table_block = i4_text[sec_start:sec_end] if sec_start != -1 and sec_end != -1 else ""
    actual_i4_rows = sum(
        1 for ln in table_block.splitlines()
        if ln.startswith("|") and not ln.startswith("|---") and not ln.startswith("| ---") and not ln.startswith("| Place") and not ln.startswith("| File")
    )
    mat = gmod.build_v15_v20_integration_matrix()
    i4_entry = [c for c in mat["companion_sources"] if c["ref"] == "aletheia#4"][0]
    if actual_i4_rows == 17 and "16_sentence_corrections" in i4_entry["scope"]:
        bypasses.append(
            {
                "id": "R6R7-BUG-03",
                "severity": "LOW",
                "target": "aletheia_r6r7_r3_gate_audit.build_v15_v20_integration_matrix (L976) & REPORT (L168)",
                "detail": f"Says '16_sentence_corrections' for aletheia#4, whereas issue_4.md main table contains {actual_i4_rows} rows (matching ROUND10_PORTALS.md & AUDIT-085).",
                "observed_scope": i4_entry["scope"],
                "actual_issue4_rows": actual_i4_rows,
            }
        )

    # Fresh extra boundary probes (AUDIT-086R adversarial battery)
    extra_probes: dict[str, bool] = {}

    def _expect_val_err(fn: Any, expected_msg: str) -> bool:
        try:
            fn()
        except ValueError as exc:
            return str(exc) == expected_msg
        return False

    # E1: Blind audit vector in col(Phi) returns BLIND_AUDIT_IN_COL_PHI + halt=True even with residual=0!
    r_blind0 = gmod.certify_gate8_subspace_latch(phi, ["3", "4", "0", "0"], "0", "2")
    extra_probes["E1_blind_in_col_zero_residual_halts"] = (
        r_blind0["decision"] == "BLIND_AUDIT_IN_COL_PHI"
        and r_blind0["halt"] is True
        and r_blind0["sin2_theta_attenuation"] == "0"
    )

    # E2: Blind audit vector in non-orthogonal col(Phi) span (col1 + col2 = [1, 2, 1, 0]) also halts BLIND_AUDIT_IN_COL_PHI
    phi_nonorth = [["1", "1", "0", "0"], ["0", "1", "1", "0"]]
    r_blind_no = gmod.certify_gate8_subspace_latch(phi_nonorth, ["1", "2", "1", "0"], "0", "1")
    extra_probes["E2_nonorth_blind_in_col_halts"] = (
        r_blind_no["decision"] == "BLIND_AUDIT_IN_COL_PHI"
        and r_blind_no["halt"] is True
        and r_blind_no["phi_rank"] == 2
        and r_blind_no["surviving_independent_audits"] == 2
    )

    # E3: Exact post-fit budget boundary (res_q == (m - rank)*s2) with nonzero perp passes WITHIN_POSTFIT_BUDGET
    r_bdry = gmod.certify_gate8_subspace_latch(phi, ["1", "0", "2", "0"], "4", "2")
    extra_probes["E3_exact_budget_boundary_nonzero_perp_passes"] = (
        r_bdry["decision"] == "WITHIN_POSTFIT_BUDGET"
        and r_bdry["halt"] is False
    )

    # E4: Note D respelling ({**rejected, "require_multi_oracle": 1}) is NOT falsely flagged as noop (1 != True)
    r_noted_ok = gmod.certify_two_direction_r3(
        gmod.hardened_r3_multi_oracle_gate,
        accepted,
        rejected,
        [("dir1_int1", {**accepted, "require_multi_oracle": 1})],
        [("dir2_int1", {**rejected, "require_multi_oracle": 1})],
    )
    extra_probes["E4_note_d_int1_vs_bool_true_not_noop"] = r_noted_ok["passed"] is True

    # E5: Noop in Direction (i) rejected with R3_NOOP_DIR1_CASE
    extra_probes["E5_dir1_noop_rejected"] = _expect_val_err(
        lambda: gmod.certify_two_direction_r3(
            gmod.hardened_r3_multi_oracle_gate,
            accepted,
            rejected,
            [("dir1_noop", dict(accepted))],
            [("dir2_int1", {**rejected, "require_multi_oracle": 1})],
        ),
        "R3_NOOP_DIR1_CASE",
    )

    # E6: Noop in Direction (ii) rejected with R3_NOOP_DIR2_CASE
    extra_probes["E6_dir2_noop_rejected"] = _expect_val_err(
        lambda: gmod.certify_two_direction_r3(
            gmod.hardened_r3_multi_oracle_gate,
            accepted,
            rejected,
            [("dir1_int1", {**accepted, "require_multi_oracle": 1})],
            [("dir2_noop", dict(rejected))],
        ),
        "R3_NOOP_DIR2_CASE",
    )

    # E7: Case-insensitive duplicate label ACROSS dir1 & dir2 rejected with R3_DUPLICATE_LABEL
    extra_probes["E7_cross_dir_case_insensitive_dup_rejected"] = _expect_val_err(
        lambda: gmod.certify_two_direction_r3(
            gmod.hardened_r3_multi_oracle_gate,
            accepted,
            rejected,
            [("Same_Label", {**accepted, "require_multi_oracle": 1})],
            [("same_label", {**rejected, "require_multi_oracle": 1})],
        ),
        "R3_DUPLICATE_LABEL",
    )

    # E8: Nested typed equality preserves [True] != [1] while catching [1] == [1]
    extra_probes["E8_strict_typed_equal_nested"] = (
        gmod._strict_typed_equal({"a": [True, (1,)]}, {"a": [True, (1,)]}) is True
        and gmod._strict_typed_equal({"a": [True, (1,)]}, {"a": [1, (1,)]}) is False
        and gmod._strict_typed_equal({"a": [1]}, {"a": [1.0]}) is False
    )

    # E9: Integration matrix & report both carry exact 17 sentence corrections for aletheia#4
    rep_text = (ARM3_DIR / "ALETHEIA_R6R7_CLI_AUDIT_REPORT.md").read_text(encoding="utf-8")
    extra_probes["E9_issue4_17_corrections_synced"] = (
        "17_sentence_corrections" in i4_entry["scope"]
        and "`17` sentence corrections" in rep_text
    )

    for pname, ok in extra_probes.items():
        if not ok:
            bypasses.append({"id": f"EXTRA_{pname}", "severity": "HIGH", "detail": f"Extra probe {pname} failed"})

    return {
        "bypasses_found": len(bypasses),
        "bypasses": bypasses,
        "extra_probes_passed": sum(1 for v in extra_probes.values() if v),
        "extra_probes_total": len(extra_probes),
        "extra_probes": extra_probes,
    }


def main() -> int:
    cert_live = gmod.run_full_audit(standalone=False, round10_root=ROUND10_ROOT)
    result = {
        "check_id": "check_078_audit086_r6r7_r3",
        "refs_portals_and_empirical": verify_refs_portals_and_live_empirical(),
        "math_sympy": verify_math_sympy(cert_live),
        "red_team": run_adversarial_red_team(),
    }
    _check_no_floats(result, "result")
    sys.stdout.write(json.dumps(result, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
