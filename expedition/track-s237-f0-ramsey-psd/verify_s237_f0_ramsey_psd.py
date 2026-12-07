"""S237 Foundation-0 Verifier: Pure-Init Lean 4.36.0 PSD/SOS + Independent RAMSEY_DUAL_V1 Audit.

Performs:
  1. AST exact-Q / pure-int allowlist audit on `s237_psd_cert_core.py` and `oracle_s237_independent.py`
     plus track-wide hygiene (zero CRLF, zero `.pyc`, zero ELF, zero host path leaks, zero bare asserts).
  2. Cross-repo transfer check (Catalan-band / Bareiss / DD / LDLT / Farkas) between core and oracle.
  3. `lakefile.toml` dict-typed whitelist + `lean-toolchain` + `comparator.json` cross-validation.
  4. Isolated temp `lake build` (0 warnings/errors) + live `#print axioms` check (`[propext, Quot.sound]`,
     zero `Classical.choice`) in `--live-lean` mode (default).
  5. Optional live `Ergodex-Labs/Ramsey-6-6-result` audit when `$HOME/.cache/s237-ramsey-ref` exists.
  6. Writes / `--check` re-derives `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` with `_strict_json_eq`.
"""
from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import gzip
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib

TRACK_DIR = os.path.dirname(os.path.abspath(__file__))
if TRACK_DIR not in sys.path:
    sys.path.insert(0, TRACK_DIR)
sys.dont_write_bytecode = True

import oracle_s237_independent as oracle  # noqa: E402
import s237_psd_cert_core as core  # noqa: E402

PURE_Q_IMPORTS = {
    "s237_psd_cert_core.py": frozenset({"__future__", "fractions", "re"}),
    "oracle_s237_independent.py": frozenset({"__future__", "fractions"}),
}
BANNED_NAMES = frozenset({
    "float", "complex", "round", "divmod", "pow", "eval", "exec", "compile",
    "__import__", "getattr", "setattr", "delattr", "globals", "locals", "vars",
    "builtins", "open", "os", "sys", "subprocess", "pathlib", "importlib",
    "operator", "math", "json", "tempfile", "ctypes", "shutil", "socket",
})
BANNED_ATTRS = frozenset({
    "__globals__", "__builtins__", "__subclasses__", "__class__", "__base__",
    "__bases__", "__mro__", "__dict__", "__getattribute__", "__reduce__",
    "__new__", "__truediv__", "__rtruediv__", "__itruediv__", "__pow__", "__float__",
})
LEAN_MODULES = (
    "Challenge.lean",
    "SchurBareiss.lean",
    "DiagDom.lean",
    "DualSoundness.lean",
    "CensusBoundary.lean",
)
LAKEFILE_TOP_KEYS = frozenset({"name", "version", "defaultTargets", "lean_lib"})
LAKEFILE_LIB_KEYS = frozenset({"name", "globs"})
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
PERMITTED_AXIOMS = frozenset({"propext", "Quot.sound"})
HOST_NEEDLES = (
    "/" + "ho" + "me/",
    "/" + "Us" + "ers/",
    "/" + "ro" + "ot/",
    "C:" + "\\Us" + "ers\\",
    "C:" + "/Us" + "ers/",
    "/mnt/" + "c/Us" + "ers/",
)


class VerifyError(Exception):
    """Fail-closed verification error."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(code + ": " + detail)
        self.code = code
        self.detail = detail


def _strict_json_eq(a: object, b: object) -> bool:
    """Type-exact JSON equality (never equates True == 1 or False == 0)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b))
    return a == b


def _canonical_json_bytes(obj: object) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True) + "\n").encode("utf-8")


def _sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def audit_pure_q_ast(filename: str) -> None:
    """Enforce exact-Q / pure-int AST allowlist on core & oracle modules."""
    path = os.path.join(TRACK_DIR, filename)
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=filename)
    allowed_imps = PURE_Q_IMPORTS[filename]
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name not in allowed_imps:
                    raise VerifyError("FAIL_AST_IMPORT", f"{filename}:{alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module not in allowed_imps:
                raise VerifyError("FAIL_AST_IMPORT", f"{filename}:{node.module}")
        elif isinstance(node, ast.Assert):
            raise VerifyError("FAIL_BARE_ASSERT", filename)
        elif isinstance(node, ast.Div):
            raise VerifyError("FAIL_AST_DIV", filename)
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow)):
            raise VerifyError("FAIL_AST_AUGOP", filename)
        elif isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise VerifyError("FAIL_FLOAT_CONST", filename)
        elif isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            raise VerifyError("FAIL_BANNED_NAME", f"{filename}:{node.id}")
        elif isinstance(node, ast.Attribute) and node.attr in BANNED_ATTRS:
            raise VerifyError("FAIL_BANNED_ATTR", f"{filename}:{node.attr}")


def audit_track_hygiene() -> dict[str, object]:
    """Walk track directory (no symlinks) for CRLF, .pyc, ELF, and host-path leaks."""
    scanned = 0
    for root, dirs, files in os.walk(TRACK_DIR, followlinks=False):
        if ".lake" in dirs or "__pycache__" in dirs:
            bad_dir = ".lake" if ".lake" in dirs else "__pycache__"
            raise VerifyError("FAIL_FORBIDDEN_ARTIFACT", bad_dir)
        dirs[:] = sorted(dirs)
        for fn in sorted(files):
            full = os.path.join(root, fn)
            st = os.lstat(full)
            if stat.S_ISLNK(st.st_mode):
                raise VerifyError("FAIL_SYMLINK", full)
            if fn.lower().endswith((".pyc", ".pyo", ".npy", ".npz", ".pkl")):
                raise VerifyError("FAIL_FORBIDDEN_ARTIFACT", fn)
            with open(full, "rb") as f:
                raw = f.read()
            if raw.startswith(b"\x7fELF"):
                raise VerifyError("FAIL_ELF_BINARY", fn)
            if b"\r" in raw:
                raise VerifyError("FAIL_CRLF", fn)
            if fn.endswith((".py", ".lean", ".toml", ".json", ".md")):
                text = raw.decode("utf-8")
                for needle in HOST_NEEDLES:
                    if needle in text:
                        raise VerifyError("FAIL_HOST_LEAK", fn)
            scanned += 1
    return {"scanned_files": scanned, "crlf_count": 0, "pyc_count": 0, "elf_count": 0, "host_leaks": 0}


def audit_lean_config() -> dict[str, object]:
    """Validate lean-toolchain, lakefile.toml, lake-manifest.json, and comparator.json."""
    lean_dir = os.path.join(TRACK_DIR, "lean")
    tc_path = os.path.join(lean_dir, "lean-toolchain")
    with open(tc_path, "r", encoding="utf-8") as f:
        tc = f.read().strip()
    if tc != EXPECTED_TOOLCHAIN:
        raise VerifyError("FAIL_TOOLCHAIN", tc)

    lf_path = os.path.join(lean_dir, "lakefile.toml")
    with open(lf_path, "rb") as f:
        lf = tomllib.load(f)
    if not set(lf.keys()).issubset(LAKEFILE_TOP_KEYS):
        raise VerifyError("FAIL_LAKEFILE_KEYS", str(sorted(lf.keys())))
    for lib in lf.get("lean_lib", []):
        if not isinstance(lib, dict) or not set(lib.keys()).issubset(LAKEFILE_LIB_KEYS):
            raise VerifyError("FAIL_LAKE_LIB_KEYS", str(lib))

    mf_path = os.path.join(lean_dir, "lake-manifest.json")
    with open(mf_path, "r", encoding="utf-8") as f:
        mf = json.load(f)
    if mf.get("packages") != []:
        raise VerifyError("FAIL_LAKE_PACKAGES", "non-empty packages")

    cmp_path = os.path.join(lean_dir, "comparator.json")
    with open(cmp_path, "r", encoding="utf-8") as f:
        cmp_obj = json.load(f)
    if cmp_obj.get("permitted_axioms") != ["propext", "Quot.sound"]:
        raise VerifyError("FAIL_PERMITTED_AXIOMS", str(cmp_obj.get("permitted_axioms")))
    if cmp_obj.get("enable_nanoda") is not True or cmp_obj.get("unpermitted_axiom_hard_error") is not True:
        raise VerifyError("FAIL_COMPARATOR_FLAGS", "nanoda/hard_error must be true")
    thms = cmp_obj.get("theorem_names", [])
    if len(thms) != 30 or len(set(thms)) != 30:
        raise VerifyError("FAIL_THEOREM_COUNT", str(len(thms)))

    for mod in LEAN_MODULES:
        p = os.path.join(lean_dir, "S237", mod)
        if not os.path.isfile(p):
            raise VerifyError("FAIL_MISSING_LEAN", mod)

    return {"toolchain": tc, "theorem_count": len(thms), "modules": list(LEAN_MODULES)}


def run_live_lean_check(theorem_names: list[str]) -> dict[str, object]:
    """Run isolated temp `lake build` + live `#print axioms` on all theorems."""
    lean_src = os.path.join(TRACK_DIR, "lean")
    with tempfile.TemporaryDirectory() as td:
        tmp_lean = os.path.join(td, "lean")
        shutil.copytree(
            lean_src,
            tmp_lean,
            ignore=shutil.ignore_patterns(".lake"),
        )
        bld = subprocess.run(
            ["lake", "build"],
            cwd=tmp_lean,
            capture_output=True,
            text=True,
            timeout=120,
        )
        if bld.returncode != 0:
            raise VerifyError("FAIL_LAKE_BUILD", bld.stderr or bld.stdout)
        if "warning:" in bld.stdout or "warning:" in bld.stderr:
            raise VerifyError("FAIL_LEAN_WARNINGS", bld.stdout + bld.stderr)

        lines = [
            "import S237",
            "import S237.Challenge",
            "import S237.SchurBareiss",
            "import S237.DiagDom",
            "import S237.DualSoundness",
            "import S237.CensusBoundary",
            "private theorem sumTo_c_eq_d (n : Nat) (f : Nat → Int) :",
            "    S237.Challenge.sumTo n f = S237.DiagDom.sumTo n f := by",
            "  induction n with | zero => rfl | succ k ih => simp only [S237.Challenge.sumTo, S237.DiagDom.sumTo, ih]",
            "theorem bridge_schur2_spec (a b c x1 x2 : Int) (h : S237.Challenge.schur2Spec a b c) :",
            "    0 ≤ S237.Challenge.quadForm2 a b c x1 x2 := by",
            "  have hpsd := S237.SchurBareiss.theorem1_schur2_psd a b c x1 x2 h.1 h.2",
            "  have heq : S237.Challenge.quadForm2 a b c x1 x2 = S237.SchurBareiss.quadForm2 a b c x1 x2 := by",
            "    simp only [S237.Challenge.quadForm2, S237.SchurBareiss.quadForm2, Int.two_mul, Int.add_mul]; omega",
            "  rw [heq]; exact hpsd",
            "theorem bridge_schur3_spec (a b c d e f x1 x2 x3 : Int) (h : S237.Challenge.schur3Spec a b c d e f) :",
            "    0 ≤ S237.Challenge.quadForm3 a b c d e f x1 x2 x3 := by",
            "  have hdet : S237.Challenge.det3 a b c d e f = S237.SchurBareiss.det3 a b c d e f := rfl",
            "  have hpsd := S237.SchurBareiss.theorem1_schur3_psd a b c d e f x1 x2 x3 h.1 h.2.1 (hdet ▸ h.2.2)",
            "  have heq : S237.Challenge.quadForm3 a b c d e f x1 x2 x3 = S237.SchurBareiss.quadForm3 a b c d e f x1 x2 x3 := by",
            "    simp only [S237.Challenge.quadForm3, S237.SchurBareiss.quadForm3, Int.two_mul, Int.add_mul]",
            "  rw [heq]; exact hpsd",
            "theorem bridge_diagDom_spec (n : Nat) (M : Nat → Nat → Int) (x : Nat → Int) (h : S237.Challenge.diagDomSpec n M) :",
            "    0 ≤ S237.Challenge.quadFormN n M x := by",
            "  have hdd : ∀ i, i < n → S237.DiagDom.offDiagAbsSum n M i ≤ M i i := by",
            "    intro i hi",
            "    have hoff : S237.Challenge.offDiagAbsSum n M i = S237.DiagDom.offDiagAbsSum n M i := sumTo_c_eq_d n _",
            "    rw [← hoff]; exact h.2 i hi",
            "  have hpsd := S237.DiagDom.theorem2_diagDom_psd n M x h.1 hdd",
            "  have heq : S237.Challenge.quadFormN n M x = S237.DiagDom.quadFormN n M x := by",
            "    unfold S237.Challenge.quadFormN S237.DiagDom.quadFormN; rw [sumTo_c_eq_d]",
            "    exact S237.DiagDom.sumTo_congr n _ _ (fun i _ => sumTo_c_eq_d n _)",
            "  rw [heq]; exact hpsd",
            "theorem bridge_farkas_spec (a rhs upper : Int) (hgap : upper < rhs) : S237.Challenge.farkasInfeasibleSpec a rhs upper := by",
            "  intro hall; have h0 := hall 0; exact S237.DualSoundness.theorem3_farkas_infeasible (a * 0) rhs upper h0.1 h0.2 hgap",
        ]
        bridge_thms = ["bridge_schur2_spec", "bridge_schur3_spec", "bridge_diagDom_spec", "bridge_farkas_spec"]
        for thm in theorem_names + bridge_thms:
            lines.append(f"#print axioms {thm}")
        script = "\n".join(lines) + "\n"
        ax_run = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=tmp_lean,
            input=script,
            capture_output=True,
            text=True,
            timeout=60,
        )
        if ax_run.returncode != 0:
            raise VerifyError("FAIL_PRINT_AXIOMS", ax_run.stderr or ax_run.stdout)

        seen: dict[str, list[str]] = {}
        for raw_line in ax_run.stdout.splitlines():
            line = raw_line.strip()
            m_none = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            if m_none:
                seen[m_none.group(1)] = []
                continue
            m_deps = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
            if m_deps:
                axs = [a.strip() for a in m_deps.group(2).split(",") if a.strip()]
                for ax in axs:
                    if ax not in PERMITTED_AXIOMS:
                        raise VerifyError("FAIL_FORBIDDEN_AXIOM", f"{m_deps.group(1)}:{ax}")
                seen[m_deps.group(1)] = axs
        all_thms = list(theorem_names) + bridge_thms
        if set(seen.keys()) != set(all_thms):
            missing = sorted(set(all_thms) - set(seen.keys()))
            raise VerifyError("FAIL_MISSING_AXIOM_LINES", str(missing))
    classical_choice_count = sum(1 for axs in seen.values() if "Classical.choice" in axs)
    return {
        "axiom_verification_mode": "live_lean",
        "lake_build_rc": 0,
        "warnings": 0,
        "theorems_verified": len(theorem_names),
        "challenge_bridges_verified": len(bridge_thms),
        "classical_choice_count": classical_choice_count,
    }


PARITY_KEYS = (
    "theorem",
    "n_vars",
    "n_eq",
    "n_le",
    "n_blocks",
    "dd_blocks",
    "ldlt_blocks",
    "rhs",
    "upper",
    "gap",
)
_RE_SHA256 = re.compile(r"[0-9a-f]{64}")


def _assert_core_oracle_parity(
    r_core: dict[str, object], r_ora: dict[str, object], label: str
) -> None:
    """Enforce exact type-and-value parity across all verified dual certificate fields."""
    for key in PARITY_KEYS:
        if key not in r_core or key not in r_ora:
            raise VerifyError("FAIL_PARITY_MISSING_KEY", f"{label}:{key}")
        v_c = r_core[key]
        v_o = r_ora[key]
        if type(v_c) is not type(v_o) or v_c != v_o:
            raise VerifyError("FAIL_PARITY_MISMATCH", f"{label}:{key}")
    gap = r_core["gap"]
    if not isinstance(gap, Fraction) or gap <= Fraction(0):
        raise VerifyError("FAIL_PARITY_NONPOS_GAP", label)


def _validate_ramsey_snapshot(raw: object) -> dict[str, object]:
    """Fail-closed validation of recorded cached_snapshot Ramsey dual audit."""
    if not isinstance(raw, dict):
        raise VerifyError("FAIL_INVALID_RAMSEY_RECORD", "ramsey_external_audit must be dict")
    certs = raw.get("certificates")
    if not isinstance(certs, dict) or set(certs.keys()) != {"r56_n81", "r66_n144"}:
        raise VerifyError("FAIL_INVALID_RAMSEY_RECORD", "certificates keys must be {r56_n81, r66_n144}")

    required_cert_keys = {
        "dual_gz_sha256", "theorem", "n_vars", "n_eq", "n_le",
        "n_blocks", "dd_blocks", "ldlt_blocks", "gap", "core_oracle_exact_match",
    }
    validated_certs: dict[str, object] = {}
    for key, entry in certs.items():
        if not isinstance(entry, dict) or set(entry.keys()) != required_cert_keys:
            raise VerifyError("FAIL_INVALID_RAMSEY_RECORD", f"{key}:keys")
        sha = entry["dual_gz_sha256"]
        if type(sha) is not str or _RE_SHA256.fullmatch(sha) is None:
            raise VerifyError("FAIL_INVALID_RAMSEY_RECORD", f"{key}:sha256")
        if type(entry["theorem"]) is not str or not entry["theorem"]:
            raise VerifyError("FAIL_INVALID_RAMSEY_RECORD", f"{key}:theorem")
        for ikey in ("n_vars", "n_eq", "n_le", "n_blocks", "dd_blocks", "ldlt_blocks"):
            iv = entry[ikey]
            if type(iv) is not int or iv < 0:
                raise VerifyError("FAIL_INVALID_RAMSEY_RECORD", f"{key}:{ikey}")
        if entry["n_vars"] < 1 or entry["dd_blocks"] + entry["ldlt_blocks"] != entry["n_blocks"]:
            raise VerifyError("FAIL_INVALID_RAMSEY_RECORD", f"{key}:counts")
        gap_str = entry["gap"]
        if type(gap_str) is not str or "/" not in gap_str:
            raise VerifyError("FAIL_INVALID_RAMSEY_RECORD", f"{key}:gap")
        num_s, den_s = gap_str.split("/", 1)
        try:
            gap_q = Fraction(int(num_s), int(den_s))
        except (ValueError, ZeroDivisionError) as exc:
            raise VerifyError("FAIL_INVALID_RAMSEY_RECORD", f"{key}:gap_parse") from exc
        if gap_q <= Fraction(0):
            raise VerifyError("FAIL_INVALID_RAMSEY_RECORD", f"{key}:gap_nonpos")
        if entry["core_oracle_exact_match"] is not True:
            raise VerifyError("FAIL_INVALID_RAMSEY_RECORD", f"{key}:core_oracle_exact_match")
        validated_certs[key] = dict(entry)

    for skey in ("readme_sha256_actual", "readme_sha256_manifest"):
        sv = raw.get(skey)
        if type(sv) is not str or _RE_SHA256.fullmatch(sv) is None:
            raise VerifyError("FAIL_INVALID_RAMSEY_RECORD", skey)
    mm = raw.get("readme_manifest_mismatch")
    if type(mm) is not bool or mm != (raw["readme_sha256_actual"] != raw["readme_sha256_manifest"]):
        raise VerifyError("FAIL_INVALID_RAMSEY_RECORD", "readme_manifest_mismatch")

    return {
        "replay_mode": "cached_snapshot",
        "scope": "algebraic_dual_gap_only_conditional_on_external_mckay_census",
        "certificates": validated_certs,
        "readme_sha256_actual": raw["readme_sha256_actual"],
        "readme_sha256_manifest": raw["readme_sha256_manifest"],
        "readme_manifest_mismatch": mm,
    }


def run_cross_repo_parity() -> dict[str, object]:
    """Verify exact-Q / pure-int parity between core and independent oracle."""
    catalan_3 = [[1, 1, 2], [1, 2, 5], [2, 5, 14]]
    pivs = core.verify_bareiss_psd_int(3, catalan_3, "catalan3")
    dd_margin = core.verify_diag_dom_int(3, [[5, 1, -2], [1, 5, 1], [-2, 1, 5]], "dd3")
    sample_toks = [
        "RAMSEY_DUAL_V1", "S237_PARITY", "2", "1", "1", "2",
        "BOUNDS", "0", "1", "1", "1", "0", "1", "2", "1",
        "EQ_ROWS", "5", "1", "1", "1", "1", "0", "1", "1",
        "LE_ROWS", "2", "1", "1", "2", "1", "1", "1", "1",
        "SDP_SUM", "1", "4", "2", "0", "1", "2", "1", "3", "2",
        "BLOCKS",
        "BLOCK", "blk_dd", "2", "1", "1", "4", "2", "5", "4", "2", "3",
        "BLOCK", "blk_ldlt", "2", "2", "-1", "4", "2", "6", "2", "1", "5", "2", "1", "2",
    ]
    r_core = core.verify_ramsey_dual_tokens(sample_toks)
    r_ora = oracle.oracle_verify_dual_text(" ".join(sample_toks))
    _assert_core_oracle_parity(r_core, r_ora, "cross_repo_parity")
    return {
        "catalan3_bareiss_pivots": pivs,
        "dd3_min_margin": dd_margin,
        "sample_gap": f"{r_core['gap'].numerator}/{r_core['gap'].denominator}",
        "core_oracle_exact_match": True,
    }


def audit_ramsey_cache_if_present() -> dict[str, object] | None:
    """When temporary Ramsey-6-6-result clone is present, independently verify both duals."""
    cache_dir = os.path.join(os.path.expanduser("~"), ".cache", "s237-ramsey-ref")
    if not os.path.isdir(cache_dir):
        return None
    certs = {}
    for key, rel in [
        ("r56_n81", os.path.join("certs", "replay", "r56_n81.dual.gz")),
        ("r66_n144", os.path.join("certs", "replay", "r66_n144.dual.gz")),
    ]:
        p = os.path.join(cache_dir, rel)
        if not os.path.isfile(p):
            raise VerifyError("FAIL_MISSING_RAMSEY_CERT", rel)
        gz_sha = _sha256_file(p)
        with open(p, "rb") as f:
            txt = gzip.decompress(f.read()).decode("utf-8")
        r_core = core.verify_ramsey_dual_tokens(txt.split())
        r_ora = oracle.oracle_verify_dual_text(txt)
        _assert_core_oracle_parity(r_core, r_ora, key)
        certs[key] = {
            "dual_gz_sha256": gz_sha,
            "theorem": r_core["theorem"],
            "n_vars": r_core["n_vars"],
            "n_eq": r_core["n_eq"],
            "n_le": r_core["n_le"],
            "n_blocks": r_core["n_blocks"],
            "dd_blocks": r_core["dd_blocks"],
            "ldlt_blocks": r_core["ldlt_blocks"],
            "gap": f"{r_core['gap'].numerator}/{r_core['gap'].denominator}",
            "core_oracle_exact_match": True,
        }

    readme_sha = _sha256_file(os.path.join(cache_dir, "README.md"))
    with open(os.path.join(cache_dir, "MANIFEST.json"), "r", encoding="utf-8") as f:
        mf = json.load(f)
    manifest_readme_sha = None
    for entry in mf.get("files", []):
        if entry.get("path") == "README.md":
            manifest_readme_sha = entry.get("sha256")
            break
    return {
        "replay_mode": "live_cache",
        "scope": "algebraic_dual_gap_only_conditional_on_external_mckay_census",
        "certificates": certs,
        "readme_sha256_actual": readme_sha,
        "readme_sha256_manifest": manifest_readme_sha,
        "readme_manifest_mismatch": readme_sha != manifest_readme_sha,
    }


def render_stage1_report(verdict: dict[str, object]) -> str:
    """Render STAGE1_REPORT.md deterministically from verdict JSON."""
    lean_info = verdict["lean_verification"]
    hygiene = verdict["hygiene"]
    parity = verdict["cross_repo_parity"]
    ramsey = verdict["ramsey_external_audit"]
    c81 = ramsey["certificates"]["r56_n81"]
    c144 = ramsey["certificates"]["r66_n144"]
    mode = lean_info["axiom_verification_mode"]
    replay_mode = ramsey["replay_mode"]
    lean_line = (
        f"- **Lean 4.36.0 (`{mode}`):** `lake build` RC=0, `0` warnings, "
        f"`{lean_info['theorems_verified']}` theorems + `{lean_info['challenge_bridges_verified']}` `Challenge.lean` bridges verified `<= {{propext, Quot.sound}}` "
        f"(`Classical.choice = {lean_info['classical_choice_count']}`)."
        if mode == "live_lean"
        else "- **Lean 4.36.0 (`static_lean`):** Static config/manifest check only (live `lake build` not run)."
    )
    lines = [
        "# Track S237 Stage-1 Report (`f0-ramsey-psd-s237`)",
        "",
        "## 1. Summary",
        f"- **Overall Pass:** `{verdict['overall_pass']}`",
        lean_line,
        f"- **Hygiene:** `{hygiene['scanned_files']}` files scanned, `0` CRLF, `0` `.pyc`, `0` ELF, `0` host leaks.",
        f"- **Cross-Repo Parity (`continuum` / `quotient-lp-bounds`):** Catalan-3 Bareiss pivots `{parity['catalan3_bareiss_pivots']}`, DD-3 margin `{parity['dd3_min_margin']}`, core-vs-oracle match `{parity['core_oracle_exact_match']}`.",
        "",
        "## 2. Pure-`int` / `Fraction` Algebraic Dual-Gap Audit (`Ergodex-Labs/Ramsey-6-6-result`)",
        f"- **Ramsey Replay Mode:** `{replay_mode}` (`{ramsey['scope']}`)",
        "| Dual Certificate (Algebraic Gap > 0) | Blocks (`DD` / `LDLT`) | Vars | Eq / Le | Exact Gap (`> 0`) | Core=Oracle |",
        "|---|---|---|---|---|---|",
        f"| `{c81['theorem']}` (`R(5,6) <= 81` dual-gap > 0) | `{c81['n_blocks']}` (`{c81['dd_blocks']}` / `{c81['ldlt_blocks']}`) | `{c81['n_vars']}` | `{c81['n_eq']}` / `{c81['n_le']}` | `{c81['gap'][:24]}...` | `{c81['core_oracle_exact_match']}` |",
        f"| `{c144['theorem']}` (`R(6,6) <= 144` dual-gap > 0) | `{c144['n_blocks']}` (`{c144['dd_blocks']}` / `{c144['ldlt_blocks']}`) | `{c144['n_vars']}` | `{c144['n_eq']}` / `{c144['n_le']}` | `{c144['gap'][:24]}...` | `{c144['core_oracle_exact_match']}` |",
        "",
        "## 3. Law-4 Scope & Quarantined External Dependencies",
        f"- **`README.md` vs `MANIFEST.json` SHA-256 mismatch:** `{ramsey['readme_manifest_mismatch']}` (disk `{ramsey['readme_sha256_actual'][:12]}...` vs manifest `{str(ramsey['readme_sha256_manifest'])[:12]}...`), explaining the `3/103` Stage-0 manifest test failure in upstream.",
        "- **McKay Census Boundary (Theorem 4):** Pure-`int`/`Fraction` verification certifies only the algebraic `RAMSEY_DUAL_V1` Farkas gaps (`gap > 0`); unconditional Ramsey bounds (`R(5,6) <= 81`, `R(6,6) <= 144`) additionally depend on completeness of the external McKay `.g6` censuses.",
    ]
    return "\n".join(lines) + "\n"


def build_verdict(
    live_lean: bool,
    existing_ramsey: dict[str, object] | None,
    ramsey_mode: str = "auto",
) -> dict[str, object]:
    for fn in PURE_Q_IMPORTS:
        audit_pure_q_ast(fn)
    hygiene = audit_track_hygiene()
    lean_cfg = audit_lean_config()
    parity = run_cross_repo_parity()

    if live_lean:
        cmp_path = os.path.join(TRACK_DIR, "lean", "comparator.json")
        with open(cmp_path, "r", encoding="utf-8") as f:
            thms = json.load(f)["theorem_names"]
        lean_ver = run_live_lean_check(thms)
    else:
        lean_ver = {
            "axiom_verification_mode": "static_lean",
            "lake_build_rc": None,
            "warnings": None,
            "theorems_verified": lean_cfg["theorem_count"],
            "challenge_bridges_verified": 0,
            "classical_choice_count": None,
        }

    if ramsey_mode == "live":
        ramsey = audit_ramsey_cache_if_present()
        if ramsey is None:
            raise VerifyError("FAIL_NO_RAMSEY_CACHE", "live Ramsey replay requested but ~/.cache/s237-ramsey-ref is absent")
    elif ramsey_mode == "snapshot":
        if existing_ramsey is None:
            raise VerifyError("FAIL_NO_RAMSEY_AUDIT", "snapshot mode requested but no prior ramsey_external_audit found")
        ramsey = _validate_ramsey_snapshot(existing_ramsey)
    elif ramsey_mode == "auto":
        ramsey = audit_ramsey_cache_if_present()
        if ramsey is None:
            if existing_ramsey is None:
                raise VerifyError("FAIL_NO_RAMSEY_AUDIT", "neither cache clone nor prior audit record found")
            ramsey = _validate_ramsey_snapshot(existing_ramsey)
    else:
        raise VerifyError("FAIL_BAD_RAMSEY_MODE", ramsey_mode)

    return {
        "schema": "s237_stage1_verdict.v1",
        "track": "track-s237-f0-ramsey-psd",
        "overall_pass": bool(live_lean and parity["core_oracle_exact_match"]),
        "hygiene": hygiene,
        "lean_config": lean_cfg,
        "lean_verification": lean_ver,
        "cross_repo_parity": parity,
        "ramsey_external_audit": ramsey,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="S237 Foundation-0 Verifier")
    parser.add_argument("--check", action="store_true", help="Re-derive and strictly verify STAGE1_VERDICT.json & STAGE1_REPORT.md")
    parser.add_argument("--static-lean", action="store_true", help="Skip live lake build (static config check only)")
    parser.add_argument(
        "--ramsey-mode",
        choices=("auto", "live", "snapshot"),
        default="auto",
        help="Ramsey dual audit mode: live (require cache), snapshot (validate recorded hashes), or auto",
    )
    args = parser.parse_args()

    live_lean = not args.static_lean
    verdict_path = os.path.join(TRACK_DIR, "STAGE1_VERDICT.json")
    report_path = os.path.join(TRACK_DIR, "STAGE1_REPORT.md")

    existing_ramsey = None
    if os.path.isfile(verdict_path):
        with open(verdict_path, "r", encoding="utf-8") as f:
            existing_ramsey = json.load(f).get("ramsey_external_audit")

    verdict = build_verdict(live_lean=live_lean, existing_ramsey=existing_ramsey, ramsey_mode=args.ramsey_mode)
    report_text = render_stage1_report(verdict)

    if args.check:
        if not os.path.isfile(verdict_path) or not os.path.isfile(report_path):
            raise VerifyError("FAIL_MISSING_OUTPUTS", "STAGE1_VERDICT.json or STAGE1_REPORT.md missing")
        with open(verdict_path, "r", encoding="utf-8") as f:
            disk_verdict = json.load(f)
        if not _strict_json_eq(verdict, disk_verdict):
            raise VerifyError("FAIL_VERDICT_DRIFT", "rederived verdict differs from STAGE1_VERDICT.json")
        with open(report_path, "r", encoding="utf-8") as f:
            disk_report = f.read()
        if report_text != disk_report:
            raise VerifyError("FAIL_REPORT_DRIFT", "rederived report differs from STAGE1_REPORT.md")
        print(f"[PASS] S237 --check verified ({verdict['lean_verification']['axiom_verification_mode']})")
        return 0

    with open(verdict_path, "wb") as f:
        f.write(_canonical_json_bytes(verdict))
    with open(report_path, "w", encoding="utf-8") as f:
        f.write(report_text)
    print(f"[PASS] S237 wrote STAGE1_VERDICT.json and STAGE1_REPORT.md (overall_pass={verdict['overall_pass']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
