"""S239 Verification Runner: Lean 4.36.0 + Exact-Q Erdos #142 SA-1 + Biconnected Atlas."""

import sys

sys.dont_write_bytecode = True

import argparse
import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from oracle_s239_independent import (
    oracle_biconnectivity,
    oracle_retraction_check,
    oracle_verify_sa1_dual,
)
from s239_atlas_sa_core import (
    exact_r3_exhaustive,
    normalize_atlas_graph,
    propagate_retractions,
    resolve_alias_canonical,
    tarjan_biconnectivity,
    verify_3ap_free_subset,
    verify_sa1_dual_certificate,
)


ALLOWED_BUILTIN_CALLS = frozenset(
    {
        "Fraction",
        "ValueError",
        "TypeError",
        "len",
        "range",
        "sorted",
        "set",
        "list",
        "dict",
        "tuple",
        "frozenset",
        "all",
        "any",
        "type",
        "isinstance",
        "enumerate",
        "sum",
        "min",
        "max",
        "abs",
        "int",
        "str",
        "repr",
    }
)

ALLOWED_ATTR_CALLS = frozenset(
    {
        "append",
        "pop",
        "add",
        "remove",
        "get",
        "items",
        "keys",
        "values",
        "sort",
        "extend",
    }
)

BANNED_NAMES = frozenset(
    {
        "float",
        "complex",
        "round",
        "divmod",
        "pow",
        "eval",
        "exec",
        "compile",
        "__import__",
        "getattr",
        "setattr",
        "delattr",
        "globals",
        "locals",
        "vars",
        "builtins",
        "importlib",
        "sys",
        "os",
        "math",
        "decimal",
        "json",
        "subprocess",
        "ctypes",
        "pathlib",
        "shutil",
        "tempfile",
        "operator",
        "attrgetter",
        "runpy",
        "socket",
        "multiprocessing",
        "concurrent",
        "code",
        "pty",
        "webbrowser",
        "urllib",
        "http",
    }
)

EXPECTED_R3 = {10: 5, 11: 6, 12: 6, 13: 7, 14: 8, 15: 8, 16: 8, 17: 8, 18: 8}

CHALLENGE_SPEC_CHECKS = [
    ("S239.Challenge.spec_canonEdge_idempotent", "S239.AtlasGraph.canonEdge_idempotent"),
    ("S239.Challenge.spec_bridge_disconnects", "S239.AtlasGraph.bridge_disconnects"),
    (
        "S239.Challenge.spec_chord_stability_twoEdgeConnected",
        "S239.AtlasGraph.chord_stability_twoEdgeConnected",
    ),
    (
        "S239.Challenge.spec_retraction_propagates_transitive",
        "S239.AtlasTaxonomy.retraction_propagates_transitive",
    ),
    ("S239.Challenge.spec_sa_bound_N11", "S239.SheraliAdams142.sa1_bound_N11"),
    ("S239.Challenge.spec_sa_bound_N12", "S239.SheraliAdams142.sa1_bound_N12"),
    ("S239.Challenge.spec_sa_bound_N14", "S239.SheraliAdams142.sa1_bound_N14"),
]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _strict_json_eq(a, b):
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


def ast_audit_exact_q(path):
    """Structural allowlist AST audit enforcing exact-Q arithmetic and zero unsafe imports/calls."""
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=path)
    base = os.path.basename(path)
    local_defs = {
        node.name
        for node in ast.walk(tree)
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
    }
    allowed_calls = ALLOWED_BUILTIN_CALLS | local_defs
    violations = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Div):
            violations.append(f"{base}: ast.Div found")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(f"{base}: /= found")
        elif isinstance(node, ast.Pow):
            violations.append(f"{base}: ast.Pow found")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Pow):
            violations.append(f"{base}: **= found")
        elif isinstance(node, ast.Constant) and type(node.value) in (float, complex):
            violations.append(f"{base}: non-exact literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                violations.append(f"{base}: disallowed import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            names_ok = (
                node.level == 0
                and node.module == "fractions"
                and len(node.names) == 1
                and node.names[0].name == "Fraction"
                and node.names[0].asname is None
            )
            if not names_ok:
                violations.append(f"{base}: disallowed from-import {node.module}")
        elif isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            violations.append(f"{base}: banned name {node.id}")
        elif isinstance(node, ast.Attribute):
            if node.attr.startswith("__") and node.attr.endswith("__") and node.attr != "__name__":
                violations.append(f"{base}: banned dunder attr {node.attr}")
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name):
                if fn.id not in allowed_calls:
                    violations.append(f"{base}: non-allowlisted call {fn.id}")
            elif isinstance(fn, ast.Attribute):
                if fn.attr not in ALLOWED_ATTR_CALLS:
                    violations.append(f"{base}: non-allowlisted attr call .{fn.attr}")
            else:
                violations.append(f"{base}: disallowed indirect call {type(fn).__name__}")
    return violations


def extract_lean_track_id():
    lean_root = os.path.join(HERE, "lean", "S239.lean")
    with open(lean_root, "r", encoding="utf-8") as f:
        src = f.read()
    m = re.search(r'def\s+trackId\s*:\s*String\s*:=\s*"([^"]+)"', src)
    if not m:
        raise RuntimeError("Missing trackId in lean/S239.lean")
    return m.group(1)


def run_live_lean_check():
    lean_dir = os.path.join(HERE, "lean")
    comp_path = os.path.join(lean_dir, "comparator.json")
    with open(comp_path, "r", encoding="utf-8") as f:
        comp = json.load(f)
    if comp.get("unpermitted_axiom_hard_error") is not True:
        raise RuntimeError("comparator.json must set unpermitted_axiom_hard_error=true")
    theorems = comp["theorem_names"]
    permitted = set(comp["permitted_axioms"])
    with tempfile.TemporaryDirectory() as tmp:
        dst = os.path.join(tmp, "lean")
        shutil.copytree(lean_dir, dst)
        r_build = subprocess.run(["lake", "build"], cwd=dst, capture_output=True, text=True)
        if r_build.returncode != 0:
            raise RuntimeError(f"lake build failed: {r_build.stdout}\n{r_build.stderr}")
        if "warning:" in (r_build.stdout + r_build.stderr):
            raise RuntimeError(f"lake build warnings: {r_build.stdout}\n{r_build.stderr}")

        chk_lines = ["import S239"]
        for spec_name, impl_name in CHALLENGE_SPEC_CHECKS:
            chk_lines.append(f"example : {spec_name} := @{impl_name}")
        for thm in theorems:
            chk_lines.append(f"#print axioms {thm}")
        chk_path = os.path.join(dst, "VerifyAxioms.lean")
        with open(chk_path, "w", encoding="utf-8") as f:
            f.write("\n".join(chk_lines) + "\n")

        r_ax = subprocess.run(
            ["lake", "env", "lean", "VerifyAxioms.lean"],
            cwd=dst,
            capture_output=True,
            text=True,
        )
        if r_ax.returncode != 0:
            raise RuntimeError(f"VerifyAxioms failed: {r_ax.stdout}\n{r_ax.stderr}")
        out = r_ax.stdout
        if "Classical.choice" in out or "sorryAx" in out:
            raise RuntimeError(f"Forbidden axiom detected:\n{out}")
        parsed_theorems = set()
        for line in out.splitlines():
            if "depends on axioms:" in line:
                thm_name = line.split("'", 2)[1] if "'" in line else ""
                if thm_name:
                    parsed_theorems.add(thm_name)
                inside = line.split("[", 1)[1].rsplit("]", 1)[0]
                axioms = {a.strip() for a in inside.split(",") if a.strip()}
                if not axioms.issubset(permitted):
                    raise RuntimeError(f"Unpermitted axioms in {line}")
            elif "does not depend on any axioms" in line:
                thm_name = line.split("'", 2)[1] if "'" in line else ""
                if thm_name:
                    parsed_theorems.add(thm_name)
        if parsed_theorems != set(theorems):
            missing = sorted(set(theorems) - parsed_theorems)
            raise RuntimeError(f"Axiom parser missed theorems: {missing}")
    return {
        "mode": "live-lean",
        "lake_build_rc": 0,
        "warnings": 0,
        "theorem_count": len(theorems),
        "challenge_specs_checked": len(CHALLENGE_SPEC_CHECKS),
        "enable_nanoda": bool(comp.get("enable_nanoda", False)),
        "permitted_axioms": sorted(permitted),
        "classical_choice_count": 0,
        "sorry_count": 0,
    }


def render_stage1_report(verdict):
    lean_res = verdict["lean"]
    part_a = verdict["part_a_atlas"]
    if lean_res["mode"] == "live-lean":
        lean_line = (
            f"- **Lean 4.36.0:** `{lean_res['theorem_count']}` theorems, "
            f"`{lean_res['challenge_specs_checked']}` Challenge specs verified, "
            f"`{lean_res['warnings']}` warnings, `{lean_res['classical_choice_count']}` `Classical.choice`, "
            f"`{lean_res['sorry_count']}` `sorryAx` (`[propext, Quot.sound]`)"
        )
    else:
        lean_line = (
            f"- **Lean 4.36.0:** `static-lean` (`{lean_res['theorem_count']}` theorems listed; "
            "live `lake build` and `#print axioms` not executed; `external_cli_gates_required`)"
        )
    report_lines = [
        "# Track S239 (`EXP-Q117a` + `EXP-Q117c`) Stage-1 Verification Report",
        "",
        f"- **Track:** `{verdict['track_id']}` (CPU-only, pure-`Init` Lean `4.36.0`, exact-`Q` Python)",
        f"- **Overall Pass:** `{verdict['overall_pass']}` (`{lean_res['mode']}`)",
        lean_line,
        (
            f"- **Part A (`EXP-Q117a`):** `F0` slice `{part_a['f0_slice_nodes']}` nodes / "
            f"`{part_a['f0_slice_dedup_edges']}` dedup edges (`{part_a['f0_slice_components']}` components, "
            f"`{part_a['f0_slice_bridges']}` bridges, `{part_a['f0_slice_articulation_points']}` APs, Tarjan == Oracle); "
            f"triangle biconnected=`{part_a['triangle_biconnected']}`; "
            f"retraction fail-closed=`{part_a['retraction_fail_closed']}`; "
            f"F0 slice retraction exercised=`{part_a['f0_slice_retraction_exercised']}`."
        ),
        "",
        "## Part B (`EXP-Q117c`): Exact-Q Erdos #142 `r_3(N)` vs Sherali-Adams Level-1 (`4N/7`, `N=10..18, 21`)",
        "",
        "| N | r_3(N) Exact | SA-1 Dual Upper Bound (Q) | 4N/7 Bound (Q) | SA-1 <= 4N/7 | Nonzero Duals |",
        "|---:|---:|---:|---:|:---:|---:|",
    ]
    for row in verdict["part_b_erdos142_sa1"]:
        r3_s = str(row["r3_exact"]) if row["r3_exact"] is not None else "N/A"
        report_lines.append(
            f"| {row['N']} | {r3_s} | `{row['sa1_opt_q']}` | `{row['bound_4n_7_q']}` | `{row['le_4n_7']}` | {row['nonzero_duals']} |"
        )
    report_lines.append("")
    return "\n".join(report_lines)


def build_verdict(static_lean=False):
    # 1. Exact-Q AST allowlist audit
    core_path = os.path.join(HERE, "s239_atlas_sa_core.py")
    oracle_path = os.path.join(HERE, "oracle_s239_independent.py")
    ast_violations = ast_audit_exact_q(core_path) + ast_audit_exact_q(oracle_path)
    if ast_violations:
        raise RuntimeError(f"Exact-Q AST audit failed: {ast_violations}")

    # 2. Lean verification
    if static_lean:
        with open(os.path.join(HERE, "lean", "comparator.json"), "r", encoding="utf-8") as f:
            comp = json.load(f)
        lean_res = {
            "mode": "static-lean",
            "lake_build_rc": None,
            "warnings": None,
            "theorem_count": len(comp["theorem_names"]),
            "challenge_specs_checked": None,
            "enable_nanoda": bool(comp.get("enable_nanoda", False)),
            "permitted_axioms": sorted(comp["permitted_axioms"]),
            "classical_choice_count": None,
            "sorry_count": None,
        }
        lean_ok = lean_res["theorem_count"] > 0
    else:
        lean_res = run_live_lean_check()
        lean_ok = (
            lean_res["lake_build_rc"] == 0
            and lean_res["warnings"] == 0
            and lean_res["classical_choice_count"] == 0
            and lean_res["sorry_count"] == 0
            and lean_res["challenge_specs_checked"] == len(CHALLENGE_SPEC_CHECKS)
        )

    # 3. Part A: Biconnected Atlas & Retraction checks (including real F0 slice)
    with open(os.path.join(HERE, "f0_atlas_slice.json"), "r", encoding="utf-8") as f:
        f0_slice = json.load(f)
    f0_nodes = [n["id"] for n in f0_slice["nodes"]]
    f0_norm = normalize_atlas_graph(f0_nodes, f0_slice["edges"], {})
    f0_tarjan = tarjan_biconnectivity(f0_norm["nodes"], f0_norm["edges"])
    f0_oracle = oracle_biconnectivity(f0_norm["nodes"], f0_norm["edges"])
    if (
        f0_tarjan["components"] != f0_oracle["components"]
        or f0_tarjan["bridges"] != f0_oracle["bridges"]
        or f0_tarjan["articulation_points"] != f0_oracle["articulation_points"]
    ):
        raise RuntimeError("F0 slice Tarjan vs oracle mismatch")
    if (
        len(f0_norm["nodes"]) != 30
        or len(f0_norm["edges"]) != 48
        or f0_tarjan["components"] != 1
        or len(f0_tarjan["bridges"]) != 9
        or len(f0_tarjan["articulation_points"]) != 4
    ):
        raise RuntimeError("F0 slice golden counts mismatch")

    # Exercise retraction propagation on real f0_slice nodes & edges
    f0_status_map = {n["id"]: n["status"] for n in f0_slice["nodes"]}
    f0_deps_map = {nid: [] for nid in f0_nodes}
    for u, v in f0_slice["edges"]:
        if u != v:
            f0_deps_map[v].append(u)
    f0_ret_clean = propagate_retractions(f0_status_map, f0_deps_map)
    f0_ret_clean_oracle = oracle_retraction_check(f0_status_map, f0_deps_map)
    if f0_ret_clean["effective_status"] != f0_ret_clean_oracle:
        raise RuntimeError("F0 clean retraction mismatch")

    f0_sim_status = dict(f0_status_map)
    f0_sim_status["portal:P001"] = "RETRACTED"
    f0_ret_sim = propagate_retractions(f0_sim_status, f0_deps_map)
    f0_ret_sim_oracle = oracle_retraction_check(f0_sim_status, f0_deps_map)
    if f0_ret_sim["effective_status"] != f0_ret_sim_oracle:
        raise RuntimeError("F0 simulated retraction mismatch")
    f0_slice_ret_ok = f0_ret_sim["effective_status"]["portal:P001"] == "COMPROMISED" and any(
        nid != "portal:P001" and st == "COMPROMISED"
        for nid, st in f0_ret_sim["effective_status"].items()
    )

    tri_res = tarjan_biconnectivity(["p0", "p1", "p2"], [("p0", "p1"), ("p1", "p2"), ("p0", "p2")])
    if not tri_res["is_biconnected"]:
        raise RuntimeError("Triangle biconnectivity failed")

    ret_res = propagate_retractions(
        {"r": "RETRACTED", "m": "PROVED", "l": "PROVED"},
        {"r": [], "m": ["r"], "l": ["m"]},
    )
    ret_oracle = oracle_retraction_check(
        {"r": "RETRACTED", "m": "PROVED", "l": "PROVED"},
        {"r": [], "m": ["r"], "l": ["m"]},
    )
    if ret_res["effective_status"] != ret_oracle or ret_res["effective_status"]["l"] != "COMPROMISED":
        raise RuntimeError("Retraction propagation failed")

    # 4. Part B: Exact-Q Erdos #142 r_3(N) & SA-1 Dual Certificates
    with open(os.path.join(HERE, "sa1_dual_certs.json"), "r", encoding="utf-8") as f:
        certs = json.load(f)

    sa_table = []
    sa_ok = True
    for n_str in sorted(certs.keys(), key=int):
        n_val = int(n_str)
        res = verify_sa1_dual_certificate(n_val, certs[n_str])
        o_obj = oracle_verify_sa1_dual(n_val, certs[n_str])
        if res["dual_obj"] != o_obj:
            raise RuntimeError(f"SA-1 oracle mismatch at N={n_val}")
        r3_val = None
        if n_val <= 18:
            r3_val, witness = exact_r3_exhaustive(n_val)
            verify_3ap_free_subset(n_val, witness)
            if r3_val != EXPECTED_R3[n_val]:
                raise RuntimeError(f"Golden r3({n_val}) mismatch: {r3_val} != {EXPECTED_R3[n_val]}")
        if n_val >= 11 and not res["le_4n_7"]:
            sa_ok = False
        sa_table.append(
            {
                "N": n_val,
                "r3_exact": r3_val,
                "sa1_opt_q": f"{res['dual_obj'].numerator}/{res['dual_obj'].denominator}",
                "bound_4n_7_q": f"{res['target_4n_7'].numerator}/{res['target_4n_7'].denominator}",
                "le_4n_7": res["le_4n_7"],
                "nonzero_duals": res["nonzero_multipliers"],
            }
        )

    # 5. Subprocess unittest run (captures R5 count & zero-pyc)
    r_ut = subprocess.run(
        [sys.executable, "-I", "-B", os.path.join(HERE, "test_s239_f0_atlas_sa.py")],
        capture_output=True,
        text=True,
    )
    ut_ok = r_ut.returncode == 0
    if not ut_ok:
        raise RuntimeError(f"Unittest failed:\n{r_ut.stdout}\n{r_ut.stderr}")

    # 6. Check zero .lake and zero .pyc in track dir
    for root, dirs, files in os.walk(HERE):
        if ".lake" in dirs or "__pycache__" in dirs:
            raise RuntimeError(f"Forbidden build/cache dir in {root}")
        for fn in files:
            if fn.lower().endswith(".pyc"):
                raise RuntimeError(f"Forbidden .pyc file: {fn}")

    tracked_files = [
        "s239_atlas_sa_core.py",
        "oracle_s239_independent.py",
        "test_s239_f0_atlas_sa.py",
        "verify_s239_f0_atlas_sa.py",
        "sa1_dual_certs.json",
        "f0_atlas_slice.json",
        "lean/lean-toolchain",
        "lean/lakefile.toml",
        "lean/lake-manifest.json",
        "lean/comparator.json",
        "lean/S239.lean",
        "lean/S239/Challenge.lean",
        "lean/S239/AtlasGraph.lean",
        "lean/S239/AtlasTaxonomy.lean",
        "lean/S239/SheraliAdams142.lean",
    ]
    sha_map = {rel: sha256_file(os.path.join(HERE, rel)) for rel in tracked_files}

    part_a_ok = bool(tri_res["is_biconnected"]) and (ret_res["effective_status"]["l"] == "COMPROMISED") and f0_slice_ret_ok
    overall_pass = bool(lean_ok and len(ast_violations) == 0 and part_a_ok and sa_ok and ut_ok)

    return {
        "track_id": extract_lean_track_id(),
        "overall_pass": overall_pass,
        "gate_verification_scope": "in_script" if not static_lean else "external_cli_gates_required",
        "axiom_verification_mode": lean_res["mode"],
        "lean": lean_res,
        "ast_exact_q_violations": len(ast_violations),
        "part_a_atlas": {
            "f0_slice_nodes": len(f0_norm["nodes"]),
            "f0_slice_dedup_edges": len(f0_norm["edges"]),
            "f0_slice_components": f0_tarjan["components"],
            "f0_slice_bridges": len(f0_tarjan["bridges"]),
            "f0_slice_articulation_points": len(f0_tarjan["articulation_points"]),
            "triangle_biconnected": tri_res["is_biconnected"],
            "retraction_fail_closed": ret_res["effective_status"]["l"] == "COMPROMISED",
            "f0_slice_retraction_exercised": f0_slice_ret_ok,
        },
        "part_b_erdos142_sa1": sa_table,
        "sha256": sha_map,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--static-lean", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()

    verdict = build_verdict(static_lean=args.static_lean)
    report_text = render_stage1_report(verdict)
    verdict_path = os.path.join(HERE, "STAGE1_VERDICT.json")
    report_path = os.path.join(HERE, "STAGE1_REPORT.md")

    if args.check:
        with open(verdict_path, "r", encoding="utf-8") as f:
            existing_verdict = json.load(f)
        if not _strict_json_eq(verdict, existing_verdict):
            raise RuntimeError("STAGE1_VERDICT.json strict parity mismatch")
        with open(report_path, "r", encoding="utf-8") as f:
            existing_report = f.read()
        if report_text != existing_report:
            raise RuntimeError("STAGE1_REPORT.md parity mismatch")
    else:
        with open(verdict_path, "w", encoding="utf-8") as f:
            json.dump(verdict, f, indent=2)
            f.write("\n")
        with open(report_path, "w", encoding="utf-8") as f:
            f.write(report_text)

    if not verdict["overall_pass"]:
        raise RuntimeError("S239 verification overall_pass is False")
    print("S239_VERIFY_PASS")


if __name__ == "__main__":
    main()
