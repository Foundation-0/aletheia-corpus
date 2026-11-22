#!/usr/bin/env python3
"""
Wave 2 Round 3 — Arm R3-3 Probe 1:
Commit-Pinned Adversarial Verifier Tomography across `zai-org` and `Tencent`
(`zai-org/glm-simple-evals`, `Tencent/wave-mcp`, `Tencent/ElephantBench`).

Strictly read-only on all cloned third-party repositories. Reproduces live, zero-speculation
defects against exact pinned commit SHAs, runs live `Foundation-0/aletheia` v1.1 refusal-site
mutation testing (`aletheia mutate --add-cwd`), and verifies exact sheaf-union / set-cover
separations on `ElephantBench`'s real 1,094-item 2-facet dataset (`SHA256SUMS` verified).

Note on Law-4 Prior-Art Attribution:
  `zai-org/glm-simple-evals/evals/grading/{math_normalize.py,grader.py}` derives from
  Hendrycks MATH (`math_equivalence`) and `openai/prm800k`; this probe pins the exact
  `zai-org/glm-simple-evals` commit where GLM-4.5/4.6 evaluation ships these live code paths.

Zero bare `assert`s; R4-clean and bit-identical across `-I -B`, `-I -O -B`, `-I -B -W error`,
and `-I -O -B -W error` (sub-probes testing `-O` divergence invoke explicit subprocesses).
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
from fractions import Fraction
import hashlib
import importlib.util
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
import types
import warnings
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

HERE = Path(__file__).resolve().parent
R3_ROOT = HERE.parent
REPOS_DIR = R3_ROOT / "repos"
EXPEDITION_ROOT = R3_ROOT.parent.parent
ALETHEIA_REPO = EXPEDITION_ROOT / "publish" / "aletheia"

ZAI_EVALS_REPO = REPOS_DIR / "zai-glm-simple-evals"
WAVE_MCP_REPO = REPOS_DIR / "tencent-wave-mcp"
ELEPHANT_REPO = REPOS_DIR / "tencent-elephantbench"

EXPECTED_COMMITS = {
    "zai-org/glm-simple-evals": "b67cb0bf655f8e08c19b1811a1d3c51e3bfea096",
    "Tencent/wave-mcp": "c1fdbf0a9b3b66c5251b94351943031e3132d97a",
    "Tencent/ElephantBench": "98a5f75e0d4bde410c48041936490c3be46504eb",
}


def require_cond(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise RuntimeError(f"TOMOGRAPHY_FAILED[{code}]: {detail}")


def _git_head(repo_dir: Path) -> str:
    proc = subprocess.run(
        ["git", "-C", str(repo_dir), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        check=False,
    )
    require_cond(proc.returncode == 0, "GIT_HEAD_FAIL", f"cannot read HEAD of {repo_dir}")
    return proc.stdout.strip()


# ---------------------------------------------------------------------------
# Section 1: `zai-org/glm-simple-evals` Live Grader & R4 `-O` Tomography
# ---------------------------------------------------------------------------

def audit_zai_glm_simple_evals() -> Dict[str, Any]:
    require_cond(ZAI_EVALS_REPO.is_dir(), "ZAI_REPO_MISSING", str(ZAI_EVALS_REPO))
    head = _git_head(ZAI_EVALS_REPO)
    require_cond(
        head == EXPECTED_COMMITS["zai-org/glm-simple-evals"],
        "ZAI_COMMIT_DRIFT",
        f"{head} != {EXPECTED_COMMITS['zai-org/glm-simple-evals']}",
    )

    # 1A. Prove live R4 `-O` verdict flips via explicit isolated `python3 -I -B` vs `python3 -I -O -B`
    probe_snippet = """
import ast, json, sys, warnings
warnings.filterwarnings("ignore", category=SyntaxWarning)
repo = sys.argv[1]
sys.path.insert(0, repo)
from evals.grading import math_normalize as mn

src = open(repo + "/evals/math_eval.py", encoding="utf-8").read()
ns = {"EQUALITY_TEMPLATE": "%(expression1)s %(expression2)s"}
tree = ast.parse(src)
for node in tree.body:
    if isinstance(node, ast.FunctionDef) and node.name in (
        "last_boxed_only_string", "remove_boxed", "extract_boxed_answer", "check_equality"
    ):
        exec(compile(ast.Module([node], []), "math_eval.py", "exec"), ns)

out = {
    "norm_01_slash_2": mn.normalize_answer("01/2"),
    "norm_double_text": mn.normalize_answer(r"5\\text{ wrong}\\text{ units}"),
    "extract_fbox_42": ns["extract_boxed_answer"](r"\\fbox{42}"),
    "check_eq_yes_substr": bool(ns["check_equality"](lambda _m: "No, saying yes would be wrong!", "5", "6")),
}
print(json.dumps(out, sort_keys=True))
"""

    def run_mode(flags: List[str]) -> Dict[str, Any]:
        proc = subprocess.run(
            [sys.executable, *flags, "-c", probe_snippet, str(ZAI_EVALS_REPO)],
            capture_output=True,
            text=True,
            check=False,
        )
        require_cond(proc.returncode == 0, "ZAI_SUBPROC_FAIL", proc.stderr[-300:])
        return json.loads(proc.stdout)

    normal_res = run_mode(["-I", "-B"])
    opt_res = run_mode(["-I", "-O", "-B"])

    require_cond(
        normal_res["norm_01_slash_2"] == "01/2" and opt_res["norm_01_slash_2"] == "\\frac{1}{2}",
        "Z_R4_01_NOT_REPRODUCED",
        f"{normal_res} vs {opt_res}",
    )
    require_cond(
        normal_res["norm_double_text"] != "5" and opt_res["norm_double_text"] == "5",
        "Z_R4_02_NOT_REPRODUCED",
        f"{normal_res} vs {opt_res}",
    )
    require_cond(
        normal_res["extract_fbox_42"] is None and opt_res["extract_fbox_42"] == "2",
        "Z_R4_03_NOT_REPRODUCED",
        f"{normal_res} vs {opt_res}",
    )
    require_cond(normal_res["check_eq_yes_substr"] is True, "Z_09_NOT_REPRODUCED", str(normal_res))

    # 1B. Execute exact unmodified `evals/grading/grader.py` on pure-normalization / pre-SymPy paths
    #     (Isolating in a subprocess so stubs never pollute our process and SyntaxWarnings are captured!)
    grader_snippet = """
import json, sys, types, warnings
warnings.filterwarnings("ignore", category=SyntaxWarning)
repo = sys.argv[1]
sys.path.insert(0, repo)

# Stub ONLY uninstalled optional sympy/pylatexenc so unmodified grader.py runs lines 1..276 verbatim
sym_mod = types.ModuleType("sympy")
sym_mod.parsing = types.ModuleType("sympy.parsing")
sym_mod.parsing.sympy_parser = types.ModuleType("sympy.parsing.sympy_parser")
sym_mod.parsing.sympy_parser.standard_transformations = ()
sym_mod.parsing.sympy_parser.implicit_multiplication_application = None
sym_mod.parsing.sympy_parser.parse_expr = lambda *a, **k: (_ for _ in ()).throw(RuntimeError("sympy_stub"))
sym_mod.simplify = lambda x: x
pyl_mod = types.ModuleType("pylatexenc")
pyl_mod.latex2text = types.ModuleType("pylatexenc.latex2text")
pyl_mod.latex2text.LatexNodes2Text = lambda: types.SimpleNamespace(latex_to_text=lambda s: s)
sys.modules.setdefault("sympy", sym_mod)
sys.modules.setdefault("sympy.parsing", sym_mod.parsing)
sys.modules.setdefault("sympy.parsing.sympy_parser", sym_mod.parsing.sympy_parser)
sys.modules.setdefault("pylatexenc", pyl_mod)
sys.modules.setdefault("pylatexenc.latex2text", pyl_mod.latex2text)

from evals.grading import grader

cases = [
    ("Z-01a_comma_trunc_accepts_1999", "1,999.99999999", "1999", True),
    ("Z-01b_comma_trunc_rejects_2000", "1,999.99999999", "2000", False),
    ("Z-02_float64_int_collision", "1000000000000000001", "1000000000000000000", True),
    ("Z-03_percent_100x_error", "50%", "50", True),
    ("Z-04_or_equated_to_and", "1 or 2", "1 and 2", True),
    ("Z-05_lhs_strip_9eq5", "9=5", "5", True),
    ("Z-06_empty_matches_dollar", "", "$", True),
    ("Z-07_unit_regex_corrupts_lcm", "lcm(4,6)", "l(4,6)", True),
    ("Z-08_int_gate_blocks_10_over_2", "10/2", "5", False),
]
results = []
for cid, given, gt, expected_bug_verdict in cases:
    got = bool(grader.grade_answer(given, gt))
    results.append({
        "id": cid,
        "given": given,
        "ground_truth": gt,
        "observed_verdict": got,
        "bug_reproduced": got == expected_bug_verdict,
    })
print(json.dumps(results, sort_keys=True))
"""
    g_proc = subprocess.run(
        [sys.executable, "-I", "-B", "-c", grader_snippet, str(ZAI_EVALS_REPO)],
        capture_output=True,
        text=True,
        check=False,
    )
    require_cond(g_proc.returncode == 0, "ZAI_GRADER_SUBPROC_FAIL", g_proc.stderr[-300:])
    grader_cases = json.loads(g_proc.stdout)
    for row in grader_cases:
        require_cond(bool(row["bug_reproduced"]), f"ZAI_BUG_MISS_{row['id']}", str(row))

    # Count bare asserts & SyntaxWarnings in grading/math files (isolated from -W error!)
    bare_asserts: Dict[str, List[int]] = {}
    syntax_warning_counts: Dict[str, int] = {}
    for rel in ("evals/grading/math_normalize.py", "evals/grading/grader.py", "evals/math_eval.py", "evals/aime_eval.py"):
        src_text = (ZAI_EVALS_REPO / rel).read_text(encoding="utf-8")
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always", SyntaxWarning)
            tree = ast.parse(src_text)
        lines = sorted(n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert))
        bare_asserts[rel] = lines
        syntax_warning_counts[rel] = sum(1 for w in caught if issubclass(w.category, SyntaxWarning))

    return {
        "repo": "zai-org/glm-simple-evals",
        "commit_sha": head,
        "r4_dash_O_verdict_flips": {
            "norm_01_slash_2": {"normal": normal_res["norm_01_slash_2"], "dash_O": opt_res["norm_01_slash_2"]},
            "norm_double_text": {"normal": normal_res["norm_double_text"], "dash_O": opt_res["norm_double_text"]},
            "extract_fbox_42": {"normal": normal_res["extract_fbox_42"], "dash_O": opt_res["extract_fbox_42"]},
        },
        "llm_judge_yes_substring_bypass": normal_res["check_eq_yes_substr"],
        "grader_cases_reproduced": grader_cases,
        "bare_assert_lines": bare_asserts,
        "syntax_warning_counts": syntax_warning_counts,
    }


# ---------------------------------------------------------------------------
# Section 2: `Tencent/wave-mcp` Live 4-State SystemVerilog & Predicate Tomography
# ---------------------------------------------------------------------------

def audit_tencent_wave_mcp() -> Dict[str, Any]:
    require_cond(WAVE_MCP_REPO.is_dir(), "WAVE_REPO_MISSING", str(WAVE_MCP_REPO))
    head = _git_head(WAVE_MCP_REPO)
    require_cond(
        head == EXPECTED_COMMITS["Tencent/wave-mcp"],
        "WAVE_COMMIT_DRIFT",
        f"{head} != {EXPECTED_COMMITS['Tencent/wave-mcp']}",
    )

    if str(WAVE_MCP_REPO) not in sys.path:
        sys.path.insert(0, str(WAVE_MCP_REPO))

    from wave_mcp.analysis.predicate import find_time_windows  # noqa: E402
    from wave_mcp.netlist import expr_eval as ee  # noqa: E402

    # T-W01: parse_literal("-5") returns 'b101', crashing _eval_compare
    lit_neg5 = ee.parse_literal("-5")
    neg5_crash_msg = ""
    try:
        ee.evaluate(
            {"k": "bin", "op": "LessThan", "l": {"k": "const", "lit": "-5"}, "r": {"k": "const", "lit": "2"}},
            lambda _n: None,
        )
    except ValueError as exc:
        neg5_crash_msg = str(exc)
    require_cond(lit_neg5 == "b101" and "b101" in neg5_crash_msg, "TW01_FAIL", f"{lit_neg5!r} / {neg5_crash_msg!r}")

    # T-W02: Unary Minus returns +a unchanged -> -1 == 1 evaluates to confident '1', -5 > 2 -> '1'
    neg1_eq_1 = ee.evaluate(
        {
            "k": "bin",
            "op": "Equality",
            "l": {"k": "un", "op": "Minus", "a": {"k": "const", "lit": "1"}},
            "r": {"k": "const", "lit": "1"},
        },
        lambda _n: None,
    )
    neg5_gt_2 = ee.evaluate(
        {
            "k": "bin",
            "op": "GreaterThan",
            "l": {"k": "un", "op": "Minus", "a": {"k": "const", "lit": "5"}},
            "r": {"k": "const", "lit": "2"},
        },
        lambda _n: None,
    )
    require_cond(neg1_eq_1 == "1" and neg5_gt_2 == "1", "TW02_FAIL", f"{neg1_eq_1!r}, {neg5_gt_2!r}")

    # T-W03: Signed literal 's flag captured by _LIT_RE and ignored -> 4'sb1111 (-1) > 4'sb0000 (0) == '1'
    #        and 4'sb1111 (-1) == 8'sb11111111 (-1) == '0' (zero-extended instead of sign-extended!)
    signed_gt = ee.evaluate(
        {"k": "bin", "op": "GreaterThan", "l": {"k": "const", "lit": "4'sb1111"}, "r": {"k": "const", "lit": "4'sb0000"}},
        lambda _n: None,
    )
    signed_eq_width = ee.evaluate(
        {"k": "bin", "op": "Equality", "l": {"k": "const", "lit": "4'sb1111"}, "r": {"k": "const", "lit": "8'sb11111111"}},
        lambda _n: None,
    )
    require_cond(signed_gt == "1" and signed_eq_width == "0", "TW03_FAIL", f"{signed_gt!r}, {signed_eq_width!r}")

    # T-W04: predicate.find_time_windows silently drops `_trunc` returned by fst.timelines(...)
    class _TruncatingMockFst:
        timescale_exp = -9

        def backing(self, name: str) -> Tuple[str, None]:
            return (name, None)

        def timelines(self, names: Sequence[str], start: int, end: int, cap: int) -> Tuple[Dict[str, Any], Dict[str, bool]]:
            return ({n: [(10, "1"), (20, "0")] for n in names}, {n: True for n in names})

        def value_at(self, name: str, t: int) -> Dict[str, str]:
            return {"value": "0"}

    pred_res = find_time_windows(_TruncatingMockFst(), {"k": "sig", "name": "top.clk"}, 0, 100)
    require_cond(
        pred_res["total_hits"] == 1 and pred_res["truncated"] is False,
        "TW04_FAIL",
        str(pred_res),
    )

    return {
        "repo": "Tencent/wave-mcp",
        "commit_sha": head,
        "findings": [
            {
                "id": "T-W01",
                "file": "wave_mcp/netlist/expr_eval.py:64-65",
                "observed": {"parse_literal_neg5": lit_neg5, "compare_crash": neg5_crash_msg},
                "confirmed": True,
            },
            {
                "id": "T-W02",
                "file": "wave_mcp/netlist/expr_eval.py:147-148",
                "observed": {"minus_1_eq_1": neg1_eq_1, "minus_5_gt_2": neg5_gt_2},
                "confirmed": True,
            },
            {
                "id": "T-W03",
                "file": "wave_mcp/netlist/expr_eval.py:45-62,188-194",
                "observed": {"4sb1111_gt_4sb0000": signed_gt, "4sb1111_eq_8sb11111111": signed_eq_width},
                "confirmed": True,
            },
            {
                "id": "T-W04",
                "file": "wave_mcp/analysis/predicate.py:71,134",
                "observed": {"fst_truncated_flag": True, "reported_truncated": pred_res["truncated"]},
                "confirmed": True,
            },
        ],
    }


# ---------------------------------------------------------------------------
# Section 3: `Tencent/ElephantBench` Live Mutation Audit + Sheaf-Union Oracle
# ---------------------------------------------------------------------------

def audit_tencent_elephantbench() -> Dict[str, Any]:
    require_cond(ELEPHANT_REPO.is_dir(), "EB_REPO_MISSING", str(ELEPHANT_REPO))
    head = _git_head(ELEPHANT_REPO)
    require_cond(
        head == EXPECTED_COMMITS["Tencent/ElephantBench"],
        "EB_COMMIT_DRIFT",
        f"{head} != {EXPECTED_COMMITS['Tencent/ElephantBench']}",
    )

    # 3A. Verify dataset SHA256SUMS & inspect exact facet count distribution
    sums_line = (ELEPHANT_REPO / "data" / "SHA256SUMS").read_text(encoding="utf-8").strip().splitlines()[0]
    expected_sha, rel_fname = sums_line.split()
    jsonl_path = ELEPHANT_REPO / "data" / rel_fname
    actual_sha = hashlib.sha256(jsonl_path.read_bytes()).hexdigest()
    require_cond(actual_sha == expected_sha, "EB_SHA256_MISMATCH", f"{actual_sha} != {expected_sha}")

    rows = [json.loads(line) for line in jsonl_path.read_text(encoding="utf-8").splitlines() if line.strip()]
    gold_dist = dict(sorted(Counter(len(r["eval"]["gold_answers"]) for r in rows).items()))
    unique_groups = len({r["item_group_id"] for r in rows})
    require_cond(len(rows) == 1094 and gold_dist == {2: 1094}, "EB_STATS_UNEXPECTED", f"{len(rows)} / {gold_dist}")

    # 3B. Live `aletheia mutate --add-cwd` (v1.1!) across 4 ElephantBench verifier modules
    if str(ALETHEIA_REPO) not in sys.path:
        sys.path.insert(0, str(ALETHEIA_REPO))
    from aletheia.mutator import run_mutation_suite  # noqa: E402

    test_cmd = (
        "python3 -c \"import sys, unittest; sys.path.insert(0, 'src'); "
        "s = unittest.defaultTestLoader.loadTestsFromName('tests.test_core'); "
        "r = unittest.TextTestRunner(verbosity=0).run(s); sys.exit(0 if r.wasSuccessful() else 1)\""
    )
    mut_targets = [
        "src/elephantbench/validate.py",
        "src/elephantbench/schema.py",
        "src/elephantbench/metrics.py",
        "src/elephantbench/judge.py",
    ]
    mut_reports: List[Dict[str, Any]] = []
    tot_muts = 0
    tot_killed = 0
    for rel in mut_targets:
        res = run_mutation_suite(ELEPHANT_REPO / rel, test_cmd, work_root=ELEPHANT_REPO, add_cwd=True, timeout=30)
        tot_muts += int(res["total_mutants"])
        tot_killed += int(res["killed"])
        mut_reports.append({
            "target": rel,
            "total_mutants": res["total_mutants"],
            "killed": res["killed"],
            "survived": res["survived"],
            "kill_rate_pct": res["kill_rate_pct"],
            "survivors": [
                {"id": s["id"], "line": s["line"], "kind": s["kind"], "original": s["original"]}
                for s in res["survivors"]
            ],
        })
    require_cond(tot_muts == 31 and tot_killed == 15, "EB_MUTATE_UNEXPECTED", f"{tot_killed}/{tot_muts}")

    # 3C. Live E-01..E-03 defects on unmodified ElephantBench modules
    eb_src = ELEPHANT_REPO / "src"
    if str(eb_src) not in sys.path:
        sys.path.insert(0, str(eb_src))
    from elephantbench.analysis import oracle_report  # noqa: E402
    from elephantbench.judge import parse_judgment  # noqa: E402
    from elephantbench.metrics import summarize  # noqa: E402

    # E-01: On 6 real 2-facet ElephantBench items, Model A covers facet 0 (`partial`), Model B covers facet 1 (`partial`).
    #       Upstream oracle_report returns C=0.0, whereas exact cross-model sheaf-facet union achieves C=1.0!
    sample6 = {r["benchmark_id"]: r for r in rows[:6]}
    s6_ids = list(sample6.keys())
    myopic_systems = {
        "model_A": {bid: "partial" for bid in s6_ids},
        "model_B": {bid: "partial" for bid in s6_ids},
    }
    e01_curve = oracle_report(sample6, myopic_systems)
    e01_upstream_c = Fraction(round(e01_curve[-1]["C"] * 6), 6)
    # Cross-model sheaf facet union: A covers {0}, B covers {1} -> union {0,1} == all 2 facets!
    sheaf_complete = sum(1 for bid in s6_ids if ({0} | {1}) == set(range(len(sample6[bid]["eval"]["gold_answers"]))))
    e01_sheaf_c = Fraction(sheaf_complete, len(s6_ids))
    require_cond(e01_upstream_c == Fraction(0, 1) and e01_sheaf_c == Fraction(1, 1), "E01_FAIL", str(e01_curve))

    # E-02: Tie-free greedy oracle suboptimality at k=2 on 6 real items:
    #       M0 covers 4 items {0,1,2,3} (strictly largest alone!), M1 covers 3 {0,1,4}, M2 covers 3 {2,3,5}.
    #       Under ANY tie-break, greedy MUST pick M0 first (4 > 3) and caps at 5/6 for k=2,
    #       whereas exact k=2 optimal cover {M1, M2} reaches 6/6 = 100%!
    sc_systems = {
        "M0": {s6_ids[i]: ("complete" if i in (0, 1, 2, 3) else "failed") for i in range(6)},
        "M1": {s6_ids[i]: ("complete" if i in (0, 1, 4) else "failed") for i in range(6)},
        "M2": {s6_ids[i]: ("complete" if i in (2, 3, 5) else "failed") for i in range(6)},
    }
    e02_curve = oracle_report(sample6, sc_systems)
    greedy_k2_covered = round(e02_curve[1]["C"] * 6)
    exact_k2_best = max(
        sum(1 for bid in s6_ids if sc_systems[m1][bid] == "complete" or sc_systems[m2][bid] == "complete")
        for m1, m2 in combinations(sorted(sc_systems.keys()), 2)
    )
    require_cond(greedy_k2_covered == 5 and exact_k2_best == 6, "E02_FAIL", f"greedy={greedy_k2_covered} exact={exact_k2_best}")

    # E-03: parse_judgment fail-open bypass when gold_assessments omitted + summarize({}, []) ZeroDivisionError
    e03_judge = parse_judgment('{"label": "complete"}', expected_gold_count=2)
    e03_zdiv = False
    try:
        summarize({}, [])
    except ZeroDivisionError:
        e03_zdiv = True
    require_cond(e03_judge["label"] == "complete" and "gold_assessments" not in e03_judge and e03_zdiv, "E03_FAIL", str(e03_judge))

    return {
        "repo": "Tencent/ElephantBench",
        "commit_sha": head,
        "dataset_sha256_verified": True,
        "dataset_records": len(rows),
        "dataset_unique_groups": unique_groups,
        "dataset_gold_count_distribution": {str(k): v for k, v in gold_dist.items()},
        "aletheia_mutate_v1_1_summary": {
            "total_mutants": tot_muts,
            "killed": tot_killed,
            "survived": tot_muts - tot_killed,
            "kill_rate_fraction": f"{tot_killed}/{tot_muts}",
            "per_module": mut_reports,
        },
        "logic_and_math_findings": {
            "E-01_sheaf_union_vs_myopic_oracle": {
                "upstream_oracle_C": str(e01_upstream_c),
                "sheaf_facet_union_C": str(e01_sheaf_c),
                "confirmed": True,
            },
            "E-02_greedy_vs_exact_k2_set_cover": {
                "greedy_k2_covered": f"{greedy_k2_covered}/6",
                "exact_k2_optimal_covered": f"{exact_k2_best}/6",
                "greedy_selected_order": [row["added"] for row in e02_curve],
                "confirmed": True,
            },
            "E-03_fail_open_judge_and_empty_zdiv": {
                "omitted_assessments_accepted_complete": True,
                "summarize_empty_zero_division_error": e03_zdiv,
                "confirmed": True,
            },
        },
    }


def run_all() -> Dict[str, Any]:
    zai_rep = audit_zai_glm_simple_evals()
    wave_rep = audit_tencent_wave_mcp()
    eb_rep = audit_tencent_elephantbench()
    return {
        "instrument": "tencent_zai_verifier_tomography",
        "epistemic_status": "VERIFIED",
        "zai_glm_simple_evals": zai_rep,
        "tencent_wave_mcp": wave_rep,
        "tencent_elephantbench": eb_rep,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Round-3 Arm R3-3: Tencent & zai-org Verifier Tomography")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON")
    args = parser.parse_args(argv)
    rep = run_all()
    if args.json:
        print(json.dumps(rep, indent=2, sort_keys=True))
    else:
        z = rep["zai_glm_simple_evals"]
        w = rep["tencent_wave_mcp"]
        e = rep["tencent_elephantbench"]
        print("=== Round-3 Arm R3-3: Tencent & zai-org Verifier Tomography ===")
        print(f"1. zai-org/glm-simple-evals ({z['commit_sha'][:10]}):")
        print(f"   R4 -O flips: 3/3 confirmed (01/2, double \\text{{}}, \\fbox{{42}} -> None vs '2')")
        print(f"   Grader bypasses reproduced: {len(z['grader_cases_reproduced'])}/9 + LLM 'yes' substring=True")
        print(f"2. Tencent/wave-mcp ({w['commit_sha'][:10]}):")
        print(f"   4-state SV / predicate defects reproduced: {len(w['findings'])}/4 (T-W01..T-W04)")
        print(f"3. Tencent/ElephantBench ({e['commit_sha'][:10]}):")
        ms = e["aletheia_mutate_v1_1_summary"]
        print(f"   Dataset SHA256SUMS OK: {e['dataset_records']} rows, {e['dataset_unique_groups']} groups, 2 golds/item")
        print(f"   aletheia mutate v1.1: killed={ms['kill_rate_fraction']} ({ms['survived']} surviving guards)")
        print("   Logic/math: E-01 Sheaf union 1 vs 0, E-02 Exact k=2 6/6 vs Greedy 5/6, E-03 fail-open & ZeroDiv confirmed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
