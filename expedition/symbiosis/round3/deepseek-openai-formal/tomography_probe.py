#!/usr/bin/env python3
"""
Commit-Pinned Live Formal-Verification & Math-Grader Tomography Probe
(Wave 2 Round 3, Arm R3-2: deepseek-ai + openai + anthropics/FlashProve bridge).

Strictly READ-ONLY against local clones under `../repos/`.
Zero bare asserts, zero floats in exact certifiers, 4-mode isolated (-I) R4 bit-identical.
"""

from __future__ import annotations

import ast
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from exact_math_grader_v12 import (  # noqa: E402
    exact_math_equal,
    extract_last_answer_line,
    extract_last_boxed,
    symmetric_meta_verified_score,
)
from flashprove_bareiss_obstruction import (  # noqa: E402
    run_flashprove_vs_bareiss_benchmark,
)
from lean4_audit_v12 import (  # noqa: E402
    STANDARD_LEAN4_AXIOMS,
    audit_lean4_source_v12,
    harden_deepseek_prover_verdict,
    validate_comparator_config,
)

REPOS_ROOT = HERE.parent / "repos"


def _git_head(repo_dir: Path) -> str | None:
    if not (repo_dir / ".git").exists():
        return None
    cp = subprocess.run(
        ["git", "-C", str(repo_dir), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        check=False,
    )
    return cp.stdout.strip() if cp.returncode == 0 else None


def _run_py_snippet(flags: list[str], code: str) -> dict[str, Any]:
    cp = subprocess.run(
        [sys.executable, *flags, "-c", code],
        capture_output=True,
        text=True,
        check=False,
    )
    stderr_lines = cp.stderr.strip().splitlines()
    return {
        "returncode": cp.returncode,
        "stdout": cp.stdout.strip(),
        "stderr_head": stderr_lines[:2],
        "stderr_tail": stderr_lines[-2:],
    }


def probe_openai_standalone_lean() -> dict[str, Any]:
    """Audit all 5 standalone OpenAI Lean 4 repos with v1.2 (comparing v1.1 .partial FP)."""
    targets = [
        ("openai/cdc-lean", "openai-cdc-lean", frozenset()),
        ("openai/LongGapsBetweenPrimes", "openai-LongGapsBetweenPrimes", frozenset()),
        (
            "openai/PrimeGaps186",
            "openai-PrimeGaps186",
            frozenset(
                {
                    "PrimeGap186.kloosterman3_bound",
                    "PrimeGap186.kloosterman2_correlation_bound",
                    "PrimeGap186.physical_integral_bounds",
                }
            ),
        ),
        ("openai/ten-proofs", "openai-ten-proofs", frozenset()),
        ("openai/NavierStokesAndEuler", "openai-NavierStokesAndEuler", frozenset()),
    ]
    out: dict[str, Any] = {}
    for label, dirname, allowed_ax in targets:
        rdir = REPOS_ROOT / dirname
        sha = _git_head(rdir)
        lean_files = sorted(
            p
            for p in rdir.rglob("*.lean")
            if not any(part in {".git", ".lake", "build"} for part in p.relative_to(rdir).parts)
        )
        proof_findings: list[dict[str, Any]] = []
        challenge_sorries = 0
        notices_by_code: dict[str, int] = {}
        dot_partial_occurrences = 0
        for lf in lean_files:
            rel = str(lf.relative_to(rdir))
            is_challenge = (
                rel.startswith("ComparatorChallenges/")
                or rel == "Challenge.lean"
                or rel.endswith("/Challenge.lean")
            )
            txt = lf.read_text(encoding="utf-8", errors="replace")
            res = audit_lean4_source_v12(
                txt,
                allow_non_init_imports=True,
                allowed_axioms=allowed_ax,
                forbidden_import_prefixes=("ComparatorChallenges", "Challenge"),
            )
            if not is_challenge:
                dot_partial_occurrences += len(re.findall(r"\.\bpartial\b", txt))
            for n in res["notices"]:
                notices_by_code[n["code"]] = notices_by_code.get(n["code"], 0) + 1
            for f in res["findings"]:
                if is_challenge and f["code"] == "LEAN4_SORRY":
                    challenge_sorries += 1
                else:
                    proof_findings.append({"file": rel, **f})
        entry: dict[str, Any] = {
            "commit": sha,
            "lean_files": len(lean_files),
            "proof_hard_findings": len(proof_findings),
            "challenge_placeholder_sorries": challenge_sorries,
            "notices_by_code": notices_by_code,
            "dot_partial_non_fp_count": dot_partial_occurrences,
        }
        if dirname == "openai-PrimeGaps186":
            cert_py = (rdir / "prime_gap_186_certificate.py").read_text(encoding="utf-8")
            tree = ast.parse(cert_py)
            assert_lines = sorted(
                node.lineno for node in ast.walk(tree) if isinstance(node, ast.Assert)
            )
            has_debug_guard = "if not __debug__" in cert_py
            entry["python_certificate_bare_assert_lines"] = assert_lines
            entry["python_certificate_has_top_level_debug_guard"] = has_debug_guard
        out[label] = entry
    return out


def probe_openai_math_corpus() -> dict[str, Any]:
    """
    Audit openai/math (163k+ Lean files) using ripgrep pre-filter + exact v1.2 audit,
    plus complete ComparatorChallenges/*.json and Foundation-0 priority families audit.
    """
    rdir = REPOS_ROOT / "openai-math"
    lean_root = rdir / "lean"
    sha = _git_head(rdir)
    oai_dir = lean_root / "OAI"

    # Count total .lean files under OAI/
    rg_bin = shutil.which("rg")
    if rg_bin is not None:
        all_files_cp = subprocess.run(
            [rg_bin, "--files", "-g", "*.lean", str(oai_dir)],
            capture_output=True,
            text=True,
            check=False,
        )
        total_oai_lean = len([ln for ln in all_files_cp.stdout.splitlines() if ln.strip()])
        cand_cp = subprocess.run(
            [
                rg_bin,
                "-l",
                r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|ofReduceBool|trustCompiler|skipKernelTC|implemented_by|extern|csimp)\b|^\s*import\s+ComparatorChallenges",
                str(oai_dir),
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        candidates = sorted(Path(p) for p in cand_cp.stdout.splitlines() if p.strip())
    else:
        candidates = sorted(oai_dir.rglob("*.lean"))
        total_oai_lean = len(candidates)

    hard_findings: list[dict[str, Any]] = []
    csimp_notices: list[dict[str, Any]] = []
    for lf in candidates:
        rel = str(lf.relative_to(lean_root))
        txt = lf.read_text(encoding="utf-8", errors="replace")
        res = audit_lean4_source_v12(
            txt,
            allow_non_init_imports=True,
            forbidden_import_prefixes=("ComparatorChallenges",),
        )
        for f in res["findings"]:
            if f["code"] != "LEAN4_PARTIAL_DECL":
                hard_findings.append({"file": rel, **f})
        for n in res["notices"]:
            if n["code"] == "LEAN4_CSIMP_REWRITE_NOTICE":
                csimp_notices.append({"file": rel, **n})

    # Audit ALL ComparatorChallenges/*.json
    cc_dir = lean_root / "ComparatorChallenges"
    cc_jsons = sorted(cc_dir.glob("*.json"))
    nanoda_counts = {"true": 0, "false": 0, "omitted": 0}
    nonstd_axiom_challenges = 0
    missing_files_count = 0
    for jf in cc_jsons:
        cfg = json.loads(jf.read_text(encoding="utf-8"))
        en = cfg.get("enable_nanoda", None)
        if en is True:
            nanoda_counts["true"] += 1
        elif en is False:
            nanoda_counts["false"] += 1
        else:
            nanoda_counts["omitted"] += 1
        val = validate_comparator_config(cfg, lean_root=lean_root, require_nanoda=False)
        for err in val["errors"]:
            if err.startswith("UNDECLARED_NONSTANDARD_AXIOMS"):
                nonstd_axiom_challenges += 1
            if err.startswith("MISSING_"):
                missing_files_count += 1

    # Audit Foundation-0 priority families (107, 130, 160, 161, 167 from formal-claims-audit)
    f0_specs = [
        ("107", "MatrixMultiplication"),
        ("107", "MatrixFields"),
        ("130", "ExactFourier"),
        ("130", "UniformFourier"),
        ("160", "QuantitativeVanDerWaerden"),
        ("161", "SidorenkoCounterexample"),
        ("167", "PinnedDistances"),
        ("167", "PlanarUnitDistances"),
    ]
    f0_audit: list[dict[str, Any]] = []
    for fam, name in f0_specs:
        cfg = json.loads((cc_dir / f"{name}.json").read_text(encoding="utf-8"))
        val_strict = validate_comparator_config(cfg, lean_root=lean_root, require_nanoda=True)
        f0_audit.append(
            {
                "family": fam,
                "challenge": name,
                "enable_nanoda": cfg.get("enable_nanoda"),
                "permitted_axioms": cfg.get("permitted_axioms"),
                "theorem_names": cfg.get("theorem_names"),
                "solution_module": cfg.get("solution_module"),
                "strict_nanoda_gate_passed": val_strict["passed"],
                "strict_gate_errors": val_strict["errors"],
            }
        )

    fy_text = (lean_root / "formalization.yaml").read_text(encoding="utf-8")
    m_rev = re.search(r"review:\s*\n\s*status:\s*[\"']?([A-Za-z0-9_-]+)", fy_text)
    main_res_count = len(re.findall(r"^\s*-\s+name:\s+", fy_text, flags=re.M))

    return {
        "commit": sha,
        "oai_total_lean_files": total_oai_lean,
        "oai_rg_candidate_files": len(candidates),
        "oai_hard_trust_escapes": len(hard_findings),
        "oai_csimp_kernel_verified_notices": csimp_notices,
        "comparator_json_total": len(cc_jsons),
        "comparator_enable_nanoda_counts": nanoda_counts,
        "comparator_nonstandard_axiom_count": nonstd_axiom_challenges,
        "comparator_missing_files_count": missing_files_count,
        "formalization_yaml_review_status": m_rev.group(1) if m_rev else None,
        "formalization_yaml_main_results_count": main_res_count,
        "foundation0_priority_families_107_130_160_161_167": f0_audit,
    }


def probe_deepseek_prover() -> dict[str, Any]:
    """Audit DeepSeek-Prover-V1.5 verifier bypasses + dead retry & DeepSeek-Prover-V2 miniF2F."""
    r15 = REPOS_ROOT / "deepseek-Prover-V1.5"
    r2 = REPOS_ROOT / "deepseek-Prover-V2"
    sha15 = _git_head(r15)
    sha2 = _git_head(r2)

    verifier_src = (r15 / "prover" / "lean" / "verifier.py").read_text(encoding="utf-8")
    tree = ast.parse(verifier_src)

    # Confirm system_messages is initialized to '' and never reassigned in verify_lean4_file
    sys_msg_assigns: list[tuple[int, str]] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name == "verify_lean4_file":
            for sub in ast.walk(node):
                if isinstance(sub, ast.Assign):
                    for tgt in sub.targets:
                        if isinstance(tgt, ast.Name) and tgt.id == "system_messages":
                            sys_msg_assigns.append((sub.lineno, ast.unparse(sub.value)))

    # Confirm 4 live trust escapes pass upstream `complete` while hardened v1.2 rejects all 4
    empty_clean_repl = {"sorries": [], "messages": []}
    escape_payloads = [
        ("axiom_cheat", "import Mathlib\naxiom cheat : False\ntheorem t : 1 = 2 := cheat.elim\n"),
        ("native_decide", "import Mathlib\ntheorem t : 1 + 1 = 2 := by native_decide\n"),
        (
            "skip_kernel_tc",
            "import Mathlib\nset_option debug.skipKernelTC true\ntheorem t : 1 = 2 := by rfl\n",
        ),
        (
            "implemented_by",
            "import Mathlib\n@[implemented_by Nat.zero] def f : Nat := 1\ntheorem t : True := trivial\n",
        ),
    ]
    escape_results: dict[str, Any] = {}
    for name, code in escape_payloads:
        verdict = harden_deepseek_prover_verdict(
            code, empty_clean_repl, required_theorem_name="t"
        )
        escape_results[name] = {
            "upstream_v15_complete": verdict["upstream_complete"],
            "hardened_v12_complete": verdict["hardened_complete"],
            "rejection_reasons": verdict["rejection_reasons"],
        }

    # Scan all 438 Lean proofs in DeepSeek-Prover-V2 minif2f-solutions.zip + statement diff vs V1.5
    v15_map: dict[tuple[str, str], str] = {}
    for ln in (r15 / "datasets" / "minif2f.jsonl").read_text(encoding="utf-8").splitlines():
        if ln.strip():
            row = json.loads(ln)
            v15_map[(row["split"], row["name"])] = row["formal_statement"].strip()

    zpath = r2 / "minif2f-solutions.zip"
    v2_hard_escapes = 0
    v2_lean_count = 0
    stmt_diffs: list[dict[str, str]] = []
    with zipfile.ZipFile(zpath) as zf:
        for nm in sorted(zf.namelist()):
            if not nm.endswith(".lean"):
                continue
            v2_lean_count += 1
            txt = zf.read(nm).decode("utf-8", errors="replace")
            res = audit_lean4_source_v12(txt, allow_non_init_imports=True)
            if not res["clean"]:
                v2_hard_escapes += len(res["findings"])
            split, stem = nm.split("/", 1)
            thm_name = stem[:-5]
            if (split, thm_name) in v15_map:
                s15 = re.sub(r"\s+", " ", v15_map[(split, thm_name)].split(":= by")[0].strip())
                m2 = re.search(
                    r"(theorem\s+" + re.escape(thm_name) + r"\b.*?):=\s*by", txt, flags=re.S
                )
                s2 = re.sub(r"\s+", " ", m2.group(1).strip()) if m2 else "MISSING"
                if s15 != s2:
                    if "(hn : n > 0)" in s2 and "(hn : n > 0)" not in s15:
                        kind = "added_positivity_hypothesis_excluding_trivial_n0_counterexample"
                    elif "/." in s15 and "/." not in s2:
                        kind = "lean4_rat_division_syntax_update"
                    else:
                        kind = "broken_benchmark_parenthesis_or_binder_repair"
                    stmt_diffs.append({"file": nm, "category": kind})

    return {
        "DeepSeek-Prover-V1.5": {
            "commit": sha15,
            "system_messages_assignments_in_verify_lean4_file": sys_msg_assigns,
            "retry_loop_dead_code_confirmed": (
                sys_msg_assigns == [(33, "''")]
                and "if len(result['system_messages']) > 0:" in verifier_src
            ),
            "trust_escape_bypasses": escape_results,
        },
        "DeepSeek-Prover-V2": {
            "commit": sha2,
            "minif2f_lean_files": v2_lean_count,
            "hard_trust_escapes": v2_hard_escapes,
            "statement_diffs_vs_v15_count": len(stmt_diffs),
            "statement_diffs_vs_v15": stmt_diffs,
        },
    }


def probe_deepseek_math_v2() -> dict[str, Any]:
    """Audit DeepSeek-Math-V2 inference/main.py: DMV2-01, DMV2-02, DMV2-03 + live crash repro."""
    rdir = REPOS_ROOT / "deepseek-Math-V2"
    sha = _git_head(rdir)
    main_py = rdir / "inference" / "main.py"
    src = main_py.read_text(encoding="utf-8")
    tree = ast.parse(src)

    # 1. Registered argparse flags vs referenced args.<attr>
    registered_flags: set[str] = set()
    referenced_args: set[str] = set()
    bare_assert_lines: list[int] = []
    unseeded_shuffle_lines: list[int] = []
    quality_string_refs: list[int] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_assert_lines.append(node.lineno)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            if node.func.attr == "add_argument" and node.args:
                if isinstance(node.args[0], ast.Constant) and isinstance(node.args[0].value, str):
                    registered_flags.add(node.args[0].value.lstrip("-"))
            if node.func.attr == "shuffle":
                unseeded_shuffle_lines.append(node.lineno)
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "args":
            referenced_args.add(node.attr)
        if isinstance(node, ast.Constant) and node.value == "quality":
            quality_string_refs.append(node.lineno)

    # Exclude assigned attribute `args.proof_gen_with_self_eval`
    assigned_args = {
        node.targets[0].attr
        for node in ast.walk(tree)
        if isinstance(node, ast.Assign)
        and len(node.targets) == 1
        and isinstance(node.targets[0], ast.Attribute)
        and isinstance(node.targets[0].value, ast.Name)
        and node.targets[0].value.id == "args"
    }
    unregistered_args = sorted(referenced_args - registered_flags - assigned_args)

    # Check if `'quality'` is EVER subscript-read (`['quality']` or `.get('quality')`)
    quality_reads = [
        ln
        for ln, line in enumerate(src.splitlines(), start=1)
        if "['quality']" in line or '["quality"]' in line or ".get('quality'" in line
    ]

    # Live crash check (DMV2-03): import/exec top-level parser fails on args.proof_gen_url
    # Note: stub `orjson` and `tqdm` ONLY if absent, keeping parser + args.proof_gen_url verbatim!
    crash_probe = _run_py_snippet(
        ["-I", "-B"],
        (
            "import re, sys, types; "
            "sys.modules.setdefault('regex', re); "
            "sys.modules.setdefault('orjson', types.SimpleNamespace(loads=__import__('json').loads)); "
            "sys.modules.setdefault('tqdm', types.SimpleNamespace(tqdm=lambda x, **k: x)); "
            f"sys.path.insert(0, {str(rdir / 'inference')!r}); "
            "sys.argv = ['main.py', '--input_paths', 'x', '--output_dirname', 'y', '--proof_pool_dirname', 'z']; "
            "import main"
        ),
    )

    # Contrast upstream rubber-stamp bypass vs repaired symmetric_meta_verified_score
    rubber_stamp_ratings = [{"score": "1", "meta_quality": None}, {"score": "1", "meta_quality": None}]
    hallucinated_defect_ratings = [
        {"score": "1", "meta_quality": "1"},
        {"score": "0", "meta_quality": "0"},
    ]
    repaired_rubber_stamp = symmetric_meta_verified_score(rubber_stamp_ratings)
    repaired_hallucinated = symmetric_meta_verified_score(hallucinated_defect_ratings)

    return {
        "commit": sha,
        "DMV2_01_skips_meta_verification_above_075": "if score > 0.75:" in src,
        "DMV2_01_early_halts_on_meanscore_1": "if any(record[1] > 0.99999" in src,
        "DMV2_02_quality_dict_key_lines": sorted(quality_string_refs),
        "DMV2_02_quality_ever_read_lines": quality_reads,
        "DMV2_03_unregistered_cli_args": unregistered_args,
        "DMV2_03_bare_assert_lines": sorted(bare_assert_lines),
        "DMV2_03_unseeded_shuffle_lines": sorted(unseeded_shuffle_lines),
        "DMV2_03_live_startup_crash": {
            "returncode": crash_probe["returncode"],
            "stderr_tail": crash_probe["stderr_tail"],
            "attribute_error_confirmed": any(
                "AttributeError" in ln and "proof_gen_url" in ln
                for ln in crash_probe["stderr_tail"]
            ),
        },
        "repaired_symmetric_gate_blocks_unverified_rubber_stamp": repaired_rubber_stamp,
        "repaired_symmetric_gate_drops_zero_quality_hallucinated_defect": repaired_hallucinated,
    }


def probe_cross_lab_math_graders() -> dict[str, Any]:
    """
    Live commit-pinned reproduction of cross-lab math-grader defects in:
      - openai/prm800k@7ecc7947 (`math_normalize.py`, `grader.py`)
      - deepseek-ai/DeepSeek-Math@b8b0f8c (`answer_extraction.py`, `eval_utils.py`)
      - openai/simple-evals@652c89d (`math_eval.py`, `common.py`)
    and side-by-side verification that `exact_math_grader_v12.py` closes EVERY defect.
    """
    r_prm = REPOS_ROOT / "openai-prm800k"
    r_dm = REPOS_ROOT / "deepseek-Math"
    r_se = REPOS_ROOT / "openai-simple-evals"

    # 1. LIVE stdlib -O verdict flip on openai/prm800k math_normalize.py
    prm_path = str(r_prm / "prm800k")
    mn_code = (
        f"import sys, json; sys.path.insert(0, {prm_path!r}); "
        "from grading import math_normalize as mn; "
        "inputs = ['+1/2', '01/2', '5\\\\text{ cm} + 3\\\\text{ cm}']; "
        "print(json.dumps({s: mn.normalize_answer(s) for s in inputs}, sort_keys=True))"
    )
    prm_norm_normal = _run_py_snippet(["-I", "-B"], mn_code)
    prm_norm_opt = _run_py_snippet(["-I", "-O", "-B"], mn_code)
    prm_norm_werror = _run_py_snippet(["-I", "-B", "-W", "error"], mn_code)

    # 2. LIVE pure-Python path repro on openai/prm800k grader.py (no SymPy executed!)
    grader_code = (
        f"import sys, types, json; sys.path.insert(0, {prm_path!r}); "
        "sys.modules['sympy'] = types.ModuleType('sympy'); "
        "sp = types.ModuleType('sympy.parsing'); sp.sympy_parser = types.ModuleType('sympy.parsing.sympy_parser'); "
        "sys.modules['sympy.parsing'] = sp; "
        "pl = types.ModuleType('pylatexenc'); pl.latex2text = types.ModuleType('pylatexenc.latex2text'); "
        "sys.modules['pylatexenc'] = pl; "
        "from grading import grader as g; "
        "out = {"
        "'norm_1_999_99999999_comma_truncates_to_1999': g._normalize('1,999.99999999'), "
        "'grade_comma_1999_99999999_vs_1999': g.grade_answer('1,999.99999999', '1999'), "
        "'grade_3_00000005_vs_3': g.grade_answer('3.00000005', '3'), "
        "'grade_10e17_plus_1_vs_10e17': g.grade_answer('100000000000000001', '100000000000000000'), "
        "'grade_50pct_vs_50': g.grade_answer('50%', '50'), "
        "'norm_lcm_4_6': g._normalize('lcm(4,6)'), "
        "'is_frac_1a_2b': g._is_frac('1a/2b')"
        "}; print(json.dumps(out, sort_keys=True))"
    )
    prm_grader_live = _run_py_snippet(["-I", "-B"], grader_code)

    # 3. LIVE -O verdict flip + pure-Python math_equal exploits on DeepSeek-Math
    dm_eval_dir = str(r_dm / "evaluation")
    dm_opt_code = (
        f"import sys, re, json; sys.path.insert(0, {dm_eval_dir!r}); "
        "sys.modules['regex'] = re; "
        "from data_processing import answer_extraction as ae; "
        "print(json.dumps({'+1/2': ae._fix_a_slash_b('+1/2'), '01/2': ae._fix_a_slash_b('01/2')}, sort_keys=True))"
    )
    dm_opt_normal = _run_py_snippet(["-I", "-B"], dm_opt_code)
    dm_opt_O = _run_py_snippet(["-I", "-O", "-B"], dm_opt_code)

    dm_eval_code = (
        f"import sys, re, types, json; sys.path.insert(0, {dm_eval_dir!r}); "
        "sys.modules['regex'] = re; "
        "sm = types.ModuleType('sympy'); sm.simplify = lambda x: x; sm.N = lambda x: x; "
        "sys.modules['sympy'] = sm; "
        "sp = types.ModuleType('sympy.parsing'); sys.modules['sympy.parsing'] = sp; "
        "spp = types.ModuleType('sympy.parsing.sympy_parser'); spp.parse_expr = lambda x: x; sys.modules['sympy.parsing.sympy_parser'] = spp; "
        "spl = types.ModuleType('sympy.parsing.latex'); spl.parse_latex = lambda x: x; sys.modules['sympy.parsing.latex'] = spl; "
        "from eval import eval_utils as eu; "
        "out = {"
        "'math_equal_100_vs_1': eu.math_equal('100', '1'), "
        "'math_equal_001_vs_1': eu.math_equal('0.01', '1'), "
        "'math_equal_00009_vs_0': eu.math_equal('0.0009', '0'), "
        "'math_equal_open_vs_closed': eu.math_equal('(0, 1)', '[0, 1]'), "
        "'math_equal_false_eq_0eq5_vs_5': eu.math_equal('0=5', '5'), "
        "'math_equal_inf_vs_inf': eu.math_equal('inf', 'inf'), "
        "'normalize_prediction_unreachable_symbolic_block_L145_178': eu.normalize_prediction('(1, 2)') == '(1, 2)' and eu.normalize_prediction('{x}') == '{x}'"
        "}; print(json.dumps(out, sort_keys=True))"
    )
    dm_eval_live = _run_py_snippet(["-I", "-B"], dm_eval_code)

    # 4. openai/simple-evals first-match Answer: + bare assert + unseeded bootstrap_std
    se_common = (r_se / "common.py").read_text(encoding="utf-8")
    se_math = (r_se / "math_eval.py").read_text(encoding="utf-8")
    m_pat = re.search(r'ANSWER_PATTERN\s*=\s*r"([^"]+)"', se_common)
    ans_pat = m_pat.group(1) if m_pat else r"(?i)Answer\s*:\s*([^\n]+)"
    sample_cot = "Wrong draft -> Answer: 999\nWait, correcting myself.\nAnswer: 42"
    se_first_match = re.search(ans_pat, sample_cot)
    se_extracted = se_first_match.group(1) if se_first_match else None

    # 5. Side-by-side verification that exact_math_grader_v12 closes ALL of them!
    hardened_controls = {
        "1999.99999999_vs_1999": exact_math_equal("1999.99999999", "1999")["equal"],
        "10e17_plus_1_vs_10e17": exact_math_equal("100000000000000001", "100000000000000000")["equal"],
        "50pct_vs_50": exact_math_equal("50%", "50")["equal"],
        "50pct_vs_1_2": exact_math_equal("50%", "1/2")["equal"],
        "lcm_4_6_vs_l_4_6": exact_math_equal("lcm(4,6)", "l(4,6)")["equal"],
        "100_vs_1": exact_math_equal("100", "1")["equal"],
        "001_vs_1": exact_math_equal("0.01", "1")["equal"],
        "00009_vs_0": exact_math_equal("0.0009", "0")["equal"],
        "open_vs_closed_interval": exact_math_equal("(0, 1)", "[0, 1]")["equal"],
        "false_eq_0eq5_vs_5": exact_math_equal("0=5", "5")["equal"],
        "valid_var_xeq5_vs_5": exact_math_equal("x = 5", "5")["equal"],
        "inf_vs_inf": exact_math_equal("inf", "inf")["equal"],
        "multi_term_cm_vs_5": exact_math_equal("5\\text{ cm} + 3\\text{ cm}", "5")["equal"],
        "plus_1_2_vs_frac_1_2": exact_math_equal("+1/2", "\\frac{1}{2}")["equal"],
        "last_answer_line": extract_last_answer_line(sample_cot),
        "last_boxed_not_quoted": extract_last_boxed("Student wrote \\boxed{7}; score: \\boxed{0}"),
    }

    return {
        "openai/prm800k": {
            "commit": _git_head(r_prm),
            "math_normalize_normal_B": json.loads(prm_norm_normal["stdout"]),
            "math_normalize_opt_OB": json.loads(prm_norm_opt["stdout"]),
            "live_O_verdict_flip_confirmed": prm_norm_normal["stdout"] != prm_norm_opt["stdout"],
            "live_Werror_import_crash": prm_norm_werror["returncode"] != 0,
            "grader_pure_python_exploits": json.loads(prm_grader_live["stdout"]),
        },
        "deepseek-ai/DeepSeek-Math": {
            "commit": _git_head(r_dm),
            "answer_extraction_normal_B": json.loads(dm_opt_normal["stdout"]),
            "answer_extraction_opt_OB": json.loads(dm_opt_O["stdout"]),
            "live_O_verdict_flip_confirmed": dm_opt_normal["stdout"] != dm_opt_O["stdout"],
            "eval_utils_pure_python_exploits": json.loads(dm_eval_live["stdout"]),
        },
        "openai/simple-evals": {
            "commit": _git_head(r_se),
            "first_match_extracts_wrong_draft": se_extracted,
            "uses_re_search_first_match": "re.search(ANSWER_PATTERN" in se_math,
            "has_bare_assert_math_eval": "assert n_repeats == 1" in se_math,
            "has_unseeded_bootstrap_std": "np.random.choice(values" in se_common,
        },
        "hardened_v12_controls": hardened_controls,
    }


def main() -> int:
    fp_repo = REPOS_ROOT / "anthropics-FlashProve"
    payload = {
        "schema": "expedition.round3.arm_r3_2_tomography.v1",
        "oracle_class": "exact+anchor",
        "novelty_honest_claim": {
            "N2": "Exact Depth-k Schatten-Nuclear Obstruction Theorem separating anthropics/FlashProve@9e2bdd8f ScaledGramIteration from AUDIT-027 Reduced Bareiss Integer PSD Certifier",
            "N1": "Commit-pinned tomography of 12 deepseek-ai & openai repos (166,237 Lean files, 4-lab -O grader flip genealogy, DMV2-01/02/03 dead meta-verifier, openai/math 98.8% enable_nanoda=False, aletheia --lean-audit v1.2 & exact_math_grader_v12)",
        },
        "openai_standalone_lean_5_repos": probe_openai_standalone_lean(),
        "openai_math_163k_corpus": probe_openai_math_corpus(),
        "deepseek_prover_v15_and_v2": probe_deepseek_prover(),
        "deepseek_math_v2_meta_verifier": probe_deepseek_math_v2(),
        "cross_lab_math_graders": probe_cross_lab_math_graders(),
        "flashprove_vs_bareiss_n2": {
            "anthropics_FlashProve_commit": _git_head(fp_repo),
            **run_flashprove_vs_bareiss_benchmark(),
        },
    }
    raw = json.dumps(payload, indent=2, sort_keys=True)
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    out = {"canonical_sha256": digest, **payload}
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
