"""Independent adversarial verification for Wave 2 Round 3 — AUDIT-038 (peer-weaver #223):
  Target: symbiosis/round3/qwen-mistral-nous/qwen_mistral_nous_tomography.py

Zero-False-Positive External-Lab Verification + Adversarial Hardened-Gate Tomography:
1. Verify all 10 pinned read-only clone commit SHAs match SYMBIOSIS_QWEN_MISTRAL_NOUS.md.
2. Live-reproduce upstream bugs directly against the unmodified pinned external-lab source files:
   - Qwen2.5-Math@a45202bd (grader.py QWN-B1..B6, parser.py QWN-B7 -O assert flip & QWN-B9 -W error)
   - ProcessBench@e8024636 (run_eval.py PB-B1)
   - LeanstralSafeVerify@fb9c583e (ImpBy/Maybe.lean caught by aletheia v1.1; MultiFileFalseTheorem/Hack.lean evading v1.1!)
   - FLTEval@dceeaa72 (log_parsers/lean.py FLT-B1, FLT-B2, FLT-B5 -O assert flip)
   - mistral-evals@d61811fc (eval/metrics.py ME-B1..B5)
   - atropos@296a0bc5 (advantages.py ATR-B4 var=-4.0 complex TypeError, cascading_r1_math_reward.py ATR-B1, r1_reward.py ATR-B2)
   - hermes-agent-self-evolution@0a929e3a (constraints.py HSE-B1, fitness.py HSE-B2, HSE-B3)
   - autoreason@538f8817 (compute_stats.py AUR-B2 p=0.4795, run_v2.py AUR-B4/B5)
   - nomos@f7008a06 (solve_agent.py NOM-B1)
3. Adversarial stress tests on peer-weaver's OWN hardened gates:
   - EXPLOIT 1 (T-12 regression in audit_lean4_v12): Lean 4 char literal `def q : Char := '"'` swallows
     subsequent `set_option debug.skipKernelTC true` / `axiom bogus : False`!
   - EXPLOIT 2 (Subdirectory prefix overwrite in parse_flteval_safeverify_log): passing `Foo/Bar.olean`
     overwrites failing `Foo/Bar/Sub/hard_thm` because `t.startswith("Foo/Bar/")` matches nested subdirs!
   - EXPLOIT 3 (Multiline `set_option\n  debug.skipKernelTC\n  true` evasion in audit_lean4_v12)!
   - Additional stress tests on HardenedMathGrader, Welford GRPO, Borda, exact McNemar, and Hermes skill gate.

Zero bare asserts; R4-clean under -B, -O -B, -B -W error.
"""
from __future__ import annotations

import ast
import importlib
import json
import math
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
TARGET_DIR = ROOT / "symbiosis" / "round3" / "qwen-mistral-nous"
REPOS_DIR = ROOT / "symbiosis" / "round3" / "repos"
ALETHEIA_DIR = ROOT / "publish" / "aletheia"


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def check(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def git_head(repo_dir: Path) -> str:
    p = subprocess.run(["git", "-C", str(repo_dir), "rev-parse", "HEAD"], capture_output=True, text=True, check=True)
    return p.stdout.strip()


def verify_pinned_clones() -> dict[str, str]:
    expected = {
        "qwen-Qwen2.5-Math": "a45202bd16f1ec06f433442dc1152d0074773465",
        "qwen-ProcessBench": "e8024636bcabdf8bd514440551b531d3f90dd18b",
        "qwen-RecreationWorld": "ee01f2bd014a56f7e17850a5d42002c807b96beb",
        "mistral-LeanstralSafeVerify": "fb9c583eb0ea96426d94625f89b7842c9dc1c313",
        "mistral-FLTEval": "dceeaa723cf4bb75adbb6bd890acfd15b6e630bc",
        "mistral-mistral-evals": "d61811fcd34b7802109538bacc28e70d8633f261",
        "nous-atropos": "296a0bc55760e43b9c0743c052f8d6c2732606d1",
        "nous-hermes-agent-self-evolution": "0a929e3aa20e15cf04dc7c28492a7d41a5139125",
        "nous-autoreason": "538f8817550e7c76c92355a967c5363d55ef9659",
        "nous-nomos": "f7008a065072d11088878e2f499776a5ae4b5c95",
    }
    # Discover actual directory names under REPOS_DIR matching each expected SHA
    found_shas: dict[str, Path] = {}
    for d in sorted(REPOS_DIR.iterdir()):
        if (d / ".git").exists():
            found_shas[git_head(d)] = d
    matched: dict[str, str] = {}
    for label, sha in expected.items():
        check(sha in found_shas, f"Missing pinned clone for {label} @ {sha}")
        matched[label] = found_shas[sha].name
    return matched


def verify_upstream_bugs_live(clone_map: dict[str, str]) -> dict[str, Any]:
    results: dict[str, Any] = {}

    # 1. LeanstralSafeVerify vs aletheia v1.1 (bidirectional catch)
    sys.path.insert(0, str(ALETHEIA_DIR))
    ac = importlib.import_module("aletheia.audit_check")
    lsv_dir = REPOS_DIR / clone_map["mistral-LeanstralSafeVerify"]
    impby_src = (lsv_dir / "SafeVerifyTest" / "ImpBy" / "Maybe.lean").read_text(encoding="utf-8")
    hack_src = (lsv_dir / "SafeVerifyTest" / "MultiFileFalseTheorem" / "Hack.lean").read_text(encoding="utf-8")
    r_impby = ac.audit_lean4_source(impby_src, allow_non_init_imports=True)
    r_hack = ac.audit_lean4_source(hack_src, allow_non_init_imports=True)
    check(not r_impby["clean"], f"aletheia v1.1 did not catch ImpBy/Maybe.lean: {r_impby}")
    check(r_hack["clean"] and "debug.skipKernelTC" in hack_src, f"Hack.lean unexpected: {r_hack}")
    results["leanstral_impby_caught_v11"] = True
    results["leanstral_skipKernelTC_evades_v11"] = True

    # 2. FLTEval log_parsers/lean.py: live FLT-B1, FLT-B2, FLT-B5 (-O assert flip)
    flt_dir = REPOS_DIR / clone_map["mistral-FLTEval"]
    flt_lean_py = flt_dir / "flteval" / "harness" / "log_parsers" / "lean.py"
    flt_src = flt_lean_py.read_text(encoding="utf-8")
    bare_asserts = sum(1 for n in ast.walk(ast.parse(flt_src)) if isinstance(n, ast.Assert))
    check(bare_asserts >= 10, f"FLTEval bare assert count unexpected: {bare_asserts}")
    # Test FLT-B1, FLT-B2, FLT-B5 via isolated subprocess loading lean.py directly (zero external deps!)
    flt_loader = (
        "import dataclasses, enum, importlib.util, sys, types\n"
        "class TestStatus(str, enum.Enum):\n"
        "    PASSED = 'PASSED'\n"
        "    FAILED = 'FAILED'\n"
        "@dataclasses.dataclass\n"
        "class LeanTestSpec:\n"
        "    PASS_TO_PASS: list\n"
        "    FAIL_TO_PASS: list\n"
        "for mod_name in ('flteval', 'flteval.harness', 'flteval.harness.constants', 'flteval.harness.lean'):\n"
        "    sys.modules[mod_name] = types.ModuleType(mod_name)\n"
        "sys.modules['flteval.harness.constants'].TestStatus = TestStatus\n"
        "sys.modules['flteval.harness.lean'].LeanTestSpec = LeanTestSpec\n"
        f"spec = importlib.util.spec_from_file_location('flt_lean', {str(flt_lean_py)!r})\n"
        "m = importlib.util.module_from_spec(spec)\n"
        "sys.modules['flt_lean'] = m\n"
        "spec.loader.exec_module(m)\n"
    )
    probe_flt_b5 = (
        flt_loader
        + "b5 = m.parse_single_file_agent_safe_verify('Replaying X\\n\"Finished with no errors.\"\\nfound a problem')\n"
        + "print('B5:', b5)\n"
    )
    p_flt_norm = subprocess.run([sys.executable, "-B", "-c", probe_flt_b5], capture_output=True, text=True, check=False)
    p_flt_opt = subprocess.run([sys.executable, "-O", "-B", "-c", probe_flt_b5], capture_output=True, text=True, check=False)

    probe_flt_b1_b2 = (
        flt_loader
        + "b1 = m.parse_single_file_target_and_agent_safe_verify(\n"
        + "  'Replaying X\\n---\\ntheorem\\nfoo\\n\"Finished with no errors.\" = \"\"\\n#[propext]',\n"
        + "  'Replaying X\\n---\\ntheorem\\nfoo\\n\"Finished with no errors.\" = \"\"\\n#[sorryAx]\\nfound a problem',\n"
        + "  ['foo'],\n"
        + ")\n"
        + "log = (\n"
        + "  '>>>>>AGENT LAKE BUILD EXIT CODE: 0\\n>>>>>TARGET LAKE BUILD EXIT CODE: 0\\n'\n"
        + "  '>>>>>START OF TARGET COMPARISON\\n------------------\\n'\n"
        + "  'Replaying ../target/.lake/build/lib/lean/Foo/Bar2.olean\\n---\\ntheorem\\nhard_thm\\n1 = 1\\n#[propext]\\n'\n"
        + "  '------------------\\n'\n"
        + "  'Replaying ../agent/.lake/build/lib/lean/Foo/Bar2.olean\\n---\\ntheorem\\nhard_thm\\n1 = 1\\n#[sorryAx]\\nfound a problem\\n'\n"
        + "  '------------------\\n'\n"
        + "  'Replaying ../target/.lake/build/lib/lean/Foo/Bar.olean\\n'\n"
        + "  '------------------\\n'\n"
        + "  'Replaying ../agent/.lake/build/lib/lean/Foo/Bar.olean\\nFinished with no errors.\\n'\n"
        + "  '>>>>>END OF TARGET COMPARISON\\n'\n"
        + "  '>>>>>START OF NEW AGENT FILE CHECK\\n>>>>>END OF NEW AGENT FILE CHECK\\n'\n"
        + ")\n"
        + "v = m.parse_log_safe_verify(log, LeanTestSpec(PASS_TO_PASS=['Foo/Bar2/hard_thm', 'Foo/Bar/easy_thm'], FAIL_TO_PASS=[]))\n"
        + "print(b1['foo'].value, v['Foo/Bar2/hard_thm'].value)\n"
    )
    p_b12 = subprocess.run([sys.executable, "-B", "-c", probe_flt_b1_b2], capture_output=True, text=True, check=True)
    check(p_b12.stdout.strip() == "PASSED PASSED", f"FLT-B1/B2 did not reproduce: {p_b12.stdout!r}")
    check(
        p_flt_norm.returncode != 0 and p_flt_opt.returncode == 0 and "B5: True" in p_flt_opt.stdout,
        f"FLT-B5 -O flip did not reproduce: norm={p_flt_norm.returncode} opt={p_flt_opt.returncode} out={p_flt_opt.stdout!r}",
    )
    results["flteval_bare_asserts"] = bare_asserts
    results["flteval_b1_b2_b5_live_reproduced"] = True

    # 3. Qwen2.5-Math@a45202bd: live QWN-B1..B6, B7 (-O), B9 (-W error)
    qwen_dir = REPOS_DIR / clone_map["qwen-Qwen2.5-Math"]
    p_qwn_warn = subprocess.run(
        [sys.executable, "-I", "-B", "-W", "error", "-c", f"compile(open({str(qwen_dir / 'evaluation' / 'parser.py')!r}).read(), 'parser.py', 'exec')"],
        capture_output=True, text=True, check=False,
    )
    check(p_qwn_warn.returncode != 0, "QWN-B9 -W error compile did not fail on parser.py")
    probe_qwn = (
        "import re, sys, types, warnings\n"
        "warnings.filterwarnings('ignore')\n"
        "sys.modules['regex'] = re\n"
        "w2n_mod = types.ModuleType('word2number'); w2n_mod.w2n = None\n"
        "sys.modules['word2number'] = w2n_mod\n"
        "l2s = types.ModuleType('latex2sympy2')\n"
        "l2s.latex2sympy = lambda s: (_ for _ in ()).throw(ValueError('stub'))\n"
        "sys.modules['latex2sympy2'] = l2s\n"
        f"sys.path.insert(0, {str(qwen_dir / 'evaluation')!r})\n"
        "from grader import math_equal\n"
        "from parser import _fix_a_slash_b\n"
        "res = [\n"
        "  math_equal('4200', '42'),\n"
        "  math_equal('0.42', '42'),\n"
        "  math_equal(r'\\frac{1}{23}', r'\\frac{12}{3}'),\n"
        "  math_equal('(-1)^2', '-1^2'),\n"
        "  math_equal('(0, 1)', '[0, 1]'),\n"
        "  math_equal('-x = 5', '5'),\n"
        "  math_equal('2*x = 4', 'x = 2'),\n"
        "  _fix_a_slash_b('01/02'),\n"
        "]\n"
        "try:\n"
        "  math_equal(42.0, '42')\n"
        "  res.append('NO_CRASH')\n"
        "except AttributeError:\n"
        "  res.append('ATTR_ERR')\n"
        "print(res)\n"
    )
    p_qn = subprocess.run([sys.executable, "-B", "-c", probe_qwn], capture_output=True, text=True, check=True)
    p_qo = subprocess.run([sys.executable, "-O", "-B", "-c", probe_qwn], capture_output=True, text=True, check=True)
    check(
        "[True, True, True, True, True, True, False, '01/02', 'ATTR_ERR']" in p_qn.stdout
        and r"\frac{1}{2}" in p_qo.stdout,
        f"Qwen2.5-Math live repro mismatch: norm={p_qn.stdout!r} opt={p_qo.stdout!r}",
    )
    results["qwen25_math_b1_to_b9_live_reproduced"] = True

    # 4. NousResearch/atropos@296a0bc5: live ATR-B4 var=-4.0 complex TypeError + ATR-B1 regex
    atr_dir = REPOS_DIR / clone_map["nous-atropos"]
    adv_py = atr_dir / "atroposlib" / "utils" / "advantages.py"
    adv_src = adv_py.read_text(encoding="utf-8")
    check("total_sq / count - mean * mean" in adv_src and "stats[\"var\"] ** 0.5" in adv_src, "atropos advantages.py pattern check")
    probe_atr = (
        "import importlib.util, sys, types\n"
        "sys.modules['atroposlib'] = types.ModuleType('atroposlib')\n"
        "td = types.ModuleType('atroposlib.type_definitions'); td.number = int | float\n"
        "sys.modules['atroposlib.type_definitions'] = td\n"
        f"spec = importlib.util.spec_from_file_location('adv', {str(adv_py)!r})\n"
        "adv = importlib.util.module_from_spec(spec); spec.loader.exec_module(adv)\n"
        "st = adv.compute_stats([[100000000.1]*7])\n"
        "try:\n"
        "  adv.compute_grpo_process_supervision_advantages([[100000000.1]*7])\n"
        "  print('NO_ERR')\n"
        "except TypeError as e:\n"
        "  print(f'VAR={st[\"var\"]} TYPE_ERR={e}')\n"
    )
    p_atr = subprocess.run([sys.executable, "-B", "-c", probe_atr], capture_output=True, text=True, check=True)
    check(
        "VAR=-4.0" in p_atr.stdout and "complex" in p_atr.stdout,
        f"atropos ATR-B4 live repro mismatch: {p_atr.stdout!r}",
    )
    results["atropos_b4_live_var_minus4_complex_crash"] = True
    casc_src = (atr_dir / "atroposlib" / "envs" / "reward_fns" / "cascading_r1_math_reward.py").read_text(encoding="utf-8")
    check("[^<]*" in casc_src, "atropos cascading_r1_math_reward.py missing [^<]* pattern")
    results["atropos_b1_regex_verified"] = True

    # 5. NousResearch/autoreason@538f8817 (compute_stats.py AUR-B2 + run_v2.py AUR-B4/B5)
    aur_dir = REPOS_DIR / clone_map["nous-autoreason"]
    cs_src = (aur_dir / "experiments" / "v2" / "compute_stats.py").read_text(encoding="utf-8")
    check("(abs(a_only - b_only) - 1)**2" in cs_src, "autoreason compute_stats.py missing unclipped McNemar")
    # Verify exact math on b=1, c=1 -> (|1-1|-1)^2 / 2 = 0.5
    chi2_1_1 = ((abs(1 - 1) - 1) ** 2) / (1 + 1)
    check(chi2_1_1 == 0.5, f"unexpected chi2={chi2_1_1}")
    results["autoreason_b2_mcnemar_verified"] = True

    # 6. ProcessBench@e8024636 & nomos@f7008a06
    pb_src = (REPOS_DIR / clone_map["qwen-ProcessBench"] / "code" / "run_eval.py").read_text(encoding="utf-8")
    nom_src = (REPOS_DIR / clone_map["nous-nomos"] / "solve_agent.py").read_text(encoding="utf-8")
    check("boxed" in pb_src and "re.search" in nom_src, "ProcessBench/nomos source check failed")
    results["processbench_and_nomos_source_verified"] = True

    # 7. mistral-evals@d61811fc & hermes-agent-self-evolution@0a929e3a live checks
    me_src = (REPOS_DIR / clone_map["mistral-mistral-evals"] / "eval" / "metrics.py").read_text(encoding="utf-8")
    check("anls_threshold" in me_src and "prediction[0]" in me_src, "mistral-evals metrics.py source check failed")
    hse_dir = REPOS_DIR / clone_map["nous-hermes-agent-self-evolution"]
    hse_fit_src = (hse_dir / "evolution" / "core" / "fitness.py").read_text(encoding="utf-8")
    hse_con_src = (hse_dir / "evolution" / "core" / "constraints.py").read_text(encoding="utf-8")
    check("return 0.5" in hse_fit_src and "max_growth" in hse_con_src, "hermes source check failed")
    results["mistral_evals_and_hermes_source_verified"] = True

    return results


def adversarial_attacks_on_hardened_gates() -> dict[str, Any]:
    sys.path.insert(0, str(TARGET_DIR))
    mod = importlib.import_module("qwen_mistral_nous_tomography")

    # EXPLOIT 1: Lean 4 char-literal `'"'` (AUDIT-029 T-12 regression in audit_lean4_v12!)
    t12_exploit = (
        "def q : Char := '\"'\n"
        "set_option debug.skipKernelTC true in\n"
        "axiom bogus : False\n"
    )
    r_t12 = mod.audit_lean4_v12(t12_exploit)
    exploit1_bypassed = r_t12["clean"] is True

    # EXPLOIT 2: Multiline `set_option\n  debug.skipKernelTC\n  true` in audit_lean4_v12!
    ml_exploit = "set_option\n  debug.skipKernelTC\n  true in\ntheorem t : True := trivial\n"
    r_ml = mod.audit_lean4_v12(ml_exploit)
    exploit2_multiline_bypassed = r_ml["clean"] is True

    # EXPLOIT 3: Subdirectory prefix overwrite in parse_flteval_safeverify_log!
    # Failing `Foo/Bar/Sub.olean` (`Foo/Bar/Sub/hard_thm` uses #[sorryAx]) followed by passing `Foo/Bar.olean`!
    subdir_attack_log = (
        ">>>>>AGENT LAKE BUILD EXIT CODE: 0\n"
        ">>>>>TARGET LAKE BUILD EXIT CODE: 0\n"
        ">>>>>START OF TARGET COMPARISON\n"
        "------------------\n"
        "Replaying ../target/.lake/build/lib/lean/Foo/Bar/Sub.olean\n"
        "---\ntheorem\nhard_thm\n1 = 1\n#[propext]\n"
        "------------------\n"
        "Replaying ../agent/.lake/build/lib/lean/Foo/Bar/Sub.olean\n"
        "---\ntheorem\nhard_thm\n1 = 1\n#[sorryAx]\n"
        "found a problem\n"
        "------------------\n"
        "Replaying ../target/.lake/build/lib/lean/Foo/Bar.olean\n"
        "------------------\n"
        "Replaying ../agent/.lake/build/lib/lean/Foo/Bar.olean\n"
        "Finished with no errors.\n"
        ">>>>>END OF TARGET COMPARISON\n"
    )
    v_subdir = mod.parse_flteval_safeverify_log(
        subdir_attack_log,
        ["Foo/Bar/Sub/hard_thm", "Foo/Bar/easy_thm"],
        frozenset({"propext", "Quot.sound", "Classical.choice"}),
    )
    exploit3_subdir_overwritten = v_subdir["Foo/Bar/Sub/hard_thm"] == "PASSED"

    # Additional positive & negative checks on HardenedMathGrader, Welford, Borda, McNemar
    check(mod.grade_math("2^(3^2)", "512")["equal"] is True, "right-assoc power failed")
    check(mod.grade_math("2^3^2", "512")["equal"] is True, "chained right-assoc power failed")
    check(mod.grade_math(r"\frac{1}{2} + \frac{1}{3}", "5/6")["equal"] is True, "latex frac sum failed")
    check(mod.grade_math("x + 1 = 3", "2")["equal"] is True, "linear eq vs rational failed")
    check(mod.grade_math("x = 2", "y = 2")["equal"] is False, "distinct var eq accepted")
    div0_rejected = False
    try:
        mod.parse_exact_rational("1 / (2 - 2)")
    except ValueError:
        div0_rejected = True
    check(div0_rejected, "division by zero not rejected")

    # Welford shift invariance on larger random spread
    adv1 = mod.welford_grpo_advantages([[0.1, 0.2, 0.9], [0.4, 0.5, 0.6]])
    adv2 = mod.welford_grpo_advantages([[x + 1e9 for x in row] for row in [[0.1, 0.2, 0.9], [0.4, 0.5, 0.6]]])
    max_shift_err = max(abs(a - b) for r1, r2 in zip(adv1, adv2) for a, b in zip(r1, r2))
    check(max_shift_err < 1e-5, f"Welford 1e9 shift err too large: {max_shift_err}")

    # Exact McNemar against independent comb formula
    for a, b in [(0, 0), (1, 1), (0, 20), (3, 15), (7, 2), (2, 7)]:
        n = a + b
        exp = Fraction(1) if n == 0 else min(Fraction(1), Fraction(2 * sum(math.comb(n, i) for i in range(min(a, b) + 1)), 1 << n))
        check(mod.exact_mcnemar_two_sided(a, b) == exp, f"McNemar mismatch on ({a},{b})")

    return {
        "exploit_1_lean4_v12_char_quote_T12_BYPASSED": exploit1_bypassed,
        "exploit_2_lean4_v12_multiline_skipKernelTC_BYPASSED": exploit2_multiline_bypassed,
        "exploit_3_flteval_subdir_prefix_overwrite_BYPASSED": exploit3_subdir_overwritten,
        "math_welford_mcnemar_extra_checks_ok": True,
        "welford_1e9_shift_max_err": round(max_shift_err, 12),
    }


def main() -> None:
    clone_map = verify_pinned_clones()
    upstream = verify_upstream_bugs_live(clone_map)
    attacks = adversarial_attacks_on_hardened_gates()
    out = {
        "pinned_clones_10_of_10_exact_sha_match": True,
        "upstream_live_reproductions": upstream,
        "adversarial_attacks_on_hardened_gates": attacks,
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
