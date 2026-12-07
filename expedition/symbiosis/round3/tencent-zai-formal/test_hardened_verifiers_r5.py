#!/usr/bin/env python3
"""
R1-R5 Mutation-Killing Verification Suite for `hardened_exact_verifiers.py`.

Exercises every positive, negative, and exact boundary condition across all three
hardened verifiers (`zai-org` exact math grader, `Tencent/wave-mcp` 4-state SV evaluator,
and `Tencent/ElephantBench` fail-closed judge/metrics/sheaf-oracle) targeting 100.0%
refusal-site and boundary-comparison kill rate via `aletheia mutate`.

Zero bare `assert`s; R4-clean under `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`.
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
from typing import Any, Callable

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import hardened_exact_verifiers as h  # noqa: E402


def require_cond(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"TEST_FAILED: {msg}")


def expect_raises(
    exc_cls: type[BaseException],
    fn: Callable[[], Any],
    label: str,
    match: str | None = None,
) -> None:
    try:
        fn()
    except exc_cls as exc:
        if match is not None and match not in str(exc):
            raise RuntimeError(f"UNEXPECTED_{exc_cls.__name__}_MSG ({label}): {exc!r} missing {match!r}")
        return
    raise RuntimeError(f"EXPECTED_{exc_cls.__name__}_NOT_RAISED: {label}")


def run_all_tests() -> int:
    groups = 0

    # 1. Hardened boxed extraction & exact math grader (closing Z-01..Z-09 + -O)
    require_cond(h.hardened_extract_boxed(r"Step: \boxed{1 + {2}}") == "1 + {2}", "nested boxed")
    require_cond(h.hardened_extract_boxed(r"Step: \fbox{42}") == "42", "fbox 42")
    require_cond(h.hardened_extract_boxed(r"\boxed{1} then \fbox{9}") == "9", "fbox after boxed")
    require_cond(h.hardened_extract_boxed("no box here") is None, "no box")
    require_cond(h.hardened_extract_boxed("012345abc}rest") is None, "no box with stray brace")
    require_cond(h.hardened_extract_boxed(r"\boxed{unclosed") is None, "unclosed box")
    expect_raises(ValueError, lambda: h.hardened_extract_boxed(123), "non-str extract")  # type: ignore[arg-type]

    require_cond(h.hardened_exact_math_grade("1,999.99999999", "1999") is False, "Z-01 rejects 1999")
    require_cond(h.hardened_exact_math_grade("1,999.99999999", "2000") is False, "Z-01 rejects 2000")
    require_cond(h.hardened_exact_math_grade("1,000", "1000") is True, "comma exact")
    require_cond(h.hardened_exact_math_grade("1000000000000000001", "1000000000000000000") is False, "Z-02 int64 exact")
    require_cond(h.hardened_exact_math_grade("50%", "1/2") is True, "Z-03 50% == 1/2")
    require_cond(h.hardened_exact_math_grade(r"50\%", r"\frac{1}{2}") is True, "latex % == frac")
    require_cond(h.hardened_exact_math_grade("50%", "50") is False, "Z-03 50% != 50")
    require_cond(h.hardened_exact_math_grade("10/2", "5") is True, "Z-08 10/2 == 5")
    require_cond(h.hardened_exact_math_grade("1 or 2", "1 and 2") is False, "Z-04 or != and")
    require_cond(h.hardened_exact_math_grade("9=5", "5") is False, "Z-05 9=5 != 5")
    require_cond(h.hardened_exact_math_grade("", "$") is False, "Z-06 empty != $")
    require_cond(h.hardened_exact_math_grade("", "") is False, "empty == empty rejected")
    require_cond(h.hardened_exact_math_grade("  ", "$$") is False, "blank vs empty $$ rejected")
    require_cond(h.hardened_exact_math_grade("$5$", "5") is True, "outer $ stripped")
    require_cond(h.hardened_exact_math_grade("lcm(4,6)", "l(4,6)") is False, "Z-07 lcm intact")
    require_cond(h.hardened_exact_math_grade("lcm(4, 6)", "lcm(4,6)") is False, "exact text")
    require_cond(h.hardened_exact_math_grade("x + 1", "x   +   1") is True, "ws normalized text")
    require_cond(h.hardened_exact_math_grade("5", "x") is False, "num vs text false")
    require_cond(h.hardened_exact_math_grade("%", "0") is False, "bare percent false")
    expect_raises(ValueError, lambda: h.hardened_exact_math_grade(5, "5"), "non-str given")  # type: ignore[arg-type]
    expect_raises(ValueError, lambda: h.hardened_exact_math_grade(r"\frac{1}{0}", "1"), "zero denom latex")
    expect_raises(ValueError, lambda: h.hardened_exact_math_grade("1/0", "1"), "zero denom slash")

    require_cond(h.hardened_judge_yes_no("Yes.") is True, "yes exact")
    require_cond(h.hardened_judge_yes_no(" no ") is False, "no exact")
    expect_raises(ValueError, lambda: h.hardened_judge_yes_no(True), "non-str judge")  # type: ignore[arg-type]
    expect_raises(ValueError, lambda: h.hardened_judge_yes_no("No, saying yes is wrong"), "Z-09 substring rejected")
    groups += 1

    # 2. Hardened 4-state SystemVerilog evaluator (closing T-W01..T-W04)
    expect_raises(ValueError, lambda: h.hardened_parse_sv_literal(123), "non-str sv lit")  # type: ignore[arg-type]
    expect_raises(ValueError, lambda: h.hardened_parse_sv_literal("0'b0"), "zero width sv lit")
    require_cond(h.hardened_parse_sv_literal("4'd1x") is None, "decimal x returns None")
    require_cond(h.hardened_parse_sv_literal("not_a_lit") is None, "bad lit returns None")
    require_cond(h.hardened_parse_sv_literal("1'b1") == h.SVValue("1", False), "width 1 exact boundary ok")
    require_cond(h.hardened_parse_sv_literal("4'hF") == h.SVValue("1111", False), "hex lit")
    require_cond(h.hardened_parse_sv_literal("3'o5") == h.SVValue("101", False), "oct lit")
    require_cond(h.hardened_parse_sv_literal("4'd5") == h.SVValue("0101", False), "dec lit")
    require_cond(h.hardened_parse_sv_literal("4'bx0") == h.SVValue("xxx0", False), "x-extend")

    expect_raises(ValueError, lambda: h.hardened_sv_eval("bad", lambda _n: None), "non-mapping node")  # type: ignore[arg-type]
    vf = lambda name: h.SVValue("01", False) if name == "s" else (h.SVValue("x1", False) if name == "sx" else None)
    require_cond(h.hardened_sv_eval({"k": "sig", "name": "s"}, vf) == h.SVValue("01", False), "sig lookup")
    require_cond(h.hardened_sv_eval({"k": "unknown"}, vf) is None, "unknown node")
    require_cond(h.hardened_sv_eval({"k": "un", "op": "Plus", "a": {"k": "const", "lit": "4'd3"}}, vf) == h.SVValue("0011", False), "unary plus")
    require_cond(h.hardened_sv_eval({"k": "un", "op": "Minus", "a": {"k": "sig", "name": "missing"}}, vf) is None, "unary missing")
    require_cond(h.hardened_sv_eval({"k": "un", "op": "Minus", "a": {"k": "sig", "name": "sx"}}, vf) == h.SVValue("xx", True), "unary minus x")
    require_cond(h.hardened_sv_eval({"k": "un", "op": "Bogus", "a": {"k": "const", "lit": "1"}}, vf) is None, "unary bogus")

    # T-W01..T-W03 live repair checks
    r_neg5_lt_2 = h.hardened_sv_eval({"k": "bin", "op": "LessThan", "l": {"k": "const", "lit": "-5"}, "r": {"k": "const", "lit": "2"}}, vf)
    require_cond(r_neg5_lt_2 == h.SVValue("1", False), "T-W01 -5 < 2 == 1")
    r_neg1_eq_1 = h.hardened_sv_eval({"k": "bin", "op": "Equality", "l": {"k": "un", "op": "Minus", "a": {"k": "const", "lit": "1"}}, "r": {"k": "const", "lit": "1"}}, vf)
    require_cond(r_neg1_eq_1 == h.SVValue("0", False), "T-W02 -1 == 1 == 0")
    r_neg1_neq_1 = h.hardened_sv_eval({"k": "bin", "op": "Inequality", "l": {"k": "un", "op": "Minus", "a": {"k": "const", "lit": "1"}}, "r": {"k": "const", "lit": "1"}}, vf)
    require_cond(r_neg1_neq_1 == h.SVValue("1", False), "T-W02 -1 != 1 == 1")
    r_sgt = h.hardened_sv_eval({"k": "bin", "op": "GreaterThan", "l": {"k": "const", "lit": "4'sb1111"}, "r": {"k": "const", "lit": "4'sb0000"}}, vf)
    require_cond(r_sgt == h.SVValue("0", False), "T-W03 4sb1111 > 4sb0000 == 0")
    r_seq = h.hardened_sv_eval({"k": "bin", "op": "Equality", "l": {"k": "const", "lit": "4'sb1111"}, "r": {"k": "const", "lit": "8'sb11111111"}}, vf)
    require_cond(r_seq == h.SVValue("1", False), "T-W03 4sb1111 == 8sb11111111 == 1")
    r_bx = h.hardened_sv_eval({"k": "bin", "op": "Equality", "l": {"k": "sig", "name": "sx"}, "r": {"k": "const", "lit": "2'b01"}}, vf)
    require_cond(r_bx == h.SVValue("x", False), "eq with x -> x")
    r_cx = h.hardened_sv_eval({"k": "bin", "op": "LessThan", "l": {"k": "sig", "name": "sx"}, "r": {"k": "const", "lit": "2'b01"}}, vf)
    require_cond(r_cx == h.SVValue("x", False), "cmp with x -> x")
    r_cmiss = h.hardened_sv_eval({"k": "bin", "op": "LessThan", "l": {"k": "sig", "name": "missing"}, "r": {"k": "const", "lit": "1"}}, vf)
    require_cond(r_cmiss == h.SVValue("x", False), "bin with None -> x")
    require_cond(h.hardened_sv_eval({"k": "bin", "op": "Bogus", "l": {"k": "const", "lit": "1"}, "r": {"k": "const", "lit": "1"}}, vf) is None, "bin bogus")
    require_cond(h.hardened_merge_truncation(False, {"a": True})["truncated"] is True, "T-W04 truncation preserved")
    require_cond(h.hardened_merge_truncation(False, {"a": False})["truncated"] is False, "no truncation ok")
    groups += 1

    # 3. Hardened ElephantBench judge, metrics, & sheaf-facet oracle (closing E-01..E-03)
    good_j = json.dumps({"label": "complete", "gold_assessments": [{"covered": True}, {"covered": True}], "material_contradictions": []})
    require_cond(h.hardened_parse_judgment(good_j, expected_gold_count=2)["label"] == "complete", "valid complete judge")
    part_j = json.dumps({"label": "partial", "gold_assessments": [{"covered": True}, {"covered": False}], "material_contradictions": []})
    require_cond(h.hardened_parse_judgment(part_j, expected_gold_count=2)["label"] == "partial", "valid partial judge")
    fail_j = json.dumps({"label": "failed", "gold_assessments": [{"covered": True}, {"covered": True}], "material_contradictions": ["wrong"]})
    require_cond(h.hardened_parse_judgment(fail_j, expected_gold_count=2)["label"] == "failed", "contradiction -> failed")

    one_j = json.dumps({"label": "complete", "gold_assessments": [{"covered": True}], "material_contradictions": []})
    expect_raises(ValueError, lambda: h.hardened_parse_judgment(one_j, expected_gold_count=1), "gold_count < 2")
    expect_raises(ValueError, lambda: h.hardened_parse_judgment(one_j, expected_gold_count=True), "gold_count bool")  # type: ignore[arg-type]
    expect_raises(ValueError, lambda: h.hardened_parse_judgment("[]", expected_gold_count=2), "non-dict json")
    expect_raises(
        ValueError,
        lambda: h.hardened_parse_judgment(
            json.dumps({"label": "bogus", "gold_assessments": [{"covered": True}, {"covered": True}], "material_contradictions": []}),
            expected_gold_count=2,
        ),
        "bad label",
        match="unknown judge label",
    )
    expect_raises(ValueError, lambda: h.hardened_parse_judgment('{"label":"complete"}', expected_gold_count=2), "E-03 omitted assessments rejected")
    expect_raises(ValueError, lambda: h.hardened_parse_judgment(json.dumps({"label": "complete", "gold_assessments": [{"covered": 1}, {"covered": True}], "material_contradictions": []}), 2), "non-bool covered rejected")
    expect_raises(ValueError, lambda: h.hardened_parse_judgment(json.dumps({"label": "complete", "gold_assessments": [{"covered": True}, {"covered": True}], "material_contradictions": ""}), 2), "non-list contradictions rejected")
    expect_raises(ValueError, lambda: h.hardened_parse_judgment(json.dumps({"label": "complete", "gold_assessments": [{"covered": True}, {"covered": False}], "material_contradictions": []}), 2), "inconsistent label rejected")

    # Metrics exact & negative guards
    s_ok = h.hardened_summarize_exact(["a", "b"], {"a": "complete", "b": "partial"})
    require_cond(s_ok["rates_exact"] == {"C": "1/2", "P": "1/2", "F": "0", "K": "1/2"}, "exact rates")
    s_all_fail = h.hardened_summarize_exact(["a"], {})
    require_cond(s_all_fail["rates_exact"]["K"] == "0", "avail == 0 -> K=0")
    expect_raises(ValueError, lambda: h.hardened_summarize_exact([], {}), "E-03 empty benchmark rejected")
    expect_raises(ValueError, lambda: h.hardened_summarize_exact(["a", "a"], {}), "dup benchmark id rejected")
    expect_raises(ValueError, lambda: h.hardened_summarize_exact(["a"], {"unknown": "complete"}), "unknown result id rejected")

    # Sheaf-facet oracle & exact k-cover boundaries
    sh = h.hardened_sheaf_oracle_cover(
        {"q0": 2, "q1": 2},
        {"A": {"q0": {0}, "q1": {0}}, "B": {"q0": {1}, "q1": {1}}},
        budget_k=2,
    )
    require_cond(sh["exact_optimal_C"] == "1", "E-01 sheaf union 100%")
    sh1 = h.hardened_sheaf_oracle_cover({"q0": 2}, {"A": {"q0": {0, 1}}, "B": {"q0": {0}}}, budget_k=1)
    require_cond(sh1["exact_optimal_C"] == "1", "k=1 exact boundary ok")
    expect_raises(ValueError, lambda: h.hardened_sheaf_oracle_cover({}, {"A": {}}, 1), "empty items")
    expect_raises(ValueError, lambda: h.hardened_sheaf_oracle_cover({"q0": 2}, {"A": {}}, 0), "k < 1")
    expect_raises(ValueError, lambda: h.hardened_sheaf_oracle_cover({"q0": 2}, {"A": {}}, 2), "k > num_models")
    expect_raises(ValueError, lambda: h.hardened_sheaf_oracle_cover({"q0": 2}, {"A": {}}, True), "k bool")  # type: ignore[arg-type]

    demo = h.run_demo()
    require_cond(demo["epistemic_status"] == "VERIFIED" and demo["elephantbench_repairs"]["exact_beats_greedy"] is True, "demo exact")
    groups += 1

    return groups


if __name__ == "__main__":
    n = run_all_tests()
    print(f"ROUND3_HARDENED_R5_OK: {n}/3 test groups passed")
