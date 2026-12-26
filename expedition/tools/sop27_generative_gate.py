#!/usr/bin/env python3
"""SOP-27 v2 Generative Multi-Axis Inversion & Anti-Skim Coverage Gate (LPI-149 / LPI-189).

Prevents descriptive 1-pass code summaries and partial-architecture skims (e.g.
3/18 engine modules) from silently clearing SOP-27 Why-Peel gates.

Checks 8 objective gates (G1..G8) over one or more peel markdown files:
  G1: Architecture coverage >= threshold (default 90% of required modules/dirs).
  G2: Derived-proof self-peel coverage (when derived proofs exist, peel must cover them).
  G3: Generative inversion axes present (minimal-axiom stripping, constraint-drop,
      higher-order/unextracted residuals, bottleneck bypass, cross-domain transfer/obstruction).
  G4: Law-3 trust-boundary audit + exact file:line citations
      (.lean/.py/.md/.tex/.rs/.c with backward-compatible .lean support).
  G5: Concrete new theorem targets paired with falsifiable Stage-1 kill gates.
  G6: Multi-family / multi-lens coverage (>=2 distinct model/lens reports for B3/B4).
  G7: Explicit per-wall T1..T4 False-Bedrock Sieve tests (never just "T1-T4" heading).
  G8: Explicit Gestalt Q1..Q3 puzzle-artwork recursive fold + inverse/cancellation self-peel.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from fractions import Fraction
from pathlib import Path


GENERATIVE_AXES: dict[str, tuple[str, ...]] = {
    "minimal_axiom_stripping": (
        "minimal axiom",
        "minimal-axiom",
        "minimum set of",
        "strip",
        "stage a",
        "bare operator",
    ),
    "constraint_drop_inversion": (
        "constraint-drop",
        "constraint drop",
        "drop the",
        "future-back",
        "inversion",
        "counterfactual",
    ),
    "higher_order_residuals": (
        "higher-order",
        "higher order",
        "unextracted",
        "higher taylor",
        "higher-rank",
        "higher rank",
        "latent",
    ),
    "bottleneck_bypass": (
        "bypass",
        "bottleneck",
        "multi-term",
        "abcmanyterms",
        "subspace",
        "vojta",
        "directly",
    ),
    "cross_domain_transfer_or_obstruction": (
        "cross-domain",
        "cross domain",
        "exact-operator",
        "exact operator",
        "obstruction",
        "strassen",
        "holographic",
        "spectral",
    ),
}

TRUST_TAGS = (
    "pure_mathlib",
    "pure mathlib",
    "custom_def",
    "hand-rolled",
    "trust boundary",
    "trust-boundary",
    "vacuity",
    "non-vacuous",
)

KILL_GATE_MARKERS = (
    "kill gate",
    "kill-gate",
    "falsifi",
    "stage-1",
    "stage 1",
    "obstruction",
)

FILE_LINE_RE = re.compile(
    r"[A-Za-z0-9_./-]+\.(?:lean|py|md|tex|rs|c):\d+"
)

FALSE_BEDROCK_TESTS: dict[str, tuple[str, ...]] = {
    "T1": ("prototype", "tooling", "imprint", "artifact"),
    "T2": ("basis", "metric", "coordinate", "gauge"),
    "T3": ("dual", "quotient", "inversion", "flip"),
    "T4": ("bedrock", "certificate", "false_bedrock_suspect", "false-bedrock"),
}

GESTALT_GATES: dict[str, tuple[str, ...]] = {
    "Q1": ("attractor", "universal"),
    "Q2": ("erasure", "boundary"),
    "Q3": ("piston", "collision", "dual"),
}

SELF_PEEL_MARKERS = (
    "inverse",
    "cancellation",
    "self-peel",
    "self peel",
    "recursive peel",
    "turn the why",
    "why? back",
)


def _load_corpus(paths: list[Path]) -> tuple[str, int]:
    chunks: list[str] = []
    non_empty = 0
    for p in paths:
        if p.is_file():
            txt = p.read_text(encoding="utf-8", errors="replace")
            if txt.strip():
                non_empty += 1
            chunks.append(txt)
    return "\n\n".join(chunks), non_empty


def evaluate_bundle(
    files: list[Path],
    required_modules: list[str],
    derived_targets: list[str],
    min_coverage_num: int = 9,
    min_coverage_den: int = 10,
    min_files_for_multi_lens: int = 2,
    min_file_line_citations: int = 10,
) -> dict[str, object]:
    text, non_empty_files = _load_corpus(files)
    low = text.lower()

    # G1: Architecture coverage (require explicit module path/code reference, not bare English word)
    missing_modules = []
    for m in required_modules:
        ml = m.lower()
        pat = re.compile(
            rf"(?:src/new/|new/|`|/|\.){re.escape(ml)}(?:/|\.lean|\b|`|_)",
            re.IGNORECASE,
        )
        if not pat.search(text):
            missing_modules.append(m)
    if required_modules:
        cov_frac = Fraction(len(required_modules) - len(missing_modules), len(required_modules))
        g1_pass = cov_frac >= Fraction(min_coverage_num, min_coverage_den)
    else:
        cov_frac = Fraction(1, 1)
        g1_pass = True

    # G2: Derived-proof self-peel coverage
    missing_derived = [d for d in derived_targets if d.lower() not in low]
    if derived_targets:
        der_frac = Fraction(len(derived_targets) - len(missing_derived), len(derived_targets))
        g2_pass = der_frac >= Fraction(min_coverage_num, min_coverage_den)
    else:
        der_frac = Fraction(1, 1)
        g2_pass = True

    # G3: Generative inversion axes
    axis_hits = {
        axis: any(tok in low for tok in tokens)
        for axis, tokens in GENERATIVE_AXES.items()
    }
    missing_axes = [k for k, v in axis_hits.items() if not v]
    g3_pass = len(missing_axes) == 0

    # G4: Law-3 trust-boundary audit + file:line grounding
    citations = set(FILE_LINE_RE.findall(text))
    lean_citations = {c for c in citations if ".lean:" in c}
    trust_hits = [t for t in TRUST_TAGS if t in low]
    g4_pass = len(citations) >= min_file_line_citations and len(trust_hits) >= 2

    # G5: Concrete new theorem targets + falsifiable kill gates
    kill_hits = sum(low.count(tok) for tok in KILL_GATE_MARKERS)
    theorem_hits = len(re.findall(r"\b(theorem|lemma|conjecture|metatheorem)\b", low))
    g5_pass = kill_hits >= 3 and theorem_hits >= 5

    # G6: Multi-family / multi-lens coverage
    g6_pass = non_empty_files >= min_files_for_multi_lens

    # G7: Explicit per-wall T1..T4 False-Bedrock Sieve (reject bare "T1-T4" heading)
    no_range = re.sub(r"\bT1\s*[–—-]\s*T4\b", " ", text, flags=re.IGNORECASE)
    sieve_missing: list[str] = []
    sieve_hits: dict[str, bool] = {}
    for tag, tokens in FALSE_BEDROCK_TESTS.items():
        has_tag = re.search(rf"\b{tag}\b", no_range, flags=re.IGNORECASE) is not None
        has_body = any(tok in low for tok in tokens)
        sieve_hits[tag] = has_tag and has_body
        if not sieve_hits[tag]:
            sieve_missing.append(tag)
    g7_pass = len(sieve_missing) == 0

    # G8: Explicit Gestalt Q1..Q3 fold + inverse/cancellation or self-peel check
    gestalt_missing: list[str] = []
    gestalt_hits: dict[str, bool] = {}
    for tag, tokens in GESTALT_GATES.items():
        has_tag = re.search(rf"\b{tag}\b", text, flags=re.IGNORECASE) is not None
        has_body = any(tok in low for tok in tokens)
        gestalt_hits[tag] = has_tag and has_body
        if not gestalt_hits[tag]:
            gestalt_missing.append(tag)
    self_peel_hits = [tok for tok in SELF_PEEL_MARKERS if tok in low]
    g8_pass = len(gestalt_missing) == 0 and len(self_peel_hits) > 0

    gates = {
        "G1_arch_coverage": {
            "pass": g1_pass,
            "covered": f"{cov_frac.numerator}/{cov_frac.denominator}",
            "missing": missing_modules,
        },
        "G2_derived_self_peel": {
            "pass": g2_pass,
            "covered": f"{der_frac.numerator}/{der_frac.denominator}",
            "missing": missing_derived,
        },
        "G3_generative_axes": {
            "pass": g3_pass,
            "missing": missing_axes,
        },
        "G4_law3_grounding": {
            "pass": g4_pass,
            "unique_citations": len(citations),
            "unique_lean_citations": len(lean_citations),
            "trust_markers": trust_hits,
        },
        "G5_concrete_targets_and_killgates": {
            "pass": g5_pass,
            "theorem_mentions": theorem_hits,
            "kill_gate_mentions": kill_hits,
        },
        "G6_multi_lens_count": {
            "pass": g6_pass,
            "non_empty_reports": non_empty_files,
            "required": min_files_for_multi_lens,
        },
        "G7_per_wall_T1_T4_sieve": {
            "pass": g7_pass,
            "hits": sieve_hits,
            "missing": sieve_missing,
        },
        "G8_gestalt_Q1_Q3_and_self_peel": {
            "pass": g8_pass,
            "gestalt_hits": gestalt_hits,
            "gestalt_missing": gestalt_missing,
            "self_peel_markers": self_peel_hits,
        },
    }
    overall = all(bool(g["pass"]) for g in gates.values())
    return {"verdict": "PASS" if overall else "FAIL", "gates": gates}


def _self_test() -> int:
    # Negative control: partial 3/18 descriptive summary MUST fail G1/G2/G3/G6
    tmp_dir = Path("/tmp/sop27_gate_selftest")
    tmp_dir.mkdir(parents=True, exist_ok=True)
    bad = tmp_dir / "bad_peel.md"
    bad.write_text(
        "# Descriptive Peel\nSeed (`Seed/Main.lean:10`), Zeta (`Zeta/CS.lean:20`), WittVanishing (`Witt/Main.lean:30`).\n",
        encoding="utf-8",
    )
    res_bad = evaluate_bundle(
        files=[bad],
        required_modules=["Seed", "Zeta", "WittVanishing", "ModP", "Lift", "Period", "Vojta", "Shimura"],
        derived_targets=["Erdos364", "FermatCatalan", "Beal"],
    )
    if res_bad["verdict"] != "FAIL":
        raise RuntimeError(f"Expected negative control FAIL, got {res_bad}")
    if res_bad["gates"]["G1_arch_coverage"]["pass"]:  # type: ignore[index]
        raise RuntimeError("Negative control unexpectedly passed G1")

    # Positive control: full multi-lens generative peel MUST pass all 8 gates
    good1 = tmp_dir / "good1.md"
    good2 = tmp_dir / "good2.md"
    cites = "\n".join(
        [
            "- `src/New/Mod0.lean:10`",
            "- `src/New/Mod1.lean:11`",
            "- `src/New/Mod2.lean:12`",
            "- `tools/mod3.py:13`",
            "- `tools/mod4.py:14`",
            "- `tools/mod5.py:15`",
            "- `docs/mod6.md:16`",
            "- `docs/mod7.md:17`",
            "- `notes/mod8.tex:18`",
            "- `notes/mod9.tex:19`",
            "- `src/mod10.rs:20`",
            "- `src/mod11.c:21`",
        ]
    )
    base_lines = [
        "# Generative Peel S1",
        "Modules: `Seed`, `Zeta`, `WittVanishing`, `ModP`, `Lift`, `Period`, `Vojta`, `Shimura`.",
        "Derived: Erdos364, FermatCatalan, Beal.",
        "Minimal-axiom stripping (Stage A -> bare operator) and constraint-drop future-back inversion.",
        "Higher-order unextracted residuals and bottleneck bypass via AbcManyTerms + Vojta.",
        "Cross-domain exact-operator transfer to Strassen spectrum or formal obstruction.",
        "Law-3 trust-boundary audit: PURE_MATHLIB_STRONG vs CUSTOM_DEF_FAITHFUL (non-vacuous).",
        "Theorem 1, Theorem 2, Lemma 3, Conjecture 4, Metatheorem 5.",
        "Stage-1 falsifiable kill gate 1, kill gate 2, kill gate 3.",
    ]
    sieve_lines = [
        "T1 prototype/tooling split: separates genuine math prototype from tooling artifact imprint.",
        "T2 basis/metric swap: swaps basis and metric to test coordinate gauge invariance.",
        "T3 dual/quotient/inversion flip: dual quotient inversion flip test.",
        "T4 true bedrock certificate (or FALSE_BEDROCK_SUSPECT): explicit bedrock certificate tag.",
    ]
    gestalt_lines = [
        "Q1 universal attractor: universal attractor check.",
        "Q2 erasure boundary: erasure boundary check.",
        "Q3 dual pistons / collision line: dual pistons collision line check.",
        "Inverse/cancellation self-peel: recursive peel turns the Why? back onto prior claims.",
    ]
    good1.write_text(
        "\n".join(base_lines + sieve_lines + gestalt_lines) + "\n" + cites + "\n",
        encoding="utf-8",
    )
    good2.write_text("# Adversarial Lens S2\nIndependent verification of Seed and Period.\n", encoding="utf-8")
    res_good = evaluate_bundle(
        files=[good1, good2],
        required_modules=["Seed", "Zeta", "WittVanishing", "ModP", "Lift", "Period", "Vojta", "Shimura"],
        derived_targets=["Erdos364", "FermatCatalan", "Beal"],
    )
    if res_good["verdict"] != "PASS":
        raise RuntimeError(f"Expected positive control PASS, got {res_good}")

    # Negative control G7: bare "T1-T4" heading without separate T1..T4 markers MUST fail G7
    neg_t = tmp_dir / "neg_t.md"
    neg_t.write_text(
        "\n".join(base_lines + ["## T1–T4 False-Bedrock Sieve (heading only)"] + gestalt_lines)
        + "\n" + cites + "\n",
        encoding="utf-8",
    )
    res_neg_t = evaluate_bundle(
        files=[neg_t, good2],
        required_modules=["Seed", "Zeta", "WittVanishing", "ModP", "Lift", "Period", "Vojta", "Shimura"],
        derived_targets=["Erdos364", "FermatCatalan", "Beal"],
    )
    if res_neg_t["verdict"] != "FAIL":
        raise RuntimeError(f"Expected T1-T4-only control FAIL, got {res_neg_t}")
    if res_neg_t["gates"]["G7_per_wall_T1_T4_sieve"]["pass"]:  # type: ignore[index]
        raise RuntimeError("T1-T4-only control unexpectedly passed G7")

    # Negative control G8: missing Q1/Q2/Q3 Gestalt gates MUST fail G8
    neg_q = tmp_dir / "neg_q.md"
    neg_q.write_text(
        "\n".join(base_lines + sieve_lines + ["Inverse/cancellation self-peel present."])
        + "\n" + cites + "\n",
        encoding="utf-8",
    )
    res_neg_q = evaluate_bundle(
        files=[neg_q, good2],
        required_modules=["Seed", "Zeta", "WittVanishing", "ModP", "Lift", "Period", "Vojta", "Shimura"],
        derived_targets=["Erdos364", "FermatCatalan", "Beal"],
    )
    if res_neg_q["verdict"] != "FAIL":
        raise RuntimeError(f"Expected missing-Gestalt control FAIL, got {res_neg_q}")
    if res_neg_q["gates"]["G8_gestalt_Q1_Q3_and_self_peel"]["pass"]:  # type: ignore[index]
        raise RuntimeError("Missing-Gestalt control unexpectedly passed G8")

    bad.unlink(missing_ok=True)
    good1.unlink(missing_ok=True)
    good2.unlink(missing_ok=True)
    neg_t.unlink(missing_ok=True)
    neg_q.unlink(missing_ok=True)
    tmp_dir.rmdir()
    print(
        json.dumps(
            {
                "self_test": "PASS",
                "neg_verdict": res_bad["verdict"],
                "pos_verdict": res_good["verdict"],
                "neg_t_verdict": res_neg_t["verdict"],
                "neg_q_verdict": res_neg_q["verdict"],
            }
        )
    )
    return 0


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description="SOP-27 v2 Generative Multi-Axis & Coverage Gate")
    ap.add_argument("--self-test", action="store_true", help="Run exact positive/negative self-tests")
    ap.add_argument("--files", nargs="*", default=[], help="Markdown peel report paths")
    ap.add_argument("--modules", nargs="*", default=[], help="Required architecture modules/directories")
    ap.add_argument("--derived", nargs="*", default=[], help="Required derived-proof names")
    ap.add_argument("--min-files", type=int, default=2, help="Min non-empty reports for G6")
    ap.add_argument("--min-citations", type=int, default=10, help="Min unique .lean:line citations for G4")
    args = ap.parse_args(argv)

    if args.self_test:
        return _self_test()

    if not args.files:
        ap.error("--files is required unless --self-test is set")

    result = evaluate_bundle(
        files=[Path(p) for p in args.files],
        required_modules=list(args.modules),
        derived_targets=list(args.derived),
        min_files_for_multi_lens=args.min_files,
        min_file_line_citations=args.min_citations,
    )
    print(json.dumps(result, indent=2))
    return 0 if result["verdict"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
