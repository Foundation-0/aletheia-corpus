#!/usr/bin/env python3
"""Exact line-indexed symbol tracer and audit extractor for Challenge.lean."""

import re
import sys
from pathlib import Path

CHALLENGE = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/raw/mit_gln_challenge.lean"
)

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
    r"(def|abbrev|structure|class|inductive|theorem|lemma|instance)\s+"
    r"([A-Za-z0-9_.'₀₁₂₃₄₅₆₇₈₉]+)"
)
NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.'₀₁₂₃₄₅₆₇₈₉]+)")
END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.'₀₁₂₃₄₅₆₇₈₉]+))?\s*$")
SEC_RE = re.compile(r"^\s*section(?:\s+([A-Za-z0-9_.'₀₁₂₃₄₅₆₇₈₉]+))?\s*$")


def parse_decls(lines: list[str]) -> list[dict]:
    """Parse declarations with approximate namespace stack (respecting section/end)."""
    stack: list[tuple[str, str]] = []  # ("ns"|"sec", name)
    decls: list[dict] = []
    for idx, line in enumerate(lines, 1):
        m_sec = SEC_RE.match(line)
        if m_sec:
            stack.append(("sec", m_sec.group(1) or ""))
            continue
        m_ns = NS_RE.match(line)
        if m_ns:
            stack.append(("ns", m_ns.group(1)))
            continue
        m_end = END_RE.match(line)
        if m_end:
            target = m_end.group(1)
            if target:
                # pop until matching ns or sec
                for k in range(len(stack) - 1, -1, -1):
                    if stack[k][1] == target:
                        del stack[k:]
                        break
            elif stack:
                stack.pop()
            continue
        m_d = DECL_RE.match(line)
        if m_d:
            kind, name = m_d.group(1), m_d.group(2)
            ns_parts = [n for kind_, n in stack if kind_ == "ns" and n]
            fqn = ".".join(ns_parts + [name]) if ns_parts else name
            decls.append({"line": idx, "kind": kind, "name": name, "fqn": fqn, "header": line.strip()})
    return decls


def show_block(lines: list[str], start_line: int, max_lines: int = 35) -> str:
    out = []
    for i in range(start_line - 1, min(len(lines), start_line - 1 + max_lines)):
        if i > start_line - 1 and (
            DECL_RE.match(lines[i])
            or NS_RE.match(lines[i])
            or lines[i].strip() == "new_file"
            or (lines[i].strip().startswith("end") and not lines[i].startswith(" "))
        ):
            break
        out.append(f"L{i+1}: {lines[i]}")
    return "\n".join(out)


def main() -> int:
    lines = CHALLENGE.read_text(encoding="utf-8").splitlines()
    decls = parse_decls(lines)
    args = sys.argv[1:]
    if not args:
        print(f"Total parsed declarations: {len(decls)}")
        # Print summary of key targets
        targets = [
            "LocalCorrespondence.IsLocalLanglandsData",
            "LocalCorrespondence.LLC",
            "MainClauses.ArithmeticGeometry.Words",
            "MainClauses.ArithmeticGeometry.Model.GrandRiemann",
            "MainClauses.ArithmeticGeometry.Model.Ramanujan",
            "MainClauses.ArithmeticGeometry.GrandRiemannIsobaric",
            "MainClauses.ArithmeticGeometry.GrandRiemannCuspidal",
            "MainClauses.ArithmeticGeometry.GrandRiemannPairs",
            "MainClauses.ArithmeticGeometry.Congruence.SelbergBoundClassicalForms",
            "GeneralLinearForms.Main.Laplace",
            "SectionsAndComplements.SectionConjecture",
            "FormsAsCovers.Statement.IsCover",
            "FormsOfAllRanks.Statement.Eigenform",
            "GaussianFoundations.Points.PointsAreZeros",
            "GaussianFoundations.Points.ZerosArePoints",
            "GaussianFoundations.Points.HardExampleExists",
            "AbelianMotives.Shtukas",
            "AbelianMotives.Base",
            "ArthurParameters.ArthurRamanujanSplitReductive",
            "ArthurParameters.GenericIwahoriTemperedness",
            "Quarter.EigenvaluesAreAlgebraic",
            "MainClauses.ArithmeticGeometry.Congruence.EigenvalueOneQuarterClassicalForms",
            "GrothendieckKatz.GrothendieckConjecture",
            "FontaineMazurTheory.HasseWeilWithTrueFactors",
            "MainClauses.ArithmeticGeometry.Field.GeometricRepresentations",
            "MainClauses.ArithmeticGeometry.Model.AdicReciprocity",
            "MainClauses.ArithmeticGeometry.IsobaricReciprocity",
            "MainClauses.ArithmeticGeometry.RankinSelbergFactors",
        ]
        for t in targets:
            matches = [d for d in decls if d["fqn"] == t or d["fqn"].endswith("." + t)]
            if matches:
                for m in matches:
                    print(f"FOUND {t} -> L{m['line']} ({m['kind']} {m['fqn']})")
            else:
                # try suffix match on last component
                last = t.split(".")[-1]
                approx = [d for d in decls if d["name"] == last]
                print(f"APPROX {t} ({len(approx)}): " + ", ".join(f"L{a['line']}:{a['fqn']}" for a in approx[:6]))
        return 0

    mode = args[0]
    if mode == "find":
        pat = re.compile(args[1])
        for d in decls:
            if pat.search(d["fqn"]):
                print(f"L{d['line']:5d} {d['kind']:9s} {d['fqn']}")
    elif mode == "show":
        for tok in args[1:]:
            if tok.isdigit():
                print(show_block(lines, int(tok), 45))
                print("-" * 60)
            else:
                matches = [d for d in decls if d["fqn"] == tok or d["fqn"].endswith("." + tok)]
                if not matches:
                    print(f"NO MATCH: {tok}")
                for m in matches[:4]:
                    print(f"=== {m['fqn']} (L{m['line']}) ===")
                    print(show_block(lines, m["line"], 45))
    elif mode == "lines":
        s, e = int(args[1]), int(args[2])
        for i in range(max(1, s), min(len(lines), e) + 1):
            print(f"L{i}: {lines[i-1]}")
    else:
        print(f"Unknown mode: {mode}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
