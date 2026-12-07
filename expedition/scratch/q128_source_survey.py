#!/usr/bin/env python3
"""Read-only survey of S243, S244, S249, S250, and S259 Arm C TrigCReal Lean sources."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

EXPEDITION = Path.home() / "Projects" / "expedition"

TARGETS = {
    "S243": EXPEDITION / "track-s243-schur-steklov-pi-galois",
    "S244": EXPEDITION / "track-s244-lattice-isotropy-v120-pi-defect",
    "S249": EXPEDITION / "track-s249-pi-packing-covering-dichotomy",
    "S250": EXPEDITION / "track-s250-continuum-core-option2",
    "S259_ArmC": EXPEDITION / "track-s259-wall-breaker-continuum" / "arm_c_pisot_period" / "Lean",
}

DECL_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|axiom|opaque)\s+"
    r"([A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)

AXIOM_PRINT_RE = re.compile(r"^#print\s+axioms\s+([A-Za-z0-9_'.]+)", re.MULTILINE)
NAMESPACE_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.]+)", re.MULTILINE)
END_NS_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_.]+))?\s*$", re.MULTILINE)


def strip_lean_comments(src: str) -> str:
    """Nesting-aware Lean comment stripper preserving line numbers."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        c = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if c == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif c == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            elif c == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if c == '"':
            in_str = True
            out.append(c)
            i += 1
            continue
        if c == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
            continue
        if c == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        out.append(c)
        i += 1
    return "".join(out)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_lean_file(path: Path, rel: str) -> dict:
    raw = path.read_text(encoding="utf-8")
    cleaned = strip_lean_comments(raw)
    lines = cleaned.splitlines()
    raw_lines = raw.splitlines()
    ns_stack: list[str] = []
    decls: list[dict] = []
    print_axioms: list[str] = []

    for idx, line in enumerate(lines, start=1):
        s = line.strip()
        if not s:
            continue
        m_pa = AXIOM_PRINT_RE.match(s)
        if m_pa:
            print_axioms.append(m_pa.group(1))
            continue
        m_ns = NAMESPACE_RE.match(line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = END_NS_RE.match(line)
        if m_end:
            target = m_end.group(1)
            if ns_stack and (target is None or ns_stack[-1] == target):
                ns_stack.pop()
            continue
        m_decl = DECL_RE.match(line)
        if m_decl:
            kind, name = m_decl.group(1), m_decl.group(2)
            # Capture signature up to := or where (max 8 lines)
            sig_parts = []
            for j in range(idx - 1, min(len(lines), idx + 7)):
                part = lines[j].strip()
                if ":=" in part:
                    sig_parts.append(part.split(":=", 1)[0].strip())
                    break
                if part.startswith("where"):
                    break
                sig_parts.append(part)
            sig = " ".join(p for p in sig_parts if p)
            if len(sig) > 220:
                sig = sig[:217] + "..."
            qual = ".".join(ns_stack + [name]) if ns_stack else name
            decls.append({
                "line": idx,
                "kind": kind,
                "name": name,
                "qualified": qual,
                "sig": sig,
            })

    # Keyword / angle-family signals in raw text (including docstrings!)
    kw_patterns = {
        "chebyshev": r"\bchebyshev|cheb[A-Za-z0-9_]*|T_n|T_k|2\s*\*?\s*cos",
        "niven": r"\bniven\b|irrational|rational_multiple|theta/pi|θ/π",
        "cos_sin_trig": r"\bcosCReal\b|\bsinCReal\b|\barccos|\bpiCReal\b|\bcos\b|\bangle\b",
        "conditional_bridge": r"conditional|bridge|analytic|real\s+angle|continuum|TrigCReal",
        "root_systems": r"\bA_?[0-9n]\b|\bD_?[0-9n]\b|\bE_?[678]\b|\bB_?[0-9n]\b|\bC_?[0-9n]\b|\bF_?4\b|\bG_?2\b|\bH_?[34]\b|\bBW16\b|\bF16\b|\bLeech\b|\bLambda24\b|\bV120\b|\bV720\b|600-cell|120-cell|24-cell",
        "steklov_aquarius": r"Steklov|Aquarius|TaylorJet|Schur|Galois|ZPhi|golden|phi|sqrt5|sqrt2|sqrt3",
        "packing_covering_design": r"packing|covering|design|isotropy|spherical|kissing|decoupling|polytope",
    }
    signals = {}
    for k, pat in kw_patterns.items():
        hits = re.findall(pat, raw, flags=re.IGNORECASE)
        if hits:
            signals[k] = len(hits)

    # Extract rational fractions p/q mentioned near cos or chebyshev or theorem names
    counts_by_kind: dict[str, int] = {}
    for d in decls:
        counts_by_kind[d["kind"]] = counts_by_kind.get(d["kind"], 0) + 1

    return {
        "rel_path": rel,
        "sha256": sha256_file(path),
        "lines": len(raw_lines),
        "bytes": path.stat().st_size,
        "counts_by_kind": counts_by_kind,
        "print_axioms_count": len(print_axioms),
        "print_axioms": print_axioms,
        "signals": signals,
        "decls": decls,
    }


def main() -> None:
    report: dict = {"tracks": {}, "totals_s243_s244_s249": {}}
    agg_files = 0
    agg_theorems = 0
    agg_defs = 0
    agg_all_decls = 0
    agg_verify = 0

    for label, root in TARGETS.items():
        lean_files = sorted(
            p for p in root.rglob("*.lean") if ".lake" not in p.parts
        )
        # Also list non-lean top-level docs/reports for context
        other_files = sorted(
            str(p.relative_to(EXPEDITION))
            for p in root.rglob("*")
            if p.is_file() and ".lake" not in p.parts and p.suffix in {".md", ".json", ".py", ".toml"}
        )
        file_entries = []
        t_counts: dict[str, int] = {}
        t_verify = 0
        t_lines = 0
        for lf in lean_files:
            rel = str(lf.relative_to(EXPEDITION))
            info = parse_lean_file(lf, rel)
            file_entries.append(info)
            t_lines += info["lines"]
            t_verify += info["print_axioms_count"]
            for k, v in info["counts_by_kind"].items():
                t_counts[k] = t_counts.get(k, 0) + v

        thm_cnt = t_counts.get("theorem", 0) + t_counts.get("lemma", 0)
        def_cnt = t_counts.get("def", 0) + t_counts.get("abbrev", 0)
        all_cnt = sum(t_counts.values())

        report["tracks"][label] = {
            "rel_root": str(root.relative_to(EXPEDITION)),
            "lean_file_count": len(lean_files),
            "non_verify_lean_files": sum(1 for f in file_entries if not f["rel_path"].endswith("VerifyAxioms.lean")),
            "total_lines": t_lines,
            "counts_by_kind": t_counts,
            "theorem_plus_lemma": thm_cnt,
            "def_plus_abbrev": def_cnt,
            "all_decls": all_cnt,
            "verify_axioms_prints": t_verify,
            "other_files": other_files[:40],
            "files": file_entries,
        }
        if label in {"S243", "S244", "S249"}:
            agg_files += len(lean_files)
            agg_theorems += thm_cnt
            agg_defs += def_cnt
            agg_all_decls += all_cnt
            agg_verify += t_verify

    report["totals_s243_s244_s249"] = {
        "lean_files": agg_files,
        "theorem_plus_lemma": agg_theorems,
        "def_plus_abbrev": agg_defs,
        "all_decls": agg_all_decls,
        "verify_axioms_prints": agg_verify,
    }

    out_path = EXPEDITION / "scratch" / "q128_source_survey.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print("=== Q128 SOURCE SURVEY SUMMARY ===")
    for label, tr in report["tracks"].items():
        print(
            f"{label}: files={tr['lean_file_count']} (lib={tr['non_verify_lean_files']}) "
            f"lines={tr['total_lines']} thm+lem={tr['theorem_plus_lemma']} "
            f"def+abbr={tr['def_plus_abbrev']} all_decls={tr['all_decls']} "
            f"verify_prints={tr['verify_axioms_prints']} kinds={tr['counts_by_kind']}"
        )
        for fe in tr["files"]:
            print(
                f"  - {fe['rel_path']} | L={fe['lines']} | sha={fe['sha256'][:16]} | "
                f"kinds={fe['counts_by_kind']} | pa={fe['print_axioms_count']}"
            )
    print("TOTAL S243+S244+S249:", report["totals_s243_s244_s249"])
    print("JSON saved to:", str(out_path.relative_to(EXPEDITION)))


if __name__ == "__main__":
    main()
