#!/usr/bin/env python3
"""Build complete verified catalog & markdown appendix for kolinhuang0427/open-math-results."""
from __future__ import annotations

import ast
import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

EXPEDITION_ROOT = Path.home() / "Projects" / "expedition"
OMR_REPO = EXPEDITION_ROOT / "worktrees" / "open_math_results_ro"
OC_REPO = EXPEDITION_ROOT / "worktrees" / "open_conjectures_ro"
MAC_USERS_PREFIX = "/" + "Users" + "/"
LEAK_MARKERS = (MAC_USERS_PREFIX + "kolinhuang/", MAC_USERS_PREFIX + "kev/")
sys.path.insert(0, str(EXPEDITION_ROOT / "tools"))
import portal_ingest_interpose as pii  # noqa: E402

DOMAIN_RULES = [
    ("OEIS Sequences / Recurrences / CFs", lambda s, t: s.startswith("oeis-")),
    (
        "Open-Conjectures Refutations (P!=NP)",
        lambda s, t: s.startswith(
            ("algorithmic-method-", "communication-krw-", "magnification-meta-", "proof-complexity-", "rigidity-tensors-")
        ),
    ),
    (
        "Quantum Complexity & Clifford/Ising/SIC",
        lambda s, t: any(k in t for k in ("quantum", "clifford", "bqp", "qma", "ising", "hadamard", "paley", "sic ", "mq2")),
    ),
    (
        "Proof Complexity (Res/IPS/NS/SoS/DRAT)",
        lambda s, t: any(k in t for k in ("resolution", "nullstellensatz", "ips", "drat", "pigeonhole", "php", "frege", "proof complexity", "sum-of-squares", "cpls", "tseitin", "semspace")),
    ),
    (
        "Circuit & Algebraic Complexity / Rigidity",
        lambda s, t: any(k in t for k in ("circuit", "rigidity", "waring", "permanent", "immanant", "determinant", "formula", "monotone", "skew", "depth-3", "depth 3", "jacobian", "polynomial", "fourier", "xor", "branching program", "nc1", "ac0", "acc0", "tc0", "fooling")),
    ),
    (
        "Communication / Query / PRG / Meta",
        lambda s, t: any(k in t for k in ("communication", "query", "kolmogorov", "k-complexity", "prg", "pseudorandom", "fooling", "szk", "interactive proof", "oracle", "ma-round", "pp ", "bqtisp", "selector", "disperser", "martingale", "gale")),
    ),
    (
        "Formal Languages / Automata / Words",
        lambda s, t: any(k in t for k in ("automata", "automaton", "dfa", "nfa", "dpda", "cfg", "context-free", "syntactic", "monoid", "factorization", "thue-morse", "word", "alphabet", "omega-power", "finite language", "glushkov", "regular", "mso", "ltl", "synchroniz", "road coloring", "uf")),
    ),
    (
        "CSP / Universal Algebra / Clones / Logic",
        lambda s, t: any(k in t for k in ("clone", "polymorphism", "absorption", "maltsev", "csp", "qcsp", "tree duality", "sat", "horn", "gaifman", "fo(", "descriptive", "relational structure", "k-tuple", "trichotomy")),
    ),
    (
        "Graphs / Hypergraphs / Discrete Geometry",
        lambda s, t: any(k in t for k in ("graph", "clique", "biclique", "coloring", "chordal", "treewidth", "cutwidth", "hamilton", "berge", "matching", "monophonic", "hull", "feedback vertex", "tiling", "supertile", "triangul", "polytope", "simplicial", "ramsey", "turan", "crossing")),
    ),
    (
        "Number Theory / Modular / Algebra",
        lambda s, t: any(k in t for k in ("prime", "congruence", "supercongruence", "q-series", "modular", "totient", "sumset", "pisano", "gcd", "valuation", "partition", "symmetric polynomial", "poset", "catalan", "schur", "coxeter", "weyl", "root system", "wronskian", "abelian")),
    ),
]

EXPLICIT_LEAN_MAP = {
    "Balaji2015NodeQueryHereditary.lean": "balaji-1510.08267-node-query-hereditary",
    "CommunicationKrwStrictSupportTreeR1.lean": "communication-krw-strict-support-tree-r1",
    "GuruswamiLeeConj24.lean": "guruswami-tr15-105-symcsp-unimodal",
    "JuknaIndClique.lean": "jukna-1203.5414-ind-clique-np",
    "JuknaSchnitgerMinRank.lean": "jukna-1005.1009-minrank",
    "KptWronskianRoots.lean": "kpt-1205.1015-wronskian-roots",
    "Lautemann1998QgrpunBcCfl.lean": "lautemann-1998-qgrpun-bc-cfl",
    "NordstromRazborovConj1.lean": "nordstrom-0910.3127-conj1",
    "PalvolgyiLeafBalance.lean": "palvolgyi-1007.1841-leaf-balance",
    "ProofComplexityCplsChebPsdR1.lean": "proof-complexity-cpls-cheb-psd-r1",
    "SzczeparaConj131.lean": "szczepara-1996-minimal-clones",
}


def clean_cell(s: str, limit: int = 120) -> str:
    s = re.sub(r"\s+", " ", s.replace("|", "\\|")).strip()
    return s[:limit]


def py_deps(path: Path) -> tuple[list[str], bool, bool]:
    src = path.read_text(errors="replace")
    has_alarm = ("signal.alarm" in src) or ("SIGALRM" in src)
    has_assert = False
    imps: set[str] = set()
    try:
        tree = ast.parse(src)
        for n in ast.walk(tree):
            if isinstance(n, ast.Assert):
                has_assert = True
            elif isinstance(n, ast.Import):
                for a in n.names:
                    imps.add(a.name.split(".")[0])
            elif isinstance(n, ast.ImportFrom) and n.module:
                imps.add(n.module.split(".")[0])
    except SyntaxError:
        pass
    ext = sorted(i for i in imps if i in {"sympy", "mpmath", "pysat", "z3", "networkx", "numpy", "scipy"})
    return ext, has_assert, has_alarm


def main() -> int:
    readme = (OMR_REPO / "README.md").read_text(errors="replace")
    readme_rows = re.findall(
        r"^\|\s*(\d+)\s*\|\s*\[`([^`]+)`\]\(([^)]+)\)\s*\|\s*([^|]+)\|\s*([^|]+)\|\s*([^|]+)\|\s*([^|]+)\|",
        readme,
        re.M,
    )
    readme_map = {
        r[1]: {
            "idx": int(r[0]),
            "title": r[3].strip(),
            "verdict": r[4].strip(),
            "py": r[5].strip(),
            "lean": r[6].strip(),
        }
        for r in readme_rows
    }
    readme_bullets = set(
        re.findall(r"^- \[`OpenMath\.[A-Za-z0-9_]+`\]\(lean/OpenMath/([^)]+)\):", readme, re.M)
    )

    target_dirs = sorted(p.name for p in (OMR_REPO / "targets").iterdir() if p.is_dir())

    # Map all 65 Lean files
    lean_records = []
    target_to_lean: dict[str, list[str]] = defaultdict(list)
    for lf in sorted((OMR_REPO / "lean" / "OpenMath").glob("*.lean")):
        txt = lf.read_text(errors="replace")
        stripped = re.sub(r"/-.*?-/", " ", txt, flags=re.S)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        refs = [r for r in sorted(set(re.findall(r"targets/([a-zA-Z0-9._-]+)", txt))) if (OMR_REPO / "targets" / r).is_dir()]
        if not refs:
            refs = [td for td, rm in readme_map.items() if lf.name in rm["lean"]]
        if not refs and lf.name in EXPLICIT_LEAN_MAP:
            refs = [EXPLICIT_LEAN_MAP[lf.name]]
        for td in refs:
            target_to_lean[td].append(lf.name)
        imports = re.findall(r"^import\s+(\S+)", stripped, re.M)
        has_sorry = bool(re.search(r"\bsorry\b|\badmit\b", stripped))
        has_bad = bool(re.search(r"\bnative_decide\b|\bofReduceBool\b|\btrustCompiler\b|\bunsafe\b|\bgrind\b", stripped))
        axioms_decl = re.findall(r"^\s*axiom\s+(\S+)", stripped, re.M)
        print_ax = re.findall(r"#print\s+axioms\s+([^\n]+)", txt)
        n_thm = len(re.findall(r"^\s*(?:theorem|lemma)\s+", stripped, re.M))
        lean_records.append(
            {
                "file": lf.name,
                "lines": len(txt.splitlines()),
                "targets": refs,
                "n_theorems": n_thm,
                "n_print_axioms": len(print_ax),
                "has_sorry_or_admit": has_sorry,
                "has_native_unsafe_grind": has_bad,
                "custom_axioms": axioms_decl,
                "imports_mathlib": any("Mathlib" in i for i in imports),
                "in_readme_table": any(lf.name in rm["lean"] for rm in readme_map.values()),
                "in_readme_bullets": lf.name in readme_bullets,
            }
        )

    catalog = []
    for slug in target_dirs:
        td = OMR_REPO / "targets" / slug
        t_txt = (td / "TARGET.md").read_text(errors="replace") if (td / "TARGET.md").exists() else ""
        p_path = td / "PROOF.md"
        c_path = td / "COUNTEREXAMPLE.md"
        main_kind = "PROOF" if p_path.exists() else ("COUNTEREXAMPLE" if c_path.exists() else "NONE")
        m_txt = p_path.read_text(errors="replace") if p_path.exists() else (c_path.read_text(errors="replace") if c_path.exists() else "")
        audit_path = td / "AUDIT.md"
        notes_dir = td / "notes"
        note_audits = sorted(p.name for p in notes_dir.glob("*audit*.md")) if notes_dir.is_dir() else []
        cc_pys = sorted(notes_dir.glob("check-check-*.py")) if notes_dir.is_dir() else []

        rm = readme_map.get(slug)
        title = rm["title"] if rm else ""
        if title.startswith("[targets/"):
            title = ""
        if not title:
            for doc in (t_txt, m_txt):
                for line in doc.splitlines():
                    if line.startswith("# "):
                        cand = re.sub(r"^(?:Proof|Counterexample|Target)\s*:\s*", "", line[2:].strip())
                        if cand and cand != slug and not cand.startswith("Target `"):
                            title = cand
                            break
                if title:
                    break
        if not title:
            title = slug

        verdict_raw = rm["verdict"] if rm else ("**False** (unlisted)" if main_kind == "COUNTEREXAMPLE" else "**Proved** (unlisted)")
        verdict_short = re.sub(r"\*+", "", verdict_raw).split("(")[0].strip()

        blob = (title + " " + t_txt[:1500]).lower()
        domain = "Other Pure Math / Combinatorics"
        for dname, pred in DOMAIN_RULES:
            if pred(slug, blob):
                domain = dname
                break

        v_ext, v_assert, v_alarm = py_deps(td / "verify.py")
        cc_ext = []
        cc_assert = False
        for cp in cc_pys:
            ce, ca, _ = py_deps(cp)
            cc_ext.extend(ce)
            cc_assert = cc_assert or ca
        deps_all = sorted(set(v_ext + cc_ext))
        dep_label = ",".join(deps_all) if deps_all else "stdlib"

        # Pillar scan
        scored = pii.strip_and_score_pillars(f"{title}\n{t_txt[:1200]}\n{m_txt[:1200]}")
        pillars_hit = [r["pillar"] for r in scored if r["hit"]]

        # Audit / Novelty note
        audit_src = "AUDIT.md" if audit_path.exists() else (note_audits[0] if note_audits else "NONE")
        contested = (td / "CONTESTED.md").exists()
        lean_mods = sorted(set(target_to_lean.get(slug, [])))

        # Leak check
        has_user_leak = any(
            any(m in f.read_text(errors="replace") for m in LEAK_MARKERS)
            for f in td.rglob("*.md")
            if f.is_file()
        )

        catalog.append(
            {
                "readme_idx": rm["idx"] if rm else None,
                "slug": slug,
                "domain": domain,
                "title": clean_cell(title, 130),
                "main_kind": main_kind,
                "verdict": verdict_short,
                "verdict_raw": verdict_raw,
                "deps": dep_label,
                "has_check_check_py": bool(cc_pys),
                "verify_bare_assert": v_assert,
                "verify_signal_alarm": v_alarm,
                "lean_modules": lean_mods,
                "audit_source": audit_src,
                "contested": contested,
                "has_user_leak": has_user_leak,
                "raw_pillars_hit": pillars_hit,
            }
        )

    # Sort by readme_idx (None at end sorted by slug)
    catalog.sort(key=lambda r: (r["readme_idx"] if r["readme_idx"] is not None else 9999, r["slug"]))

    # Emit verified JSON
    out_json = EXPEDITION_ROOT / "scratch" / "OPEN_MATH_RESULTS_CATALOG.json"
    summary = {
        "total_targets": len(catalog),
        "readme_rows": sum(1 for r in catalog if r["readme_idx"] is not None),
        "readme_missing": [r["slug"] for r in catalog if r["readme_idx"] is None],
        "total_lean_modules": len(lean_records),
        "total_lean_loc": sum(l["lines"] for l in lean_records),
        "lean_in_readme_table": sum(1 for l in lean_records if l["in_readme_table"]),
        "lean_in_readme_bullets": sum(1 for l in lean_records if l["in_readme_bullets"]),
        "lean_missing_print_axioms": [l["file"] for l in lean_records if l["n_print_axioms"] == 0],
        "domain_counts": dict(Counter(r["domain"] for r in catalog)),
        "verdict_counts": dict(Counter(r["verdict"] for r in catalog)),
        "check_check_py_targets": sum(1 for r in catalog if r["has_check_check_py"]),
        "verify_bare_assert_targets": sum(1 for r in catalog if r["verify_bare_assert"]),
        "verify_signal_alarm_targets": sum(1 for r in catalog if r["verify_signal_alarm"]),
        "audit_md_targets": sum(1 for r in catalog if r["audit_source"] == "AUDIT.md"),
        "contested_targets": [r["slug"] for r in catalog if r["contested"]],
        "targets_with_local_user_leak": sum(1 for r in catalog if r["has_user_leak"]),
        "lean_records": lean_records,
        "targets": catalog,
    }
    out_json.write_text(json.dumps(summary, indent=2), encoding="utf-8")

    # Emit clean markdown appendix fragment with all 436 rows + 65 Lean rows
    lines = []
    lines.append("## Appendix A: Complete 436-Result Mathematical Catalog (`kolinhuang0427/open-math-results @ 859c009a`)\n")
    lines.append("| # | Target Slug | Domain | Verdict | Statement / Result | Python Checkers | Lean 4 Module | Audit / Flags |")
    lines.append("|---:|---|---|---|---|---|---|---|")
    for r in catalog:
        idx_s = str(r["readme_idx"]) if r["readme_idx"] is not None else "UNLISTED"
        cc_flag = "verify+cc" if r["has_check_check_py"] else "verify"
        flags = []
        if r["verify_bare_assert"]:
            flags.append("assert")
        if r["verify_signal_alarm"]:
            flags.append("SIGALRM")
        if r["contested"]:
            flags.append("CONTESTED")
        if r["has_user_leak"]:
            flags.append("path-leak")
        if r["audit_source"] != "AUDIT.md":
            flags.append(f"notes:{r['audit_source']}")
        lean_s = ", ".join(r["lean_modules"]) if r["lean_modules"] else "—"
        lines.append(
            f"| {idx_s} | `{r['slug']}` | {r['domain']} | {r['verdict']} | {r['title']} | `{r['deps']}` ({cc_flag}) | `{lean_s}` | {', '.join(flags) or 'AUDIT.md'} |"
        )

    lines.append("\n## Appendix B: Complete 65-Module Lean `4.36.0` Static Audit (`uncompiled_source`)\n")
    lines.append("| # | Module (`lean/OpenMath/`) | Target Slug | LOC | Thms | `#print axioms` | `sorry`/Bad | Imports Mathlib | In README Table | In README Bullets |")
    lines.append("|---:|---|---|---:|---:|---:|---|---|---|---|")
    for i, l in enumerate(lean_records, 1):
        t_s = ", ".join(l["targets"]) or "UNMAPPED"
        bad_s = "YES" if (l["has_sorry_or_admit"] or l["has_native_unsafe_grind"] or l["custom_axioms"]) else "0"
        lines.append(
            f"| {i} | `{l['file']}` | `{t_s}` | {l['lines']} | {l['n_theorems']} | {l['n_print_axioms']} | {bad_s} | {l['imports_mathlib']} | {l['in_readme_table']} | {l['in_readme_bullets']} |"
        )

    frag = EXPEDITION_ROOT / "scratch" / "OPEN_MATH_RESULTS_APPENDICES.md"
    frag.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("Wrote", out_json, "and", frag)
    print("Summary:", json.dumps({k: v for k, v in summary.items() if k not in ("lean_records", "targets")}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
