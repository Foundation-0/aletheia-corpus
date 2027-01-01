#!/usr/bin/env python3
"""Verify consistency between README.md, problems/*.md, and PostMillenniumProblems/**/*.lean."""

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
README = ROOT / "README.md"
PROBLEMS_DIR = ROOT / "problems"
LEAN_DIR = ROOT / "PostMillenniumProblems"

EXTERNAL_ALLOWLIST = {
    "Bunkbed54v",
    "H54",
    "Homeomorph",
    "K_2",
    "NP",
    "P57",
    "propext",
    "sorry",
    "uv",
}

def resolves(ident: str, all_tokens: set[str]) -> bool:
    if ident in all_tokens or ident in EXTERNAL_ALLOWLIST:
        return True
    if "." in ident:
        parts = ident.split(".")
        if parts[0] in all_tokens and parts[-1] in all_tokens:
            return True
    return False


DECL_RE = re.compile(
    r"^(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+)*"
    r"(def|theorem|lemma|structure|inductive|abbrev|class)\s+([A-Za-z_][A-Za-z0-9_']*)",
    re.MULTILINE,
)
THEOREM_RE = re.compile(
    r"^(?:private\s+|protected\s+)*theorem\s+([A-Za-z_][A-Za-z0-9_']*)",
    re.MULTILINE,
)
IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.]*$")


def strip_lean_comments(text: str) -> str:
    """Remove Lean block comments (/- ... -/) and line comments (-- ...)."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            i += 1
    return "".join(out)


def collect_declarations() -> tuple[set[str], dict[pathlib.Path, list[str]]]:
    all_tokens: set[str] = set()
    theorems_by_file: dict[pathlib.Path, list[str]] = {}
    token_re = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
    for lean_file in sorted(LEAN_DIR.rglob("*.lean")):
        text = strip_lean_comments(lean_file.read_text(encoding="utf-8"))
        for tok in token_re.findall(text):
            all_tokens.add(tok)
            if "." in tok:
                all_tokens.add(tok.split(".")[-1])
        theorems_by_file[lean_file] = THEOREM_RE.findall(text)
    return all_tokens, theorems_by_file


def extract_current_state(md_path: pathlib.Path) -> str:
    text = md_path.read_text(encoding="utf-8")
    m = re.search(r"## Current State\s+(.*?)(?=\n## |\Z)", text, re.DOTALL)
    return m.group(1) if m else ""


def extract_backtick_idents(text: str) -> list[str]:
    idents = []
    for token in re.findall(r"`([^`]+)`", text):
        token = token.strip()
        if IDENT_RE.match(token) and not token.endswith(".lean") and not token.endswith(".md"):
            idents.append(token)
    return idents


def main() -> int:
    errors: list[str] = []
    all_decls, theorems_by_file = collect_declarations()

    readme_text = README.read_text(encoding="utf-8")
    row_re = re.compile(r"^(\d+)\.\s+\*\*.*?\*\*\s+—\s+\[`(problems/[^`]+)`\]\([^\)]+\)\s+(.*)$", re.MULTILINE)
    rows = row_re.findall(readme_text)

    # Check 4: problem pages vs README rows
    problem_pages = {p.name for p in PROBLEMS_DIR.glob("*.md")}
    row_pages = {pathlib.Path(p).name for _, p, _ in rows}
    # Supporting formalizations linked in README
    supporting_pages = set(re.findall(r"`problems/([^`]+\.md)`", readme_text))
    missing_from_readme = problem_pages - row_pages - supporting_pages
    if missing_from_readme:
        errors.append(f"[Check 4] Problem pages missing from README: {sorted(missing_from_readme)}")

    # Check 1 & 2 per row
    for num, rel_page, row_body in rows:
        page_path = ROOT / rel_page
        if not page_path.exists():
            errors.append(f"[Check 4] Row {num} references missing page {rel_page}")
            continue

        current_state = extract_current_state(page_path)
        combined_docs = row_body + "\n" + current_state

        # Check 1: backticked identifiers appear as tokens under PostMillenniumProblems/
        for ident in extract_backtick_idents(combined_docs):
            if not resolves(ident, all_decls):
                errors.append(f"[Check 1] Row {num}: unresolved identifier `{ident}`")

        # Check 2: warn with count per row for theorems not mentioned in README or Current State
        lean_refs = re.findall(r"PostMillenniumProblems/[^\s`\)]+\.lean", page_path.read_text(encoding="utf-8") + "\n" + row_body)
        bare_leans = re.findall(r"`([A-Za-z0-9_]+\.lean)`", row_body)
        lean_paths: set[pathlib.Path] = set()
        for ref in lean_refs:
            p = ROOT / ref.lstrip("../")
            if p.exists():
                lean_paths.add(p)
        for bare in bare_leans:
            for candidate in LEAN_DIR.rglob(bare):
                lean_paths.add(candidate)

        unmentioned = 0
        for lp in sorted(lean_paths):
            for thm in theorems_by_file.get(lp, []):
                if thm not in combined_docs:
                    unmentioned += 1
        if unmentioned:
            print(f"[Check 2] Row {num}: {unmentioned} theorem(s) not mentioned in README or Current State")

    # Check 3: no sorry, admit, native_decide, or axiom outside comments
    forbidden_re = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s+", re.MULTILINE)
    for lean_file in sorted(LEAN_DIR.rglob("*.lean")):
        stripped = strip_lean_comments(lean_file.read_text(encoding="utf-8"))
        for m in forbidden_re.finditer(stripped):
            errors.append(f"[Check 3] {lean_file.relative_to(ROOT)}: forbidden `{m.group(0).strip()}`")

    # Check 5: every Lean file under PostMillenniumProblems is named in README or a problem page
    all_docs_text = readme_text + "\n" + "\n".join(
        p.read_text(encoding="utf-8") for p in PROBLEMS_DIR.glob("*.md")
    )
    for lean_file in sorted(LEAN_DIR.rglob("*.lean")):
        if lean_file.name not in all_docs_text:
            errors.append(
                f"[Check 5] {lean_file.relative_to(ROOT)}: not mentioned in README.md or any problems/*.md page"
            )

    # Check 6: backticked identifiers in Lean module docstrings (/-! ... -/) resolve
    mod_doc_re = re.compile(r"/-!(.*?)-/", re.DOTALL)
    for lean_file in sorted(LEAN_DIR.rglob("*.lean")):
        text = lean_file.read_text(encoding="utf-8")
        for m in mod_doc_re.finditer(text):
            for ident in extract_backtick_idents(m.group(1)):
                if not resolves(ident, all_decls):
                    errors.append(
                        f"[Check 6] {lean_file.relative_to(ROOT)}: unresolved identifier `{ident}` in module docstring"
                    )

    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        print(f"\ncheck_docs.py: {len(errors)} issue(s) found.", file=sys.stderr)
        return 1

    print(f"check_docs.py: OK ({len(rows)} rows, {len(theorems_by_file)} Lean files checked).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
