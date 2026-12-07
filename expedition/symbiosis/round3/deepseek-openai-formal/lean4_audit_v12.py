#!/usr/bin/env python3
"""
Hardened Lean 4 Formal-Verification Auditor (Aletheia v1.2 prototype) &
Cross-Lab Comparator / formalization.yaml / DeepSeek-Prover Gate.

Synthesizes live Round-3 tomography across:
  - openai/{math,NavierStokesAndEuler,ten-proofs,PrimeGaps186,LongGapsBetweenPrimes,cdc-lean}
  - deepseek-ai/{DeepSeek-Prover-V1.5,DeepSeek-Prover-V2}
  - mistralai/{LeanstralSafeVerify,FLTEval} (cross-arm portal #218)
  - anthropics/{formal-math,flt} & google-deepmind/{formal-conjectures,cryptids} (portal #219)
  - Foundation-0/formal-claims-audit verdict schema compatibility

Pure Python 3 stdlib, zero bare asserts, 4-mode isolated (-I) R4 clean.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

STANDARD_LEAN4_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)

SKIP_DIRS: frozenset[str] = frozenset(
    {".git", ".lake", "build", "__pycache__", ".venv", "venv", "node_modules"}
)

FORMAL_CLAIMS_VERDICTS: frozenset[str] = frozenset(
    {"faithful", "weaker", "stronger", "different", "does not build"}
)

_SHA40_RE = re.compile(r"^[0-9a-fA-F]{40}$")


def strip_lean4_comments_and_literals(source: str) -> str:
    """
    Strip Lean 4 line comments (`-- ...`), nested block comments (`/- ... -/`),
    string literals (`"..."`), and char literals (`'a'`, `'\\n'`) while preserving
    exact newline count for 1-based line numbers and identifier primes (`x'`).
    """
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_str = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
        elif ch == '"':
            in_str = True
            out.append(" ")
            i += 1
        elif ch == "'":
            if i + 2 < n and source[i + 1] != "\\" and source[i + 2] == "'":
                out.append("   ")
                i += 3
            elif i + 3 < n and source[i + 1] == "\\" and source[i + 3] == "'":
                out.append("    ")
                i += 4
            else:
                out.append(ch)
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


# Hard kernel-soundness / trust-escape patterns (all cause clean=False).
_HARD_LINE_RULES: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"\bsorry\b"), "LEAN4_SORRY"),
    (re.compile(r"\badmit\b"), "LEAN4_ADMIT"),
    (re.compile(r"(?<!\.)\baxiom\b"), "LEAN4_AXIOM"),
    (re.compile(r"(?<!\.)\bunsafe\b"), "LEAN4_UNSAFE"),
    (re.compile(r"\bnative_decide\b"), "LEAN4_NATIVE_DECIDE"),
    (re.compile(r"\bdebug\.skipKernelTC\b"), "LEAN4_SKIP_KERNEL_TC"),
    (re.compile(r"\bsorryAx\b"), "LEAN4_SORRY_AX"),
    (re.compile(r"\bLean\.ofReduceBool\b|\bofReduceBool\b"), "LEAN4_OF_REDUCE_BOOL"),
    (re.compile(r"\bLean\.trustCompiler\b|\btrustCompiler\b"), "LEAN4_TRUST_COMPILER"),
)

# Declaration-level `partial` only (excludes dot projections like `hv.partial` or `SmoothShell.partial`!).
_PARTIAL_DECL_RE = re.compile(
    r"(?:^|\s)(?:(?:private|protected|noncomputable|unsafe)\s+)*partial\s+(?:def|instance|abbrev)\b"
)

# Multiline attribute trust escapes (hard kernel bypasses: extern, implemented_by).
_HARD_ATTR_RE = re.compile(
    r"@\[[^\]]*\b(extern|implemented_by)\b[^\]]*\]", flags=re.DOTALL
)

# Compiler-only rewrite notice (`@[csimp]` on a proved theorem is kernel-checked, not an axiom bypass).
_CSIMP_ATTR_RE = re.compile(r"@\[[^\]]*\b(csimp)\b[^\]]*\]", flags=re.DOTALL)

# Vacuous theorem signature heuristics (from DeepMind formal-conjectures STATEMENTS.md & ExistsImplicationLinter):
#   1. `theorem foo ... : False -> ...` or `: True :=`
#   2. `∃ x, P x → Q` (vacuously true whenever any x falsifies P x!)
_VACUOUS_THM_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+[A-Za-z0-9_.']+\b[^:\n]*:\s*(?:False\s*(?:→|->)|True\s*:=)"
)
_EXISTS_IMP_RE = re.compile(r"∃[^,\n]+,\s*(?!.*(?:∀|∧))[^,\n]*(?:→|->)")

_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)")


def audit_lean4_source_v12(
    source: str,
    *,
    allow_non_init_imports: bool = False,
    allow_project_imports: tuple[str, ...] = (),
    allowed_axioms: frozenset[str] = frozenset(),
    forbidden_import_prefixes: tuple[str, ...] = (),
) -> dict[str, Any]:
    """
    Hardened v1.2 static Lean 4 trust-escape auditor.

    Improvements over Aletheia v1.1 (from Round-3 10-lab tomography):
      1. Closes `set_option debug.skipKernelTC true` (mistralai/LeanstralSafeVerify #218)
      2. Closes direct `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` kernel escapes
      3. Eliminates dot-projection false positives (`SmoothShell.partial`, `hv.partial`)
         seen 18x in openai/NavierStokesAndEuler by scoping `partial` to declarations
      4. Separates unsound `@[extern]` / `@[implemented_by]` (hard findings) from
         kernel-checked `@[csimp]` compiler rewrites (review notices, seen 3x in openai/math)
      5. Supports `allowed_axioms` (for documented conditional developments like PrimeGaps186)
         and `forbidden_import_prefixes` (ensuring proof modules never import Challenge modules)
      6. Flags vacuous theorem signatures (`: False -> ...` or `: True :=`) as review notices
    """
    if not isinstance(source, str):
        raise TypeError("source must be a str")

    cleaned = strip_lean4_comments_and_literals(source)
    findings: list[dict[str, Any]] = []
    notices: list[dict[str, Any]] = []
    imports: list[str] = []

    lines = cleaned.splitlines()
    for lineno, line in enumerate(lines, start=1):
        for pat, code in _HARD_LINE_RULES:
            if pat.search(line):
                if code == "LEAN4_AXIOM" and allowed_axioms:
                    m_ax = re.search(r"(?<!\.)\baxiom\s+([A-Za-z0-9_.']+)", line)
                    if m_ax is not None and m_ax.group(1) in allowed_axioms:
                        notices.append(
                            {
                                "line": lineno,
                                "code": "LEAN4_DOCUMENTED_CONDITIONAL_AXIOM",
                                "excerpt": m_ax.group(1),
                            }
                        )
                        continue
                findings.append(
                    {"line": lineno, "code": code, "excerpt": line.strip()[:100]}
                )

        if _PARTIAL_DECL_RE.search(line):
            findings.append(
                {
                    "line": lineno,
                    "code": "LEAN4_PARTIAL_DECL",
                    "excerpt": line.strip()[:100],
                }
            )

        if _VACUOUS_THM_RE.search(line):
            notices.append(
                {
                    "line": lineno,
                    "code": "LEAN4_VACUOUS_SIGNATURE_NOTICE",
                    "excerpt": line.strip()[:100],
                }
            )

        if _EXISTS_IMP_RE.search(line):
            notices.append(
                {
                    "line": lineno,
                    "code": "LEAN4_EXISTS_IMPLICATION_NOTICE",
                    "excerpt": line.strip()[:100],
                }
            )

        m_imp = _IMPORT_RE.match(line)
        if m_imp is not None:
            mod = m_imp.group(1)
            imports.append(mod)
            for pref in forbidden_import_prefixes:
                if mod == pref or mod.startswith(pref + "."):
                    findings.append(
                        {
                            "line": lineno,
                            "code": "LEAN4_FORBIDDEN_CHALLENGE_IMPORT",
                            "excerpt": mod,
                        }
                    )
            if not allow_non_init_imports:
                root_pkg = mod.split(".")[0]
                is_allowed_proj = any(
                    mod == p or mod.startswith(p + ".") for p in allow_project_imports
                )
                if root_pkg not in ("Init", "Std") and not is_allowed_proj:
                    findings.append(
                        {
                            "line": lineno,
                            "code": "LEAN4_NON_INIT_IMPORT",
                            "excerpt": mod,
                        }
                    )

    for m_attr in _HARD_ATTR_RE.finditer(cleaned):
        lineno = cleaned[: m_attr.start()].count("\n") + 1
        findings.append(
            {
                "line": lineno,
                "code": "LEAN4_ATTR_TRUST_ESCAPE",
                "excerpt": m_attr.group(1),
            }
        )

    for m_csimp in _CSIMP_ATTR_RE.finditer(cleaned):
        lineno = cleaned[: m_csimp.start()].count("\n") + 1
        notices.append(
            {
                "line": lineno,
                "code": "LEAN4_CSIMP_REWRITE_NOTICE",
                "excerpt": m_csimp.group(1),
            }
        )

    return {
        "clean": len(findings) == 0,
        "findings": findings,
        "notices": notices,
        "imports": imports,
    }


def harden_deepseek_prover_verdict(
    code: str,
    repl_result: dict[str, Any],
    *,
    required_theorem_name: str | None = None,
    allowed_axioms: frozenset[str] = STANDARD_LEAN4_AXIOMS,
    declared_axioms: list[str] | None = None,
    stderr_text: str = "",
) -> dict[str, Any]:
    """
    Hardened replacement for DeepSeek-Prover-V1.5 `prover/lean/verifier.py:52-53`.

    Closes 4 live trust escapes + 1 dead retry bug found in DeepSeek-Prover-V1.5@2c4ba911:
      1. Runs `audit_lean4_source_v12(code, allow_non_init_imports=True)` to block
         `axiom`, `native_decide`, `debug.skipKernelTC`, `unsafe`, `@[implemented_by]`,
         `@[extern]`, `sorryAx`, `ofReduceBool`, `trustCompiler`.
      2. Enforces `declared_axioms <= allowed_axioms` when `#print axioms` output is supplied.
      3. Enforces `required_theorem_name` presence in stripped source (blocks statement deletion).
      4. Surfaces `stderr_text` in `system_messages` (fixing verifier.py:33,95-102 dead retry loop).
    """
    errors = [
        m for m in repl_result.get("messages", []) if m.get("severity") == "error"
    ]
    warnings = [
        m for m in repl_result.get("messages", []) if m.get("severity") == "warning"
    ]
    sorries = list(repl_result.get("sorries", []))

    upstream_pass = not errors
    upstream_complete = (
        upstream_pass
        and not sorries
        and not any(
            "declaration uses 'sorry'" in str(w.get("data", ""))
            or "failed" in str(w.get("data", ""))
            for w in warnings
        )
    )

    static_audit = audit_lean4_source_v12(code, allow_non_init_imports=True)
    rejection_reasons: list[str] = []
    if not upstream_complete:
        rejection_reasons.append("REPL_INCOMPLETE_OR_ERROR")
    if not static_audit["clean"]:
        for f in static_audit["findings"]:
            rejection_reasons.append(f"STATIC:{f['code']}")

    if required_theorem_name is not None:
        cleaned = strip_lean4_comments_and_literals(code)
        thm_pat = re.compile(
            r"\b(?:theorem|lemma)\s+" + re.escape(required_theorem_name) + r"\b"
        )
        if thm_pat.search(cleaned) is None:
            rejection_reasons.append(f"MISSING_TARGET_THEOREM:{required_theorem_name}")

    if declared_axioms is not None:
        disallowed = sorted(set(declared_axioms) - set(allowed_axioms))
        if disallowed:
            rejection_reasons.append(f"DISALLOWED_AXIOMS:{','.join(disallowed)}")

    transient_oom = any(
        needle in stderr_text
        for needle in (
            "lean::exception: failed to create thread",
            "std::bad_alloc: std::bad_alloc",
            "Cannot allocate memory",
        )
    )

    return {
        "upstream_complete": upstream_complete,
        "hardened_complete": len(rejection_reasons) == 0,
        "rejection_reasons": rejection_reasons,
        "static_findings": static_audit["findings"],
        "system_messages": stderr_text,
        "retry_recommended": transient_oom,
    }


def validate_comparator_config(
    config: dict[str, Any],
    *,
    lean_root: Path | None = None,
    require_nanoda: bool = True,
    allow_extra_axioms: frozenset[str] = frozenset(),
) -> dict[str, Any]:
    """
    Validate an OpenAI/Anthropic/DeepMind `Comparator` JSON challenge config
    (`challenge_module`, `solution_module`, `theorem_names`, `permitted_axioms`,
    `enable_nanoda`), checking:
      - Required keys and non-empty `theorem_names`
      - Permitted axioms subset of standard axioms + explicitly documented extra axioms
      - Independent second kernel (`enable_nanoda: true`) policy enforcement
      - Solution module existence and zero imports of `challenge_module` (if `lean_root` given)
    """
    errors: list[str] = []
    warnings: list[str] = []

    if not isinstance(config, dict):
        return {"passed": False, "errors": ["CONFIG_NOT_OBJECT"], "warnings": []}

    chl_mod = config.get("challenge_module")
    sol_mod = config.get("solution_module")
    thms = config.get("theorem_names")
    axioms = config.get("permitted_axioms")
    enable_nanoda = config.get("enable_nanoda")

    if not isinstance(chl_mod, str) or not chl_mod.strip():
        errors.append("MISSING_CHALLENGE_MODULE")
    if not isinstance(sol_mod, str) or not sol_mod.strip():
        errors.append("MISSING_SOLUTION_MODULE")
    if not isinstance(thms, list) or not thms or any(
        not isinstance(t, str) or not t.strip() for t in thms
    ):
        errors.append("EMPTY_OR_INVALID_THEOREM_NAMES")

    if not isinstance(axioms, list) or any(not isinstance(a, str) for a in axioms):
        errors.append("INVALID_PERMITTED_AXIOMS")
    else:
        allowed_all = STANDARD_LEAN4_AXIOMS | allow_extra_axioms
        extra = sorted(a for a in axioms if a not in allowed_all)
        if extra:
            errors.append(f"UNDECLARED_NONSTANDARD_AXIOMS:{','.join(extra)}")

    if enable_nanoda is not True:
        msg = f"NANODA_DISABLED_OR_OMITTED:{enable_nanoda!r}"
        if require_nanoda:
            errors.append(msg)
        else:
            warnings.append(msg)

    if lean_root is not None and isinstance(chl_mod, str) and isinstance(sol_mod, str):
        chl_path = lean_root / Path(*chl_mod.split(".")).with_suffix(".lean")
        sol_path = lean_root / Path(*sol_mod.split(".")).with_suffix(".lean")
        if not chl_path.is_file():
            errors.append(f"MISSING_CHALLENGE_FILE:{chl_path.name}")
        if not sol_path.is_file():
            errors.append(f"MISSING_SOLUTION_FILE:{sol_path.name}")
        else:
            sol_src = sol_path.read_text(encoding="utf-8", errors="replace")
            sol_audit = audit_lean4_source_v12(
                sol_src,
                allow_non_init_imports=True,
                allowed_axioms=allow_extra_axioms,
                forbidden_import_prefixes=(chl_mod,),
            )
            if not sol_audit["clean"]:
                for f in sol_audit["findings"]:
                    errors.append(f"SOLUTION_AUDIT:{f['code']}@L{f['line']}")

    return {
        "passed": len(errors) == 0,
        "errors": errors,
        "warnings": warnings,
    }


def validate_formal_claims_verdict(verdict_obj: dict[str, Any], expected_id: str) -> list[str]:
    """
    Schema-compatible validator matching Foundation-0/formal-claims-audit/scripts/check_verdicts.py,
    with strict refusal of non-40-hex commits, invalid verdicts, or bad types.
    """
    if not isinstance(verdict_obj, dict):
        return ["verdict must be a JSON object"]

    text_fields = (
        "source_repo",
        "claim",
        "claim_link",
        "command",
        "output_summary",
        "reviewer",
    )
    object_fields = {
        "lab_statement": ("file", "name", "lean"),
        "independent_statement": ("lean", "source", "author"),
        "tool": ("name", "version", "lean_version"),
    }
    required = ("id", "source_commit", "verdict", "axioms", *text_fields, *object_fields)
    errors = [f"{k}: required field is missing" for k in required if k not in verdict_obj]

    if "id" in verdict_obj:
        if not expected_id or verdict_obj["id"] != expected_id:
            errors.append(f"id: must match {expected_id!r}")
    if "source_commit" in verdict_obj:
        c = verdict_obj["source_commit"]
        if not isinstance(c, str) or _SHA40_RE.fullmatch(c) is None:
            errors.append("source_commit: must be 40-char hex")
    if "verdict" in verdict_obj:
        v = verdict_obj["verdict"]
        if not isinstance(v, str) or v not in FORMAL_CLAIMS_VERDICTS:
            errors.append("verdict: invalid enum")

    for k in text_fields:
        if k in verdict_obj and verdict_obj[k] is not None and not isinstance(verdict_obj[k], str):
            errors.append(f"{k}: must be string or null")

    for k, members in object_fields.items():
        if k not in verdict_obj or verdict_obj[k] is None:
            continue
        val = verdict_obj[k]
        if not isinstance(val, dict):
            errors.append(f"{k}: must be object or null")
            continue
        for m in members:
            if m not in val:
                errors.append(f"{k}.{m}: required field is missing")
            elif val[m] is not None and not isinstance(val[m], str):
                errors.append(f"{k}.{m}: must be string or null")

    if "axioms" in verdict_obj and verdict_obj["axioms"] is not None:
        axs = verdict_obj["axioms"]
        if not isinstance(axs, list) or any(not isinstance(a, str) for a in axs):
            errors.append("axioms: must be list of strings or null")

    return errors


if __name__ == "__main__":
    sample = "import Mathlib\nset_option debug.skipKernelTC true\ntheorem bad : False := sorry\n"
    print(json.dumps(audit_lean4_source_v12(sample, allow_non_init_imports=True), indent=2))
