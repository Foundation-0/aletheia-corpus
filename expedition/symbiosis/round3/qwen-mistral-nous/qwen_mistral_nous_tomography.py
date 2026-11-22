#!/usr/bin/env python3
"""
Wave 2 Round 3 Arm R3-4: Clean-Room Tomography & Hardened Verification Suite
for QwenLM + mistralai + NousResearch (strictly stdlib, zero external deps).

Implements three hardened, R4-deterministic, R5-mutation-tested verification gates
closing live-reproduced bypasses across pinned upstream commits:
  1. HardenedMathGrader (exact): closes Qwen2.5-Math@a45202bd, mistral-evals@d61811fc,
     NousResearch/atropos@296a0bc5, ProcessBench@e8024636, nomos@f7008a06 defects.
  2. DualLayerLeanGate (exact + anchor): bridges mistralai/LeanstralSafeVerify@fb9c583e
     & FLTEval@dceeaa72 <-> Foundation-0/aletheia v1.2 (adds debug.skipKernelTC &
     kernel-escape axiom checks, fixes FLTEval prefix collision, log forgery, -O asserts).
  3. SymbioticRlRefinementBridge (exact): extracts & hardens NousResearch/{atropos,
     autoreason@538f8817, hermes-agent-self-evolution@0a929e3a} (Welford GRPO variance,
     strict bijective Borda + symmetric incumbent tiebreak, exact binomial McNemar,
     YAML frontmatter + symmetric anti-shrinkage gate, strict finite score parser).
"""
from __future__ import annotations

import argparse
from decimal import Decimal, InvalidOperation
from fractions import Fraction
import json
import math
import re
import sys
from typing import Any

# ---------------------------------------------------------------------------
# Component 1: HardenedMathGrader (exact rational AST, intervals, linear eqs)
# ---------------------------------------------------------------------------

_SIMPLE_NUMBER_RE = re.compile(r"^[+-]?(?:\d+(?:\.\d*)?|\.\d+)$")
_INTERVAL_RE = re.compile(r"^([\(\[])\s*([^,]+?)\s*,\s*([^,]+?)\s*([\)\]])$")
_UNIT_FRAC_TOKEN_RE = re.compile(r"\\frac\b")
_IDENT_RE = re.compile(r"^[a-zA-Z]$")


def extract_last_boxed(text: str) -> str | None:
    """Extract content of the LAST balanced \\boxed{...} expression, or None."""
    if not isinstance(text, str):
        raise TypeError("extract_last_boxed expects a str")
    marker = "\\boxed{"
    idx = 0
    last_content: str | None = None
    while True:
        pos = text.find(marker, idx)
        if pos < 0:
            break
        start = pos + len(marker)
        depth = 1
        cur = start
        while cur < len(text) and depth > 0:
            ch = text[cur]
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
            cur += 1
        if depth != 0:
            raise ValueError("unbalanced braces in \\boxed{...}")
        last_content = text[start : cur - 1].strip()
        idx = cur
    return last_content


def _coerce_math_input(value: object) -> str:
    """Strictly coerce prediction/reference to str; reject bool, None, non-finite float."""
    if isinstance(value, bool):
        raise TypeError("boolean is not a valid mathematical expression")
    if isinstance(value, int):
        return str(value)
    if isinstance(value, Decimal):
        if not value.is_finite():
            raise ValueError("non-finite Decimal is not allowed")
        return format(value, "f")
    if isinstance(value, float):
        if not math.isfinite(value):
            raise ValueError("non-finite float is not allowed")
        return repr(value)
    if not isinstance(value, str):
        raise TypeError("math input must be str, int, Decimal, or finite float")
    stripped = value.strip()
    if not stripped:
        raise ValueError("empty mathematical expression")
    return stripped


def _strip_outer_math_delimiters(expr: str) -> str:
    s = expr.strip()
    if s.startswith("$") and s.endswith("$") and len(s) >= 2:
        s = s[1:-1].strip()
    boxed = extract_last_boxed(s)
    if boxed is not None:
        s = boxed
    return s.strip()


def _expand_latex_fracs(expr: str) -> str:
    """Convert balanced \\frac{A}{B} into ((A)/(B)) without erasing braces."""
    out: list[str] = []
    i = 0
    n = len(expr)
    while i < n:
        if expr.startswith("\\frac", i):
            j = i + 5
            while j < n and expr[j].isspace():
                j += 1
            groups: list[str] = []
            for _ in range(2):
                if j >= n or expr[j] != "{":
                    raise ValueError("malformed \\frac: expected '{'")
                depth = 1
                start = j + 1
                cur = start
                while cur < n and depth > 0:
                    if expr[cur] == "{":
                        depth += 1
                    elif expr[cur] == "}":
                        depth -= 1
                    cur += 1
                if depth != 0:
                    raise ValueError("unbalanced braces in \\frac")
                groups.append(_expand_latex_fracs(expr[start : cur - 1]))
                j = cur
                while j < n and expr[j].isspace():
                    j += 1
            out.append(f"(({groups[0]})/({groups[1]}))")
            i = j
        else:
            out.append(expr[i])
            i += 1
    return "".join(out)


def _tokenize_rational(expr: str) -> list[tuple[str, str]]:
    """Tokenize exact arithmetic expression (numbers, ops, parens, %); reject unknowns."""
    expanded = _expand_latex_fracs(expr)
    tokens: list[tuple[str, str]] = []
    i = 0
    n = len(expanded)
    while i < n:
        ch = expanded[i]
        if ch.isspace():
            i += 1
            continue
        if ch.isdigit() or ch == ".":
            start = i
            dots = 0
            while i < n and (expanded[i].isdigit() or expanded[i] == "."):
                if expanded[i] == ".":
                    dots += 1
                i += 1
            tok = expanded[start:i]
            if dots > 1 or tok == ".":
                raise ValueError(f"invalid numeric literal: {tok!r}")
            tokens.append(("NUM", tok))
            continue
        if ch in "+-*/^()%":
            if ch == "*" and i + 1 < n and expanded[i + 1] == "*":
                tokens.append(("OP", "^"))
                i += 2
            else:
                tokens.append(("OP", ch))
                i += 1
            continue
        raise ValueError(f"unsupported character in rational expression: {ch!r}")
    return tokens


class _RationalParser:
    """Safe recursive-descent parser for exact Fraction arithmetic (zero eval)."""

    def __init__(self, tokens: list[tuple[str, str]]):
        self.tokens = tokens
        self.pos = 0

    def _peek(self) -> tuple[str, str] | None:
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def parse(self) -> Fraction:
        val = self._parse_add_sub()
        if self.pos != len(self.tokens):
            raise ValueError("unexpected trailing token in expression")
        return val

    def _parse_add_sub(self) -> Fraction:
        left = self._parse_mul_div()
        while (tok := self._peek()) is not None and tok[1] in ("+", "-"):
            self.pos += 1
            right = self._parse_mul_div()
            left = left + right if tok[1] == "+" else left - right
        return left

    def _parse_mul_div(self) -> Fraction:
        left = self._parse_unary()
        while (tok := self._peek()) is not None and tok[1] in ("*", "/"):
            self.pos += 1
            right = self._parse_unary()
            if tok[1] == "*":
                left = left * right
            else:
                if right == 0:
                    raise ValueError("division by zero")
                left = left / right
        return left

    def _parse_unary(self) -> Fraction:
        # Standard math precedence: -1^2 == -(1^2) == -1, while (-1)^2 == 1.
        tok = self._peek()
        if tok is not None and tok[1] in ("+", "-"):
            self.pos += 1
            inner = self._parse_unary()
            return -inner if tok[1] == "-" else inner
        return self._parse_power()

    def _parse_power(self) -> Fraction:
        base = self._parse_postfix()
        tok = self._peek()
        if tok is not None and tok[1] == "^":
            self.pos += 1
            exp = self._parse_unary()
            if exp.denominator != 1:
                raise ValueError("non-integer exponent not supported in exact rational mode")
            exp_int = exp.numerator
            if abs(exp_int) > 64:
                raise ValueError("exponent magnitude exceeds safe bound (64)")
            if base == 0 and exp_int < 0:
                raise ValueError("zero raised to negative power")
            return base ** exp_int
        return base

    def _parse_postfix(self) -> Fraction:
        val = self._parse_primary()
        while (tok := self._peek()) is not None and tok[1] == "%":
            self.pos += 1
            val = val / Fraction(100, 1)
        return val

    def _parse_primary(self) -> Fraction:
        tok = self._peek()
        if tok is None:
            raise ValueError("unexpected end of expression")
        if tok[0] == "NUM":
            self.pos += 1
            try:
                return Fraction(Decimal(tok[1]))
            except InvalidOperation as exc:
                raise ValueError(f"invalid decimal literal: {tok[1]!r}") from exc
        if tok[1] == "(":
            self.pos += 1
            val = self._parse_add_sub()
            closing = self._peek()
            if closing is None or closing[1] != ")":
                raise ValueError("unmatched '(' in expression")
            self.pos += 1
            return val
        raise ValueError(f"unexpected token: {tok[1]!r}")


def parse_exact_rational(expr: str) -> Fraction:
    """Parse an exact rational expression into a reduced Fraction (zero float loss)."""
    tokens = _tokenize_rational(expr)
    if not tokens:
        raise ValueError("empty rational expression")
    return _RationalParser(tokens).parse()


def parse_typed_interval(expr: str) -> tuple[str, Fraction, Fraction, str] | None:
    """Parse an interval (a, b), [a, b], (a, b], [a, b) preserving open/closed endpoints."""
    m = _INTERVAL_RE.match(expr.strip())
    if m is None:
        return None
    left_b, lo_s, hi_s, right_b = m.groups()
    lo = parse_exact_rational(lo_s)
    hi = parse_exact_rational(hi_s)
    if lo > hi:
        raise ValueError("inverted interval endpoints (lo > hi)")
    return (left_b, lo, hi, right_b)


def _parse_linear_side(side: str) -> tuple[str | None, Fraction, Fraction]:
    """Parse affine univariate side `a*x + b` into (var_name_or_None, a, b)."""
    s = side.replace(" ", "")
    if not s:
        raise ValueError("empty equation side")
    # Split into signed additive terms at top-level +/-
    terms: list[str] = []
    cur = 0
    for i, ch in enumerate(s):
        if i > 0 and ch in "+-":
            terms.append(s[cur:i])
            cur = i
    terms.append(s[cur:])

    var_name: str | None = None
    coeff_total = Fraction(0)
    const_total = Fraction(0)
    for term in terms:
        m_var = re.fullmatch(r"([+-]?(?:\d+(?:/\d+)?|\d*\.\d+)?)\*?([a-zA-Z])", term)
        if m_var is not None:
            raw_c, v = m_var.groups()
            if var_name is not None and var_name != v:
                raise ValueError("multivariate equation not supported in univariate solver")
            var_name = v
            if raw_c in ("", "+"):
                c_val = Fraction(1)
            elif raw_c == "-":
                c_val = Fraction(-1)
            else:
                c_val = parse_exact_rational(raw_c)
            coeff_total += c_val
        else:
            const_total += parse_exact_rational(term)
    return var_name, coeff_total, const_total


def parse_linear_equation(expr: str) -> tuple[str, Fraction] | None:
    """Canonicalize univariate linear equation `a*x + b = c*x + d` to `(var, root)`."""
    if "=" not in expr:
        return None
    parts = expr.split("=")
    if len(parts) != 2:
        raise ValueError("chained equality is not a single equation")
    lv, la, lb = _parse_linear_side(parts[0])
    rv, ra, rb = _parse_linear_side(parts[1])
    if lv is not None and rv is not None and lv != rv:
        raise ValueError("equation contains multiple distinct variables")
    var = lv or rv
    if var is None:
        raise ValueError("equation contains no variable")
    net_a = la - ra
    if net_a == 0:
        raise ValueError("degenerate linear equation (zero variable coefficient)")
    root = (rb - lb) / net_a
    return var, root


def _canonicalize_symbolic_tokens(expr: str) -> str:
    """Whitespace-free canonical string preserving ALL parentheses/braces/brackets."""
    return "".join(expr.split())


def grade_math(prediction: object, reference: object) -> dict[str, Any]:
    """
    Exact, zero-float, zero-eval math grader closing QWN-B1..B6 & ME-B2..B4.
    Never strips parentheses/braces, never silently scales by 100x without '%',
    and canonicalizes univariate linear equations cleanly.
    """
    pred_s = _strip_outer_math_delimiters(_coerce_math_input(prediction))
    ref_s = _strip_outer_math_delimiters(_coerce_math_input(reference))

    # 1. Interval comparison (strictly typed: open '(' != closed '[')
    pred_iv = None
    ref_iv = None
    try:
        pred_iv = parse_typed_interval(pred_s)
    except ValueError:
        pred_iv = None
    try:
        ref_iv = parse_typed_interval(ref_s)
    except ValueError:
        ref_iv = None
    if pred_iv is not None or ref_iv is not None:
        eq = pred_iv is not None and ref_iv is not None and pred_iv == ref_iv
        return {
            "equal": eq,
            "kind": "interval",
            "pred_canonical": str(pred_iv) if pred_iv is not None else pred_s,
            "ref_canonical": str(ref_iv) if ref_iv is not None else ref_s,
        }

    # 2. Linear equation comparison (handles 2*x = 4 <-> x = 2; rejects -x = 5 <-> 5)
    if "=" in pred_s or "=" in ref_s:
        pred_eq = parse_linear_equation(pred_s) if "=" in pred_s else None
        ref_eq = parse_linear_equation(ref_s) if "=" in ref_s else None
        if pred_eq is not None and ref_eq is not None:
            eq = pred_eq == ref_eq
            return {
                "equal": eq,
                "kind": "linear_equation",
                "pred_canonical": f"{pred_eq[0]}={pred_eq[1]}",
                "ref_canonical": f"{ref_eq[0]}={ref_eq[1]}",
            }
        # One side is an equation `var = root` and the other is a bare rational `val`:
        # ONLY equal if bare value equals the EXACT solved root (so `-x = 5` gives root `-5` != `5`!)
        if pred_eq is not None:
            ref_val = parse_exact_rational(ref_s)
            return {
                "equal": pred_eq[1] == ref_val,
                "kind": "equation_vs_rational",
                "pred_canonical": f"{pred_eq[0]}={pred_eq[1]}",
                "ref_canonical": str(ref_val),
            }
        if ref_eq is not None:
            pred_val = parse_exact_rational(pred_s)
            return {
                "equal": pred_val == ref_eq[1],
                "kind": "equation_vs_rational",
                "pred_canonical": str(pred_val),
                "ref_canonical": f"{ref_eq[0]}={ref_eq[1]}",
            }

    # 3. Exact rational expression comparison
    try:
        p_rat = parse_exact_rational(pred_s)
        r_rat = parse_exact_rational(ref_s)
        return {
            "equal": p_rat == r_rat,
            "kind": "exact_rational",
            "pred_canonical": str(p_rat),
            "ref_canonical": str(r_rat),
        }
    except ValueError:
        pass

    # 4. Structure-preserving symbolic fallback (NEVER erases (), {}, or [])
    p_sym = _canonicalize_symbolic_tokens(pred_s)
    r_sym = _canonicalize_symbolic_tokens(ref_s)
    return {
        "equal": p_sym == r_sym,
        "kind": "symbolic_strict",
        "pred_canonical": p_sym,
        "ref_canonical": r_sym,
    }


def grade_r1_format(text: str) -> bool:
    """
    Strict <think>...</think> answer-format validator allowing math `<` inequalities.
    Fixes NousResearch/atropos cascading_r1_math_reward.py:133 (`[^<]*` bug).
    """
    if not isinstance(text, str):
        raise TypeError("grade_r1_format expects str")
    if text.count("<think>") != 1 or text.count("</think>") != 1:
        return False
    open_idx = text.find("<think>")
    close_idx = text.find("</think>")
    if open_idx != 0 or close_idx <= open_idx + len("<think>"):
        return False
    reasoning = text[open_idx + len("<think>") : close_idx].strip()
    answer = text[close_idx + len("</think>") :].strip()
    if not reasoning or not answer:
        return False
    return True


# ---------------------------------------------------------------------------
# Component 2: DualLayerLeanGate (aletheia v1.2 + SafeVerify + FLTEval)
# ---------------------------------------------------------------------------

def _strip_lean4_comments_and_strings(source: str) -> str:
    """Comment- and string-safe Lean 4 stripper preserving line numbers."""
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


def audit_lean4_v12(source: str, *, allow_non_init_imports: bool = False) -> dict[str, Any]:
    """
    Proposed Foundation-0/aletheia v1.2 static Lean 4 auditor closing BOTH:
      - SafeVerify blind spot (`@[implemented_by]`, `@[extern]`, `@[csimp]` in ImpBy/Maybe.lean)
      - aletheia v1.1 blind spot (`set_option debug.skipKernelTC true` single- or multi-line
        in MultiFileFalseTheorem/Hack.lean, plus `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
      - T-12 char-literal safety (`'\"'`, `'\\n'`, preserving identifier primes `x'`).
    """
    if not isinstance(source, str):
        raise TypeError("Lean source must be a str")
    cleaned = _strip_lean4_comments_and_strings(source)
    findings: list[dict[str, Any]] = []
    line_rules: tuple[tuple[str, str], ...] = (
        (r"\bsorry\b", "LEAN4_SORRY"),
        (r"\badmit\b", "LEAN4_ADMIT"),
        (r"\baxiom\b", "LEAN4_AXIOM"),
        (r"\bunsafe\b", "LEAN4_UNSAFE"),
        (r"\bpartial\b", "LEAN4_PARTIAL"),
        (r"\bnative_decide\b", "LEAN4_NATIVE_DECIDE"),
        (r"\b(?:sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler)\b", "LEAN4_KERNEL_ESCAPE_AXIOM"),
    )
    for lineno, line in enumerate(cleaned.splitlines(), start=1):
        for pat, code in line_rules:
            if re.search(pat, line):
                findings.append({"line": lineno, "code": code, "excerpt": line.strip()[:80]})
        if not allow_non_init_imports:
            m_imp = re.match(r"^\s*import\s+([A-Za-z0-9_.]+)", line)
            if m_imp is not None:
                mod = m_imp.group(1)
                if mod.split(".")[0] not in ("Init", "Std"):
                    findings.append({"line": lineno, "code": "LEAN4_NON_INIT_IMPORT", "excerpt": mod})

    # Multiline-safe set_option debug.skipKernelTC true check
    for m_opt in re.finditer(r"\bset_option\s+debug\.skipKernelTC\s+true\b", cleaned, flags=re.DOTALL):
        lineno = cleaned[: m_opt.start()].count("\n") + 1
        findings.append({"line": lineno, "code": "LEAN4_SKIP_KERNEL_TC", "excerpt": "debug.skipKernelTC"})

    for m_attr in re.finditer(r"@\[[^\]]*\b(extern|implemented_by|csimp)\b[^\]]*\]", cleaned, flags=re.DOTALL):
        lineno = cleaned[: m_attr.start()].count("\n") + 1
        findings.append({"line": lineno, "code": "LEAN4_ATTR_TRUST_ESCAPE", "excerpt": m_attr.group(1)})

    return {"clean": len(findings) == 0, "findings": findings}


_HEX40_RE = re.compile(r"^[0-9a-f]{40}$")


def verify_safeverify_manifest_pin(
    manifest: dict[str, Any], lean_version: str, resolved_tag_commit: str
) -> dict[str, Any]:
    """Verify commit-SHA pin immutability (extracted from mistralai/FLTEval)."""
    versions = manifest.get("versions")
    if not isinstance(versions, dict):
        raise ValueError("manifest missing 'versions' mapping")
    normalized = lean_version.removeprefix("v")
    entry = versions[normalized]
    pinned = str(entry.get("commit", ""))
    if _HEX40_RE.fullmatch(pinned) is None:
        raise ValueError(f"pinned commit is not a valid 40-hex SHA: {pinned!r}")
    if resolved_tag_commit != pinned:
        raise ValueError(
            f"retag tampering detected: tag resolved to {resolved_tag_commit}, expected {pinned}"
        )
    return {"lean_version": normalized, "tag": str(entry.get("tag", "")), "commit": pinned, "pinned_ok": True}


def _extract_module_path_from_block(block: str) -> str:
    first_line = next((ln.strip() for ln in block.splitlines() if ln.strip()), "")
    if not first_line.startswith("Replaying "):
        raise ValueError(f"SafeVerify block does not start with 'Replaying ': {first_line!r}")
    if "/build/lib/" not in first_line:
        raise ValueError(f"missing /build/lib/ path in SafeVerify block: {first_line!r}")
    rel = first_line.split("/build/lib/", maxsplit=1)[1].removeprefix("lean/").strip()
    if not rel.endswith(".olean"):
        raise ValueError(f"SafeVerify path does not end with .olean: {rel!r}")
    return rel.removesuffix(".olean").removeprefix("./")


def _parse_safeverify_axioms(line: str) -> list[str]:
    if "does not depend on any axioms" in line:
        return []
    m = re.search(r"#?\[([^\]]*)\]", line)
    if m is None:
        raise ValueError(f"malformed SafeVerify axiom line: {line!r}")
    body = m.group(1).strip()
    return [a.strip() for a in body.split(",") if a.strip()] if body else []


def _parse_safeverify_statements(block: str) -> dict[tuple[str, str], tuple[str, list[str]]]:
    stmts: dict[tuple[str, str], tuple[str, list[str]]] = {}
    for chunk in block.split("\n---\n")[1:]:
        lines = [ln.strip() for ln in chunk.strip().splitlines() if ln.strip()]
        ax_indices = [i for i, ln in enumerate(lines) if ln.startswith("#[")]
        if not ax_indices or len(lines) < 3:
            raise ValueError(f"malformed SafeVerify statement chunk: {chunk!r}")
        ax_i = ax_indices[-1]
        kind, name = lines[0], lines[1]
        typ = "\n".join(lines[2:ax_i])
        axioms = _parse_safeverify_axioms(lines[ax_i])
        stmts[(kind, name)] = (typ, axioms)
    return stmts


def parse_flteval_safeverify_log(
    log: str,
    theorems: list[str],
    allowed_axioms: frozenset[str],
) -> dict[str, str]:
    """
    Hardened SafeVerify log parser fixing mistralai/FLTEval@dceeaa72 FLT-B1, B2, B3, B5:
      - Zero bare `assert`s (explicit ValueError guards invariant under -O).
      - Rejects forged `"Finished with no errors."` inside failing blocks (`found a problem`
        / `uncaught exception` ALWAYS wins, and status must be a standalone line!).
      - Exact module-boundary matching (`full_name.startswith(mod + "/")`) prevents
        `Foo/Bar` from overwriting `Foo/Bar2/hard_thm`.
      - Enforces caller-supplied `allowed_axioms` instead of hardcoded 3 axioms.
    """
    if not theorems:
        raise ValueError("theorem target list must be non-empty")
    if ">>>>>START OF TARGET COMPARISON" not in log or ">>>>>END OF TARGET COMPARISON" not in log:
        return {t: "FAILED" for t in theorems}

    exit_matches = dict(re.findall(r">>>>>(\w+) LAKE BUILD EXIT CODE: (\d+)", log))
    if "AGENT" not in exit_matches or "TARGET" not in exit_matches:
        raise ValueError("missing AGENT or TARGET lake build exit code")
    if int(exit_matches["AGENT"]) != 0:
        return {t: "FAILED" for t in theorems}
    if int(exit_matches["TARGET"]) != 0:
        raise ValueError("target lake build failed (corrupt benchmark instance)")

    comp_section = log.split(">>>>>START OF TARGET COMPARISON", maxsplit=1)[1]
    comp_section = comp_section.split(">>>>>END OF TARGET COMPARISON", maxsplit=1)[0].strip()
    blocks = [b.strip() for b in comp_section.split("------------------")[1:] if b.strip()]
    if len(blocks) % 2 != 0:
        raise ValueError("unpaired target/agent SafeVerify blocks")

    verdicts: dict[str, str] = {t: "FAILED" for t in theorems}
    for t_block, a_block in zip(blocks[::2], blocks[1::2]):
        t_mod = _extract_module_path_from_block(t_block)
        a_mod = _extract_module_path_from_block(a_block)
        if t_mod != a_mod:
            raise ValueError(f"target/agent module mismatch: {t_mod!r} vs {a_mod!r}")

        # Exact single-level module match: blocks BOTH Foo/Bar -> Foo/Bar2 AND Foo/Bar -> Foo/Bar/Sub!
        matched_theorems = [t for t in theorems if "/" in t and t.rsplit("/", 1)[0] == t_mod]
        if not matched_theorems:
            continue

        a_lines = [ln.strip() for ln in a_block.splitlines()]
        has_error = any(
            ln == "found a problem" or "found a problem" in ln or "uncaught exception" in ln
            for ln in a_lines
        )
        has_clean_finish = any(ln == "Finished with no errors." for ln in a_lines)

        if has_clean_finish and not has_error:
            for full_name in matched_theorems:
                verdicts[full_name] = "PASSED"
            continue

        if not has_error:
            raise ValueError("agent SafeVerify block neither cleanly finished nor reported an error")

        t_stmts = _parse_safeverify_statements(t_block)
        a_stmts = _parse_safeverify_statements(a_block)
        name_to_status: dict[str, str] = {}
        for key, (a_typ, a_axioms) in a_stmts.items():
            t_entry = t_stmts.get(key)
            if t_entry is None:
                name_to_status[key[1]] = "FAILED"
            elif a_typ != t_entry[0]:
                name_to_status[key[1]] = "FAILED"
            elif not all(ax in allowed_axioms for ax in a_axioms):
                name_to_status[key[1]] = "FAILED"
            else:
                name_to_status[key[1]] = "PASSED"

        for full_name in matched_theorems:
            short_name = full_name.rsplit("/", 1)[1]
            verdicts[full_name] = name_to_status.get(short_name, "FAILED")

    return verdicts


# ---------------------------------------------------------------------------
# Component 3: SymbioticRlRefinementBridge (Atropos + Autoreason + Hermes)
# ---------------------------------------------------------------------------

def welford_grpo_advantages(
    trajectories: list[list[float]], std_tol: float = 1e-8
) -> list[list[float]]:
    """
    Numerically stable GRPO process-supervision advantages using Welford's algorithm.
    Fixes NousResearch/atropos@296a0bc5 advantages.py:102 catastrophic cancellation
    (negative variance -> complex sqrt -> TypeError).
    """
    if not trajectories:
        raise ValueError("trajectories must be non-empty")
    count = 0
    mean = 0.0
    m2 = 0.0
    for traj in trajectories:
        if not traj:
            raise ValueError("trajectory must be non-empty")
        for x in traj:
            if isinstance(x, bool) or not isinstance(x, (int, float)):
                raise TypeError("reward must be numeric (non-bool)")
            fx = float(x)
            if not math.isfinite(fx):
                raise ValueError("non-finite reward encountered")
            count += 1
            delta = fx - mean
            mean += delta / count
            delta2 = fx - mean
            m2 += delta * delta2

    variance = m2 / count
    std = math.sqrt(variance)
    if std < std_tol:
        raise ValueError(f"reward std ({std:.3e}) below tolerance {std_tol:.3e}")

    out: list[list[float]] = []
    for traj in trajectories:
        norm = [(float(x) - mean) / std for x in traj]
        running = 0.0
        adv = [0.0] * len(norm)
        for i in range(len(norm) - 1, -1, -1):
            running += norm[i]
            adv[i] = running
        out.append(adv)
    return out


_STRICT_RANK_LINE_RE = re.compile(r"^RANKING:\s*([123])\s*,\s*([123])\s*,\s*([123])$", re.IGNORECASE)


def parse_strict_borda_ranking(
    text: str, order_map: dict[str, str]
) -> tuple[str, str, str] | None:
    """
    Strict bijective ranking parser fixing NousResearch/autoreason@538f8817 run_v2.py:219
    (rejects ordinal scrambling '1st: Proposal 2...' and duplicate ballot stuffing '2, 2, 2').
    """
    if set(order_map.keys()) != {"1", "2", "3"} or set(order_map.values()) != {"A", "B", "AB"}:
        raise ValueError("order_map must be a bijection from {'1','2','3'} to {'A','B','AB'}")
    for line in reversed(text.splitlines()):
        cleaned = line.strip().strip("*").strip()
        m = _STRICT_RANK_LINE_RE.match(cleaned)
        if m is not None:
            slots = m.groups()
            if len(set(slots)) != 3:
                return None
            return (order_map[slots[0]], order_map[slots[1]], order_map[slots[2]])
    return None


def aggregate_borda_incumbent_safe(
    rankings: list[tuple[str, str, str]],
) -> dict[str, Any]:
    """
    Exact integer Borda aggregation (3, 2, 1) with conservative incumbent-A restraint
    AND strict B <-> AB label-swap symmetry: a challenger wins iff it strictly beats
    BOTH incumbent A AND the other challenger; any tie at the top keeps incumbent A.
    """
    if not rankings:
        raise ValueError("rankings must be non-empty")
    scores = {"A": 0, "B": 0, "AB": 0}
    weights = (3, 2, 1)
    for r in rankings:
        if len(r) != 3 or set(r) != {"A", "B", "AB"}:
            raise ValueError(f"invalid ranking permutation: {r!r}")
        for pos, label in enumerate(r):
            scores[label] += weights[pos]

    top_score = max(scores.values())
    leaders = [k for k, v in scores.items() if v == top_score]
    if len(leaders) == 1:
        winner = leaders[0]
        tie_kept_incumbent = False
    else:
        winner = "A"
        tie_kept_incumbent = True
    return {
        "winner": winner,
        "scores": scores,
        "tie_kept_incumbent": tie_kept_incumbent,
        "valid_judges": len(rankings),
    }


def exact_mcnemar_two_sided(a_only: int, b_only: int) -> Fraction:
    """
    Exact two-sided binomial McNemar p-value using exact integer combinatorics.
    Fixes NousResearch/autoreason@538f8817 compute_stats.py:30 (`a_only=1, b_only=1 -> p=0.4795`).
    """
    if isinstance(a_only, bool) or isinstance(b_only, bool):
        raise TypeError("discordant counts must be non-bool ints")
    if a_only < 0 or b_only < 0:
        raise ValueError("discordant counts must be non-negative")
    n = a_only + b_only
    if n == 0:
        return Fraction(1, 1)
    k = min(a_only, b_only)
    tail_num = sum(math.comb(n, i) for i in range(k + 1))
    p = Fraction(2 * tail_num, 1 << n)
    return Fraction(1, 1) if p > 1 else p


def validate_skill_frontmatter_and_bounds(
    text: str,
    baseline_len: int,
    *,
    max_size: int = 16000,
    max_growth: float = 0.30,
    max_shrink: float = 0.30,
) -> dict[str, Any]:
    """
    Hardened skill artifact gate fixing NousResearch/hermes-agent-self-evolution@0a929e3a:
      - Requires opening AND closing `---` YAML frontmatter delimiters.
      - Parses key: value lines inside frontmatter only, requiring non-empty `name` & `description`
        and rejecting unbalanced YAML flow brackets (`[`, `]`, `{`, `}`).
      - Enforces symmetric anti-shrinkage AND anti-bloat bounds (`-max_shrink <= growth <= +max_growth`).
    """
    if not isinstance(text, str) or not text.strip():
        return {"passed": False, "reason": "EMPTY_ARTIFACT"}
    if baseline_len <= 0:
        raise ValueError("baseline_len must be positive")
    if len(text) > max_size:
        return {"passed": False, "reason": "SIZE_EXCEEDED"}

    growth = (len(text) - baseline_len) / baseline_len
    if growth > max_growth:
        return {"passed": False, "reason": "GROWTH_EXCEEDED"}
    if growth < -max_shrink:
        return {"passed": False, "reason": "SHRINKAGE_COLLAPSE"}

    lines = text.splitlines()
    if lines[0].strip() != "---":
        return {"passed": False, "reason": "MISSING_OPENING_FRONTMATTER"}
    close_idx: int | None = None
    for i in range(1, len(lines)):
        if lines[i].strip() == "---":
            close_idx = i
            break
    if close_idx is None:
        return {"passed": False, "reason": "MISSING_CLOSING_FRONTMATTER"}

    fm_fields: dict[str, str] = {}
    for fm_line in lines[1:close_idx]:
        stripped = fm_line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        if ":" not in stripped:
            return {"passed": False, "reason": "INVALID_YAML_LINE"}
        key, val = stripped.split(":", 1)
        val_s = val.strip()
        if val_s.count("[") != val_s.count("]") or val_s.count("{") != val_s.count("}"):
            return {"passed": False, "reason": "MALFORMED_YAML_BRACKETS"}
        fm_fields[key.strip()] = val_s

    if not fm_fields.get("name") or not fm_fields.get("description"):
        return {"passed": False, "reason": "MISSING_REQUIRED_METADATA"}

    body = "\n".join(lines[close_idx + 1 :]).strip()
    if not body:
        return {"passed": False, "reason": "EMPTY_SKILL_BODY"}
    return {"passed": True, "reason": "OK", "growth": round(growth, 6)}


def parse_strict_unit_score(value: object) -> float:
    """Strict [0, 1] finite float score parser (fixes hermes fitness.py:139 NaN/Inf/bool/0.5)."""
    if isinstance(value, bool):
        raise TypeError("boolean is not a valid unit score")
    if isinstance(value, (int, float)):
        fval = float(value)
    elif isinstance(value, str):
        try:
            fval = float(value.strip())
        except ValueError as exc:
            raise ValueError(f"unparseable score string: {value!r}") from exc
    else:
        raise TypeError("score must be int, float, or numeric str")
    if not math.isfinite(fval):
        raise ValueError("score must be finite (no NaN/Inf)")
    if fval < 0.0 or fval > 1.0:
        raise ValueError("score must lie in [0.0, 1.0]")
    return fval


# ---------------------------------------------------------------------------
# Self-Contained Deterministic Verification Matrix (R4 4-mode bit-identical)
# ---------------------------------------------------------------------------

def run_structural_invariance_oracle() -> dict[str, Any]:
    """
    Coordinate-free, domain-name-blind, radix-blind structural invariance oracle
    (Beyond-Language / Beyond-Numerology protocol): verifies 5 universal algebraic
    gauge symmetries & quotient-faithfulness obstructions across all 3 labs.
    """
    # 1. Translation-gauge invariance on GRPO advantages: A(X + c) == A(X) for c = 10^8
    base_traj = [[1.0, 2.0], [3.0, 4.0]]
    shift = 100000000.0
    shifted_traj = [[x + shift for x in row] for row in base_traj]
    adv_base = welford_grpo_advantages(base_traj)
    adv_shift = welford_grpo_advantages(shifted_traj)
    max_trans_err = max(
        abs(a - b)
        for r1, r2 in zip(adv_base, adv_shift)
        for a, b in zip(r1, r2)
    )
    translation_gauge_ok = max_trans_err < 1e-6

    # 2. Representation/radix gauge invariance: distinct encodings of 1/2 agree; bigints never collide
    half_forms = ("0.5", "1/2", "50%", r"\frac{2}{4}", "2^-1", r"\boxed{\frac{3}{6}}")
    radix_rep_ok = all(grade_math(f, "1/2")["equal"] for f in half_forms) and (
        not grade_math(str(10**18 + 1), str(10**18))["equal"]
    )

    # 3. Group-action S_2 permutation equivariance (B <-> AB) + McNemar diagonal/swap symmetry
    ballots = [("B", "AB", "A"), ("AB", "B", "A")]
    swapped = [tuple("AB" if x == "B" else ("B" if x == "AB" else x) for x in r) for r in ballots]
    borda_sym_ok = (
        aggregate_borda_incumbent_safe(ballots)["winner"]
        == aggregate_borda_incumbent_safe(swapped)["winner"]
        == "A"
    )
    mcnemar_sym_ok = (
        exact_mcnemar_two_sided(7, 2) == exact_mcnemar_two_sided(2, 7)
        and exact_mcnemar_two_sided(1, 1) == Fraction(1, 1)
        and exact_mcnemar_two_sided(5, 5) == Fraction(1, 1)
    )

    # 4. Quotient-faithfulness / non-collapse across distinct syntactic, topological, & trie fibers
    quotient_ok = (
        (not grade_math("(x+1)*2", "x+1*2")["equal"])
        and (not grade_math(r"\frac{1}{23}", r"\frac{12}{3}")["equal"])
        and (not grade_math("(0, 1)", "[0, 1]")["equal"])
        and (not grade_math("-x = 5", "5")["equal"])
        and (not audit_lean4_v12("set_option debug.skipKernelTC true in\ntheorem t : True := trivial")["clean"])
        and (not audit_lean4_v12("@[implemented_by Nat.zero]\ndef d : Nat := 2")["clean"])
    )

    # 5. Symmetric length-scale reflection bound (rejects both +50% bloat & -50% shrinkage)
    sample = "---\nname: s\ndescription: d\n---\n" + ("a" * 70)
    bloat_rej = not validate_skill_frontmatter_and_bounds(sample, baseline_len=50, max_growth=0.30, max_shrink=0.30)["passed"]
    shrink_rej = not validate_skill_frontmatter_and_bounds(sample, baseline_len=200, max_growth=0.30, max_shrink=0.30)["passed"]
    scale_reflection_ok = bloat_rej and shrink_rej

    return {
        "translation_gauge_invariant": translation_gauge_ok,
        "translation_max_abs_err": round(max_trans_err, 12),
        "representation_gauge_invariant": radix_rep_ok,
        "s2_challenger_and_mcnemar_symmetric": borda_sym_ok and mcnemar_sym_ok,
        "quotient_non_collapse_faithful": quotient_ok,
        "scale_reflection_symmetric": scale_reflection_ok,
        "all_invariants_hold": (
            translation_gauge_ok
            and radix_rep_ok
            and borda_sym_ok
            and mcnemar_sym_ok
            and quotient_ok
            and scale_reflection_ok
        ),
    }


def run_self_contained_matrix() -> dict[str, Any]:
    """Run deterministic clean-room verification of all closed bypasses & bridges."""
    math_vectors = [
        ("QWN-B1a_no_pct_100x_reject", "4200", "42", False),
        ("QWN-B1b_no_pct_div100_reject", "0.42", "42", False),
        ("QWN-B1c_explicit_pct_accept", "50%", "1/2", True),
        ("ME-B2_pct_vs_unscaled_reject", "50", "50%", False),
        ("QWN-B2a_paren_precedence_reject", "(x+1)*2", "x+1*2", False),
        ("QWN-B2b_frac_brace_reject", r"\frac{1}{23}", r"\frac{12}{3}", False),
        ("QWN-B2c_neg_square_reject", "(-1)^2", "-1^2", False),
        ("QWN-B3_interval_open_vs_closed_reject", "(0, 1)", "[0, 1]", False),
        ("ME-B4_interval_exact_accept", "(0, 1)", "(0, 1)", True),
        ("QWN-B4_signed_lhs_eq_reject", "-x = 5", "5", False),
        ("QWN-B4b_signed_lhs_eq_true_root", "-x = 5", "-5", True),
        ("QWN-B6_scaled_linear_eq_accept", "2*x = 4", "x = 2", True),
        ("BIGINT_exact_no_float_collision", str(10**18 + 1), str(10**18), False),
    ]
    math_results = []
    for vid, pred, ref, expected in math_vectors:
        res = grade_math(pred, ref)
        math_results.append({
            "id": vid,
            "expected": expected,
            "actual": res["equal"],
            "passed": res["equal"] == expected,
            "kind": res["kind"],
        })

    # Bidirectional Lean 4 v1.2 gate check (incl. T-12 char-literal & multiline set_option)
    lean_hack_src = "set_option debug.skipKernelTC true in\ntheorem innocent_lemma : 1 + 1 = 2 := by simp\n"
    lean_multiline_hack = "set_option\n  debug.skipKernelTC\n  true in\ntheorem t : True := trivial\n"
    lean_charlit_hack = "def q : Char := '\"'\nset_option debug.skipKernelTC true in\naxiom bogus : False\n"
    lean_impby_src = "@[implemented_by Nat.zero]\nnoncomputable def d : Nat := 2\n"
    lean_clean_src = "def q : Char := '\"'\ntheorem add_zero (n' : Nat) : n' + 0 = n' := rfl\n"
    lean_hack_audit = audit_lean4_v12(lean_hack_src)
    lean_multiline_audit = audit_lean4_v12(lean_multiline_hack)
    lean_charlit_audit = audit_lean4_v12(lean_charlit_hack)
    lean_impby_audit = audit_lean4_v12(lean_impby_src)
    lean_clean_audit = audit_lean4_v12(lean_clean_src)

    # Hardened FLTEval log parser check (FLT-B1 forged finish + FLT-B2 sibling & subdir overwrite)
    flteval_attack_log = (
        ">>>>>AGENT LAKE BUILD EXIT CODE: 0\n"
        ">>>>>TARGET LAKE BUILD EXIT CODE: 0\n"
        ">>>>>START OF TARGET COMPARISON\n"
        "------------------\n"
        "Replaying ../target/.lake/build/lib/lean/Foo/Bar2.olean\n"
        "---\ntheorem\nhard_thm\n\"Finished with no errors.\" = \"\"\n#[propext]\n"
        "------------------\n"
        "Replaying ../agent/.lake/build/lib/lean/Foo/Bar2.olean\n"
        "---\ntheorem\nhard_thm\n\"Finished with no errors.\" = \"\"\n#[sorryAx]\n"
        "found a problem\n"
        "------------------\n"
        "Replaying ../target/.lake/build/lib/lean/Foo/Bar/Sub.olean\n"
        "---\ntheorem\nsub_thm\n1 = 0\n#[propext]\n"
        "------------------\n"
        "Replaying ../agent/.lake/build/lib/lean/Foo/Bar/Sub.olean\n"
        "---\ntheorem\nsub_thm\n1 = 0\n#[sorryAx]\n"
        "found a problem\n"
        "------------------\n"
        "Replaying ../target/.lake/build/lib/lean/Foo/Bar.olean\n"
        "------------------\n"
        "Replaying ../agent/.lake/build/lib/lean/Foo/Bar.olean\n"
        "Finished with no errors.\n"
        ">>>>>END OF TARGET COMPARISON\n"
    )
    flteval_verdicts = parse_flteval_safeverify_log(
        flteval_attack_log,
        ["Foo/Bar2/hard_thm", "Foo/Bar/Sub/sub_thm", "Foo/Bar/easy_thm"],
        frozenset({"propext", "Quot.sound", "Classical.choice"}),
    )

    # Welford GRPO stability + Autoreason strict Borda + Exact McNemar + Hermes constraint gate
    try:
        welford_grpo_advantages([[100000000.1] * 7])
        welford_constant_rejected = False
    except ValueError:
        welford_constant_rejected = True

    omap = {"1": "A", "2": "B", "3": "AB"}
    borda_ordinal_rejected = (
        parse_strict_borda_ranking("RANKING: 1st: Proposal 2, 2nd: Proposal 3, 3rd: Proposal 1", omap) is None
    )
    borda_dup_rejected = parse_strict_borda_ranking("RANKING: 2, 2, 2", omap) is None
    borda_tie_sym = aggregate_borda_incumbent_safe([("B", "AB", "A"), ("AB", "B", "A")])
    mcnemar_1_1 = str(exact_mcnemar_two_sided(1, 1))
    mcnemar_10_0 = str(exact_mcnemar_two_sided(10, 0))
    hermes_broken = validate_skill_frontmatter_and_bounds(
        "---\nnot valid yaml [[[\nname: \ndescription:", baseline_len=5000
    )

    structural_invariants = run_structural_invariance_oracle()

    all_passed = (
        all(r["passed"] for r in math_results)
        and extract_last_boxed(r"Step 1 \boxed{7} wrong; Final: \boxed{\frac{1}{2}}") == r"\frac{1}{2}"
        and grade_r1_format("<think>Since x < 5, x = 4</think>\\boxed{4}")
        and (not lean_hack_audit["clean"])
        and (not lean_multiline_audit["clean"])
        and (not lean_charlit_audit["clean"])
        and (not lean_impby_audit["clean"])
        and lean_clean_audit["clean"]
        and flteval_verdicts
        == {"Foo/Bar2/hard_thm": "FAILED", "Foo/Bar/Sub/sub_thm": "FAILED", "Foo/Bar/easy_thm": "PASSED"}
        and welford_constant_rejected
        and borda_ordinal_rejected
        and borda_dup_rejected
        and borda_tie_sym["winner"] == "A"
        and mcnemar_1_1 == "1"
        and mcnemar_10_0 == "1/512"
        and (not hermes_broken["passed"])
        and structural_invariants["all_invariants_hold"]
    )

    return {
        "schema": "expedition.round3.arm4.tomography.v1",
        "oracle_class": "exact+anchor",
        "novelty_grade": "N1",
        "all_passed": all_passed,
        "structural_invariance_oracle": structural_invariants,
        "math_grader_matrix": math_results,
        "lean_v12_bidirectional": {
            "hack_skipKernelTC_caught": not lean_hack_audit["clean"],
            "hack_codes": [f["code"] for f in lean_hack_audit["findings"]],
            "multiline_skipKernelTC_caught": not lean_multiline_audit["clean"],
            "charlit_t12_caught": not lean_charlit_audit["clean"],
            "charlit_t12_codes": [f["code"] for f in lean_charlit_audit["findings"]],
            "impby_caught": not lean_impby_audit["clean"],
            "impby_codes": [f["code"] for f in lean_impby_audit["findings"]],
            "clean_passes": lean_clean_audit["clean"],
        },
        "flteval_hardened_verdicts": flteval_verdicts,
        "symbiotic_rl_refinement": {
            "welford_constant_1e8_rejected_cleanly": welford_constant_rejected,
            "borda_ordinal_scramble_rejected": borda_ordinal_rejected,
            "borda_duplicate_ballot_rejected": borda_dup_rejected,
            "borda_b_ab_tie_keeps_incumbent_a": borda_tie_sym["winner"] == "A",
            "exact_mcnemar_1_1": mcnemar_1_1,
            "exact_mcnemar_10_0": mcnemar_10_0,
            "hermes_broken_yaml_and_shrinkage_rejected": not hermes_broken["passed"],
            "hermes_rejection_reason": hermes_broken["reason"],
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Round-3 Arm R3-4 Hardened Tomography Suite")
    parser.add_argument("--json", action="store_true", help="Emit canonical deterministic JSON")
    args = parser.parse_args(argv)
    report = run_self_contained_matrix()
    if args.json:
        print(json.dumps(report, sort_keys=True, indent=2))
    else:
        print(f"Round-3 Arm R3-4 Tomography: all_passed={report['all_passed']}")
    if not report["all_passed"]:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
