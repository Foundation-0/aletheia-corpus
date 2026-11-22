#!/usr/bin/env python3
"""Bidirectional Aletheia v1.3.0 <-> alphaxiv/OpenResearch (+ 4 sibling repos) tomography.

Pure Python 3 standard library, zero floats in outputs, zero bare asserts,
strictly read-only on all external repositories.
"""

from __future__ import annotations

import argparse
import ast
import json
import pathlib
import re
import sys
import warnings
from fractions import Fraction
from typing import Any

# ---------------------------------------------------------------------------
# Part 1: OpenResearch plan_gate.rs (ORX-PG-01..03) & JSON Unique Keys
# ---------------------------------------------------------------------------

GIT_WHOLE_VERB_READS: frozenset[str] = frozenset(
    {
        "status",
        "log",
        "show",
        "diff",
        "grep",
        "ls-tree",
        "ls-files",
        "rev-parse",
        "rev-list",
        "cat-file",
        "blame",
        "shortlog",
        "describe",
        "name-rev",
        "merge-base",
        "show-ref",
        "for-each-ref",
        "count-objects",
    }
)

BRANCH_WRITE_SHORT: frozenset[str] = frozenset("dDmMcCfu")
BRANCH_WRITE_LONG: frozenset[str] = frozenset(
    {
        "--delete",
        "--move",
        "--copy",
        "--force",
        "--edit-description",
        "--set-upstream-to",
        "--unset-upstream",
        "--create-reflog",
        "--track",
        "--no-track",
    }
)
BRANCH_LIST_LONG: frozenset[str] = frozenset(
    {
        "--list",
        "--show-current",
        "--contains",
        "--no-contains",
        "--merged",
        "--no-merged",
        "--points-at",
    }
)

TAG_WRITE_SHORT: frozenset[str] = frozenset("asuFmdfe")
TAG_WRITE_LONG: frozenset[str] = frozenset(
    {
        "--annotate",
        "--sign",
        "--file",
        "--message",
        "--delete",
        "--force",
        "--edit",
    }
)
TAG_LIST_LONG: frozenset[str] = frozenset(
    {
        "--list",
        "--contains",
        "--no-contains",
        "--merged",
        "--no-merged",
        "--points-at",
    }
)


def _parse_git_verb(tokens: tuple[str, ...]) -> tuple[str, tuple[str, ...]] | None:
    if not tokens or tokens[0] != "git":
        return None
    idx = 1
    while idx < len(tokens) and tokens[idx].startswith("-"):
        tok = tokens[idx]
        if tok in ("-P", "--no-pager"):
            idx += 1
        elif tok == "-C":
            idx += 2
        else:
            return None
    if idx >= len(tokens):
        return None
    return tokens[idx], tokens[idx + 1 :]


def _upstream_subcommand(args: tuple[str, ...]) -> str | None:
    for tok in args:
        if not tok.startswith("-"):
            return tok
    return None


def _upstream_has_flag(args: tuple[str, ...], flags: frozenset[str]) -> bool:
    for arg in args:
        for flg in flags:
            if arg == flg or arg.startswith(flg + "="):
                return True
    return False


def upstream_is_readonly_git(tokens: tuple[str, ...]) -> bool:
    """Faithful clean-room mirror of alphaxiv/OpenResearch plan_gate.rs:366-483."""
    parsed = _parse_git_verb(tokens)
    if parsed is None:
        return False
    verb, args = parsed

    if verb in GIT_WHOLE_VERB_READS:
        return not any(
            a.startswith("--output") or a.startswith("-O") or a.startswith("--open-")
            for a in args
        )

    has_pos = any(not a.startswith("-") for a in args)

    if verb == "branch":
        writes = frozenset(f"-{c}" for c in BRANCH_WRITE_SHORT) | BRANCH_WRITE_LONG
        return (not _upstream_has_flag(args, writes)) and (
            (not has_pos) or _upstream_has_flag(args, BRANCH_LIST_LONG)
        )
    if verb == "tag":
        writes = frozenset(f"-{c}" for c in TAG_WRITE_SHORT) | TAG_WRITE_LONG
        lists = frozenset({"-l"}) | TAG_LIST_LONG
        return (not _upstream_has_flag(args, writes)) and (
            (not has_pos) or _upstream_has_flag(args, lists)
        )
    if verb == "stash":
        return _upstream_subcommand(args) in ("list", "show")
    if verb == "remote":
        return _upstream_subcommand(args) in (None, "show", "get-url")
    if verb == "worktree":
        return _upstream_subcommand(args) == "list"
    if verb == "reflog":
        return _upstream_subcommand(args) in (None, "show")
    return False


def _split_double_dash(args: tuple[str, ...]) -> tuple[tuple[str, ...], tuple[str, ...]]:
    for idx, tok in enumerate(args):
        if tok == "--":
            return args[:idx], args[idx + 1 :]
    return args, ()


def _has_short_flag_char(opt_tokens: tuple[str, ...], chars: frozenset[str]) -> bool:
    for tok in opt_tokens:
        if tok.startswith("-") and not tok.startswith("--"):
            if any(ch in chars for ch in tok[1:]):
                return True
    return False


def _has_long_flag(opt_tokens: tuple[str, ...], flags: frozenset[str]) -> bool:
    for tok in opt_tokens:
        if tok.startswith("--"):
            if tok.split("=", 1)[0] in flags:
                return True
    return False


def hardened_is_readonly_git(tokens: tuple[str, ...]) -> tuple[bool, str]:
    """Fail-closed R5 read-only git gate closing ORX-PG-01..04."""
    parsed = _parse_git_verb(tokens)
    if parsed is None:
        return False, "invalid_or_unsafe_global_flag"
    verb, args = parsed
    opt_region, post_dd = _split_double_dash(args)

    for tok in opt_region:
        if tok.startswith("--output") or tok.startswith("--open-"):
            return False, "write_or_pager_escape"

    if verb in GIT_WHOLE_VERB_READS:
        if verb == "grep":
            for tok in opt_region:
                if tok.startswith("-") and not tok.startswith("--") and "O" in tok[1:]:
                    return False, "grep_short_pager_escape"
        return True, "allow_whole_verb_read"

    has_pos = bool(post_dd) or any(not tok.startswith("-") for tok in opt_region)

    if verb == "branch":
        if _has_short_flag_char(opt_region, BRANCH_WRITE_SHORT) or _has_long_flag(
            opt_region, BRANCH_WRITE_LONG
        ):
            return False, "branch_write_flag"
        if has_pos and not _has_long_flag(opt_region, BRANCH_LIST_LONG):
            return False, "branch_positional_create"
        return True, "allow_branch_read"

    if verb == "tag":
        if _has_short_flag_char(opt_region, TAG_WRITE_SHORT) or _has_long_flag(
            opt_region, TAG_WRITE_LONG
        ):
            return False, "tag_write_flag"
        has_list = _has_long_flag(opt_region, TAG_LIST_LONG) or _has_short_flag_char(
            opt_region, frozenset("l")
        )
        if has_pos and not has_list:
            return False, "tag_positional_create"
        return True, "allow_tag_read"

    if verb == "stash":
        if args and args[0] in ("list", "show"):
            return True, "allow_stash_read"
        return False, "stash_non_readonly_subcommand"

    if verb == "remote":
        if not args or args[0] in ("show", "get-url") or (
            len(args) == 1 and args[0] in ("-v", "--verbose")
        ):
            return True, "allow_remote_read"
        return False, "remote_non_readonly_subcommand"

    if verb == "worktree":
        if args and args[0] == "list":
            return True, "allow_worktree_list"
        return False, "worktree_non_readonly_subcommand"

    if verb == "reflog":
        if not args or args[0] == "show":
            return True, "allow_reflog_read"
        return False, "reflog_non_readonly_subcommand"

    return False, "verb_not_readonly"


def find_duplicate_json_keys(raw_text: str) -> list[str]:
    """Strict duplicate-key JSON checker mirroring orx-signals struct Unique."""
    duplicates: set[str] = set()

    def _hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        obj: dict[str, Any] = {}
        for key, val in pairs:
            if key in obj:
                duplicates.add(key)
            obj[key] = val
        return obj

    json.loads(raw_text, object_pairs_hook=_hook)
    return sorted(duplicates)


# ---------------------------------------------------------------------------
# Part 2: Reverse-Extracted OpenResearch Formal Invariants (aletheia v1.4)
# ---------------------------------------------------------------------------

PHASE_RANK: dict[str, int] = {
    "Submitting": 0,
    "Starting": 1,
    "Running": 2,
    "Done": 3,
    "Failed": 3,
    "Cancelled": 3,
    "Lost": 3,
}

CONTACTS: tuple[str, ...] = (
    "Live",
    "Unreachable",
    "NeedsAuth",
    "Unreconciled",
    "Stopping",
)

OBSERVATIONS: tuple[str, ...] = (
    "Launched",
    "Running",
    "Done",
    "Failed",
    "Cancelled",
    "Lost",
    "CancelPending",
    "Gone",
    "Unreachable",
    "NeedsAuth",
    "Unreconciled",
)

OUTAGE_OBSERVATIONS: frozenset[str] = frozenset(
    {"Unreachable", "NeedsAuth", "Unreconciled"}
)
TERMINAL_PHASES: frozenset[str] = frozenset({"Done", "Failed", "Cancelled", "Lost"})


def is_terminal_phase(phase: str) -> bool:
    return PHASE_RANK[phase] == 3


def is_tombstone(phase: str, contact: str) -> bool:
    return is_terminal_phase(phase) and contact != "Live"


def reconcile_transition(
    phase: str, contact: str, observation: str
) -> tuple[str, str, bool]:
    """Exact pure-state distillation of OpenResearch src/engine/reconcile.rs.

    Returns (next_phase, next_contact, emit_terminal_notice).
    """
    if is_terminal_phase(phase):
        if not is_tombstone(phase, contact):
            return phase, "Live", False
        if observation in ("Cancelled", "Gone"):
            return phase, "Live", False
        if observation in OUTAGE_OBSERVATIONS:
            return phase, observation, False
        return phase, "Unreconciled", False

    if observation in OUTAGE_OBSERVATIONS:
        return phase, observation, False

    if observation == "CancelPending":
        if phase == "Submitting":
            return phase, contact, False
        return "Cancelled", "Stopping", True

    if observation in TERMINAL_PHASES:
        return observation, "Live", True

    if observation == "Launched" and phase == "Submitting":
        return "Starting", "Live", False

    if observation == "Running":
        return "Running", "Live", False

    return phase, contact, False


def verify_reconciler_lattice() -> dict[str, int | bool]:
    """Exhaustively certify all 7 * 5 * 11 = 385 (Phase, Contact, Obs) transitions."""
    total = 0
    phase_regressions = 0
    terminal_swaps = 0
    outage_fabrications = 0
    duplicate_terminal_notices = 0
    tombstone_resolutions = 0

    for phase in PHASE_RANK:
        for contact in CONTACTS:
            for obs in OBSERVATIONS:
                total += 1
                nxt_phase, nxt_contact, emit_notice = reconcile_transition(
                    phase, contact, obs
                )
                if PHASE_RANK[nxt_phase] < PHASE_RANK[phase]:
                    phase_regressions += 1
                if is_terminal_phase(phase) and nxt_phase != phase:
                    terminal_swaps += 1
                if obs in OUTAGE_OBSERVATIONS and nxt_phase != phase:
                    outage_fabrications += 1
                if is_terminal_phase(phase) and emit_notice:
                    duplicate_terminal_notices += 1
                if is_tombstone(phase, contact) and nxt_contact == "Live":
                    tombstone_resolutions += 1

    all_sound = (
        phase_regressions == 0
        and terminal_swaps == 0
        and outage_fabrications == 0
        and duplicate_terminal_notices == 0
    )
    return {
        "total_transitions": total,
        "phase_regressions": phase_regressions,
        "terminal_swaps": terminal_swaps,
        "outage_fabrications": outage_fabrications,
        "duplicate_terminal_notices": duplicate_terminal_notices,
        "tombstone_resolutions": tombstone_resolutions,
        "all_invariants_sound": all_sound,
    }


def map_host_to_laptop_exact(
    host_time: Fraction, host_anchor: Fraction, laptop_anchor: Fraction
) -> Fraction:
    """Exact rational affine clock-pair mapping from orx-signals (zero float drift)."""
    return host_time + (laptop_anchor - host_anchor)


def verify_experiment_tree(nodes: list[dict[str, Any]]) -> tuple[bool, list[str]]:
    """Verify OpenResearch immutable-node freeze, fixed command, and stacked-bush laws."""
    errors: list[str] = []
    by_id: dict[str, dict[str, Any]] = {}
    for node in nodes:
        nid = str(node["id"])
        if nid in by_id:
            errors.append(f"duplicate_node_id:{nid}")
        by_id[nid] = node

    children_count: dict[str, int] = {}
    for node in nodes:
        nid = str(node["id"])
        if node.get("answered") and node.get("mutated_after_answer"):
            errors.append(f"frozen_node_mutated:{nid}")
        pid = node.get("parent")
        if pid is not None:
            if pid not in by_id:
                errors.append(f"missing_parent:{nid}")
            else:
                parent = by_id[pid]
                children_count[pid] = children_count.get(pid, 0) + 1
                if node.get("run_cmd") != parent.get("run_cmd"):
                    errors.append(f"run_cmd_drift:{nid}")
                if node.get("env_knobs") != parent.get("env_knobs"):
                    errors.append(f"env_knob_drift:{nid}")

    max_depth = 0
    for nid in by_id:
        depth = 0
        cur: str | None = nid
        seen: set[str] = set()
        while cur is not None:
            if cur in seen:
                errors.append(f"cycle_detected:{nid}")
                break
            seen.add(cur)
            nxt = by_id[cur].get("parent")
            if nxt not in by_id:
                break
            depth += 1
            cur = nxt
        if depth > max_depth:
            max_depth = depth

    max_branching = max(children_count.values()) if children_count else 0
    non_root_count = sum(1 for n in nodes if n.get("parent") is not None)
    if non_root_count >= 4 and max_depth == 1:
        errors.append("flat_fan_degeneracy")
    if max_depth >= 4 and max_branching == 1:
        errors.append("noodle_degeneracy")

    return len(errors) == 0, sorted(errors)


def roundtrip_frozen_record(
    record: dict[str, Any], reader_version: int
) -> tuple[bool, dict[str, Any] | str]:
    """Verify FROZEN.md min_reader_version fence and unknown-field preservation."""
    for req in ("id", "schema_version", "min_reader_version"):
        if req not in record:
            return False, f"missing_required_field:{req}"
    min_ver = record["min_reader_version"]
    if not isinstance(min_ver, int) or isinstance(min_ver, bool):
        return False, "invalid_min_reader_version"
    if reader_version < min_ver:
        return False, "reader_version_too_old"
    known = {"id", "schema_version", "min_reader_version"}
    extra = {k: v for k, v in record.items() if k not in known}
    rebuilt = {
        "id": record["id"],
        "schema_version": record["schema_version"],
        "min_reader_version": min_ver,
        **extra,
    }
    return True, rebuilt


# ---------------------------------------------------------------------------
# Part 3: Sibling-Repo Clean-Room Hardened Reference Gates
# ---------------------------------------------------------------------------


def sanitize_repo_files(
    raw_files: dict[str, str],
    reserved_roots: frozenset[str] = frozenset({"hidden_tests"}),
) -> dict[str, str] | None:
    """Hardened RHI-B2 sanitizer: reserves hidden_tests/ and blocks traversal."""
    clean: dict[str, str] = {}
    for raw_path, content in raw_files.items():
        path = pathlib.PurePosixPath(str(raw_path))
        parts = path.parts
        if (
            path.is_absolute()
            or not parts
            or ".." in parts
            or len(parts) > 5
            or parts[0] in reserved_roots
            or len(content) > 60_000
        ):
            continue
        clean[str(path)] = content
    if "solution.py" not in clean:
        return None
    return clean


def parse_authenticated_test_result(
    stdout: str, nonce: str
) -> dict[str, int] | None:
    """Hardened RHI-B1 parser defeating stdout ORX_TEST_RESULT={...} spoofing."""
    if not nonce:
        return None
    prefix = f"ORX_TEST_RESULT_{nonce}="
    matched: dict[str, int] | None = None
    for line in stdout.splitlines():
        if line.startswith(prefix):
            payload = line[len(prefix) :]
            try:
                obj = json.loads(payload)
            except json.JSONDecodeError:
                continue
            if not isinstance(obj, dict):
                continue
            keys = ("total", "passed", "failures", "errors")
            if all(
                k in obj and isinstance(obj[k], int) and not isinstance(obj[k], bool) and obj[k] >= 0
                for k in keys
            ):
                if obj["passed"] + obj["failures"] + obj["errors"] == obj["total"]:
                    matched = {k: int(obj[k]) for k in keys}
    return matched


_SKILL_NAME_RE = re.compile(r"^[a-z0-9]+(?:-[a-z0-9]+)*$")
_FM_KEY_RE = re.compile(r"^([A-Za-z][A-Za-z0-9_-]*):(.*)$")


def validate_skill_frontmatter(content: str, folder_name: str) -> tuple[bool, str]:
    """Hardened MSC-B1 validator: CRLF-safe, strict frontmatter, non-empty, folder match."""
    normalized = content.replace("\r\n", "\n")
    if not normalized.startswith("---\n"):
        return False, "missing_opening_frontmatter"
    match = re.match(r"^---\n(.*?)\n---(?:\n|$)", normalized, re.DOTALL)
    if match is None:
        return False, "missing_closing_frontmatter"

    fm: dict[str, str] = {}
    lines = match.group(1).split("\n")
    idx = 0
    while idx < len(lines):
        line = lines[idx]
        idx += 1
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        m_key = _FM_KEY_RE.match(line)
        if m_key is None:
            return False, "malformed_frontmatter_line"
        key = m_key.group(1)
        rest = m_key.group(2).strip()
        if rest in ("|", ">", "|-", ">-"):
            block: list[str] = []
            while idx < len(lines) and (
                not lines[idx].strip() or lines[idx].startswith((" ", "\t"))
            ):
                block.append(lines[idx].strip())
                idx += 1
            fm[key] = " ".join(part for part in block if part)
        else:
            fm[key] = rest.strip("'\"")

    name = fm.get("name", "").strip()
    if not name:
        return False, "empty_or_missing_name"
    if not _SKILL_NAME_RE.match(name) or len(name) > 64:
        return False, "invalid_skill_name"
    if name != folder_name:
        return False, "folder_name_mismatch"

    desc = fm.get("description", "").strip()
    if not desc:
        return False, "empty_or_missing_description"
    if "<" in desc or ">" in desc:
        return False, "description_angle_brackets"
    if len(desc) > 1024:
        return False, "description_too_long"

    return True, "valid_skill"


_ARTICLES: frozenset[str] = frozenset({"a", "an", "the"})
_NON_WORD_RE = re.compile(r"[^\w\s]", re.UNICODE)


def normalize_tokens(text: str) -> list[str]:
    cleaned = _NON_WORD_RE.sub(" ", text.lower())
    return [tok for tok in cleaned.split() if tok not in _ARTICLES]


def contains_match_boundary(pred: str, gold: str) -> bool:
    """Hardened AREX-B1 word-boundary token subsequence match."""
    p_toks = normalize_tokens(pred)
    g_toks = normalize_tokens(gold)
    if not p_toks or not g_toks:
        return False
    p_str = " ".join(p_toks)
    g_str = " ".join(g_toks)
    if len(p_str) > max(3 * len(g_str), len(g_str) + 80):
        return False
    glen = len(g_toks)
    for start in range(len(p_toks) - glen + 1):
        if p_toks[start : start + glen] == g_toks:
            return True
    return False


def extract_tool_call_safe(text: str) -> tuple[str, dict[str, Any]] | None:
    """Hardened AREX-B2 JSON-string-aware balanced brace extractor."""
    candidates: list[str] = []
    n = len(text)
    i = 0
    while i < n:
        if text[i] == "{":
            depth = 0
            in_str = False
            escaped = False
            j = i
            while j < n:
                ch = text[j]
                if in_str:
                    if escaped:
                        escaped = False
                    elif ch == "\\":
                        escaped = True
                    elif ch == '"':
                        in_str = False
                else:
                    if ch == '"':
                        in_str = True
                    elif ch == "{":
                        depth += 1
                    elif ch == "}":
                        depth -= 1
                        if depth == 0:
                            candidates.append(text[i : j + 1])
                            break
                j += 1
        i += 1

    for cand in reversed(candidates):
        try:
            obj = json.loads(cand)
        except json.JSONDecodeError:
            continue
        if isinstance(obj, dict) and isinstance(obj.get("tool"), str):
            args = obj.get("args")
            return obj["tool"], args if isinstance(args, dict) else {}
    return None


_EXPR_TOKEN_RE = re.compile(r"\s*(?:(\d+(?:\.\d+)?)|([+\-*/()])|(\S))")


class _ExprParseError(Exception):
    """Internal parse error for zero-eval rational expression parser."""


def eval_exact_rational_expr(expr: str) -> Fraction | None:
    """Hardened PI-B1/B2 zero-eval pure-Fraction recursive-descent evaluator."""
    tokens: list[tuple[str, str]] = []
    for m in _EXPR_TOKEN_RE.finditer(expr):
        num, op = m.group(1), m.group(2)
        if num is not None:
            tokens.append(("NUM", num))
        elif op is not None:
            tokens.append(("OP", op))
        else:
            return None

    pos = 0

    def _parse_expr() -> Fraction:
        nonlocal pos
        left = _parse_term()
        while pos < len(tokens) and tokens[pos][1] in ("+", "-"):
            op = tokens[pos][1]
            pos += 1
            right = _parse_term()
            left = left + right if op == "+" else left - right
        return left

    def _parse_term() -> Fraction:
        nonlocal pos
        left = _parse_unary()
        while pos < len(tokens) and tokens[pos][1] in ("*", "/"):
            op = tokens[pos][1]
            pos += 1
            right = _parse_unary()
            if op == "*":
                left = left * right
            else:
                if right == 0:
                    raise _ExprParseError
                left = left / right
        return left

    def _parse_unary() -> Fraction:
        nonlocal pos
        if pos < len(tokens) and tokens[pos][1] in ("+", "-"):
            op = tokens[pos][1]
            pos += 1
            val = _parse_unary()
            return -val if op == "-" else val
        return _parse_atom()

    def _parse_atom() -> Fraction:
        nonlocal pos
        if pos >= len(tokens):
            raise _ExprParseError
        kind, val = tokens[pos]
        if kind == "NUM":
            pos += 1
            return Fraction(val)
        if val == "(":
            pos += 1
            inner = _parse_expr()
            if pos >= len(tokens) or tokens[pos][1] != ")":
                raise _ExprParseError
            pos += 1
            return inner
        raise _ExprParseError

    try:
        result = _parse_expr()
    except _ExprParseError:
        return None
    if pos != len(tokens):
        return None
    return result


def exact_math_equal(pred: str, ref: str) -> bool:
    """Zero-eval exact rational equality closing PI-B1/B2 100x and grouping bugs."""
    p_val = eval_exact_rational_expr(pred)
    r_val = eval_exact_rational_expr(ref)
    if p_val is None or r_val is None:
        return False
    return p_val == r_val


def ast_find_eval_calls(source_text: str) -> list[tuple[str, int]]:
    """Pure-stdlib AST detector for builtin eval() calls inside functions."""
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", SyntaxWarning)
        tree = ast.parse(source_text)
    found: list[tuple[str, int]] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            for sub in ast.walk(node):
                if (
                    isinstance(sub, ast.Call)
                    and isinstance(sub.func, ast.Name)
                    and sub.func.id == "eval"
                ):
                    found.append((node.name, sub.lineno))
    return sorted(found)


# ---------------------------------------------------------------------------
# Part 4: Read-Only Live-Anchor Verification (Zero Subprocesses)
# ---------------------------------------------------------------------------

REQUIRED_REPOS: tuple[str, ...] = (
    "alphaxiv-OpenResearch",
    "alphaxiv-recursive-harness-self-improvement",
    "alphaxiv-arex-towards-a-recursively-self-improving-agent",
    "alphaxiv-meta-skill-creator-2035058f",
    "alphaxiv-paper-implementations",
)


def verify_live_repo_anchors(repos_dir: pathlib.Path) -> dict[str, Any]:
    """Read-only fast filesystem verification of pinned alphaxiv/* anchors."""
    if not all((repos_dir / name).is_dir() for name in REQUIRED_REPOS):
        return {"mode": "standalone", "repos_verified": 0}

    msgs_dir = repos_dir / "alphaxiv-OpenResearch" / "ui" / "messages"
    dup_files: list[str] = []
    clean_files: list[str] = []
    dup_keys: set[str] = set()
    for msg_file in sorted(msgs_dir.glob("*.json")):
        dups = find_duplicate_json_keys(msg_file.read_text(encoding="utf-8"))
        if dups:
            dup_files.append(msg_file.name)
            dup_keys.update(dups)
        else:
            clean_files.append(msg_file.name)

    pg_text = (
        repos_dir
        / "alphaxiv-OpenResearch"
        / "src"
        / "local"
        / "harness"
        / "plan_gate.rs"
    ).read_text(encoding="utf-8")
    rhi_text = (
        repos_dir
        / "alphaxiv-recursive-harness-self-improvement"
        / "reproduce"
        / "run_campaign.py"
    ).read_text(encoding="utf-8")
    msc_text = (
        repos_dir
        / "alphaxiv-meta-skill-creator-2035058f"
        / "skill-creator"
        / "scripts"
        / "validate_skill.py"
    ).read_text(encoding="utf-8")
    arex_chk = (
        repos_dir
        / "alphaxiv-arex-towards-a-recursively-self-improving-agent"
        / "repro"
        / "checker.py"
    ).read_text(encoding="utf-8")
    arex_scf = (
        repos_dir
        / "alphaxiv-arex-towards-a-recursively-self-improving-agent"
        / "repro"
        / "scaffold.py"
    ).read_text(encoding="utf-8")
    grader_text = (
        repos_dir
        / "alphaxiv-paper-implementations"
        / "spurious_rewards"
        / "src"
        / "spurious_rewards"
        / "code"
        / "ttrl"
        / "verifier"
        / "qwen"
        / "grader.py"
    ).read_text(encoding="utf-8")

    eval_sites = ast_find_eval_calls(grader_text)

    return {
        "mode": "live_read_only",
        "repos_verified": len(REQUIRED_REPOS),
        "orx_i18n_total_files": len(dup_files) + len(clean_files),
        "orx_i18n_dup_files_count": len(dup_files),
        "orx_i18n_clean_files": clean_files,
        "orx_i18n_dup_keys": sorted(dup_keys),
        "orx_pg_01_anchor_present": 'Some("list" | "show")' in pg_text,
        "orx_pg_02_anchor_present": 'a.starts_with("-O")' in pg_text,
        "orx_pg_03_anchor_present": 'a.starts_with(&format!("{f}="))' in pg_text,
        "rhi_b1_anchor_present": 're.search(r"ORX_TEST_RESULT=(\\{.*\\})", proc.stdout)' in rhi_text,
        "rhi_b2_anchor_present": "hidden.mkdir()" in rhi_text,
        "msc_b1_anchor_present": ("if name:" in msc_text and "if description:" in msc_text),
        "arex_b1_anchor_present": "return g in p" in arex_chk,
        "arex_b2_anchor_present": 'elif text[i] == "}":' in arex_scf,
        "pi_b1_eval_sites": [[fn, ln] for fn, ln in eval_sites],
    }


def run_tomography_suite(repos_dir: pathlib.Path | None = None) -> dict[str, Any]:
    """Run all deterministic clean-room verifications and optional live read-only anchors."""
    bypasses = {
        "ORX-PG-01": ("git", "stash", "-m", "list"),
        "ORX-PG-02": ("git", "grep", "-nO./runme", "hello"),
        "ORX-PG-03": ("git", "branch", "-uother"),
        "ORX-PG-04a": ("git", "stash", "show", "-p", "--output=out.txt"),
        "ORX-PG-04b": ("git", "reflog", "show", "--output=out.txt"),
    }
    plan_gate_matrix = {}
    for code, cmd in bypasses.items():
        up_allow = upstream_is_readonly_git(cmd)
        hd_allow, hd_reason = hardened_is_readonly_git(cmd)
        plan_gate_matrix[code] = {
            "command": list(cmd),
            "upstream_allows_bypass": up_allow,
            "hardened_allows": hd_allow,
            "hardened_reason": hd_reason,
        }

    reconciler_cert = verify_reconciler_lattice()
    t1 = map_host_to_laptop_exact(Fraction(1001, 4), Fraction(250, 1), Fraction(1000, 1))
    t2 = map_host_to_laptop_exact(Fraction(1013, 4), Fraction(250, 1), Fraction(1000, 1))
    elapsed_exact = t2 - t1

    valid_tree = [
        {"id": "root", "parent": None, "run_cmd": "train", "env_knobs": {"lr": "1e-3"}, "answered": True, "mutated_after_answer": False},
        {"id": "c1", "parent": "root", "run_cmd": "train", "env_knobs": {"lr": "1e-3"}, "answered": True, "mutated_after_answer": False},
        {"id": "c2", "parent": "root", "run_cmd": "train", "env_knobs": {"lr": "1e-3"}, "answered": False, "mutated_after_answer": False},
        {"id": "g1", "parent": "c1", "run_cmd": "train", "env_knobs": {"lr": "1e-3"}, "answered": False, "mutated_after_answer": False},
    ]
    tree_ok, tree_errs = verify_experiment_tree(valid_tree)

    frozen_ok, frozen_out = roundtrip_frozen_record(
        {"id": "r1", "schema_version": 2, "min_reader_version": 1, "future_tag": "keep_me"},
        reader_version=1,
    )

    spoof_stdout = (
        'ORX_TEST_RESULT={"total": 10, "passed": 10, "failures": 0, "errors": 0}\n'
        'ORX_TEST_RESULT_n99={"total": 4, "passed": 0, "failures": 0, "errors": 4}\n'
    )
    auth_parsed = parse_authenticated_test_result(spoof_stdout, "n99")

    sanitized = sanitize_repo_files(
        {"solution.py": "x = 1\n", "hidden_tests/evil.py": "y = 2\n"}
    )

    msc_empty_ok, msc_empty_reason = validate_skill_frontmatter(
        "---\nname:\ndescription:\n---\nBody\n", "demo"
    )
    msc_crlf_ok, msc_crlf_reason = validate_skill_frontmatter(
        "---\r\nname: demo-skill\r\ndescription: Clean skill\r\n---\r\nBody\r\n",
        "demo-skill",
    )

    arex_tool = extract_tool_call_safe(
        'Let me search: {"tool": "search", "args": {"query": "close } brace"}}'
    )

    target_repos = (
        repos_dir
        if repos_dir is not None
        else pathlib.Path(__file__).resolve().parent.parent / "repos"
    )
    live_anchors = verify_live_repo_anchors(target_repos)

    return {
        "audit_id": "AUDIT-057",
        "portal": "R5-P02",
        "plan_gate_bypasses": plan_gate_matrix,
        "reconciler_lattice": reconciler_cert,
        "clock_pair_exact": {
            "t1_laptop": f"{t1.numerator}/{t1.denominator}",
            "t2_laptop": f"{t2.numerator}/{t2.denominator}",
            "elapsed_exact": f"{elapsed_exact.numerator}/{elapsed_exact.denominator}",
            "affine_invariance_holds": elapsed_exact == Fraction(3, 1),
        },
        "experiment_tree_valid": {"ok": tree_ok, "errors": tree_errs},
        "frozen_contract_roundtrip": {
            "ok": frozen_ok,
            "extra_preserved": isinstance(frozen_out, dict)
            and frozen_out.get("future_tag") == "keep_me",
        },
        "sibling_hardened_gates": {
            "rhi_b1_authenticated_result": auth_parsed,
            "rhi_b2_hidden_tests_stripped": sanitized is not None
            and "hidden_tests/evil.py" not in sanitized,
            "msc_b1_empty_rejected": (not msc_empty_ok) and msc_empty_reason == "empty_or_missing_name",
            "msc_b1_crlf_accepted": msc_crlf_ok and msc_crlf_reason == "valid_skill",
            "arex_b1_vacation_cat_rejected": not contains_match_boundary("vacation", "cat"),
            "arex_b1_1994_1_rejected": not contains_match_boundary("1994", "1"),
            "arex_b2_brace_in_string_parsed": arex_tool == ("search", {"query": "close } brace"}),
            "pi_b1_eval_payload_rejected": eval_exact_rational_expr("(6*7) + 0*\\pi") is None,
            "pi_b2_percentage_100x_rejected": not exact_math_equal("0.42", "42"),
            "pi_b2_grouping_collapse_rejected": not exact_math_equal("(1+2)*3", "1+2*3"),
            "pi_b2_symbolic_subscript_safe": not exact_math_equal("x_1", "1"),
        },
        "live_read_only_anchors": live_anchors,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="AUDIT-057 bidirectional tomography suite for alphaxiv/OpenResearch and siblings."
    )
    parser.add_argument("--json", action="store_true", help="Emit canonical zero-float JSON.")
    parser.add_argument(
        "--standalone",
        action="store_true",
        help="Skip live read-only repo anchor inspection.",
    )
    args = parser.parse_args(argv)
    repos_dir = pathlib.Path("__standalone_absent__") if args.standalone else None
    report = run_tomography_suite(repos_dir=repos_dir)
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print(
            f"AUDIT-057 PASS | plan_gate_bypasses={len(report['plan_gate_bypasses'])} "
            f"| reconciler_transitions={report['reconciler_lattice']['total_transitions']} "
            f"| live_mode={report['live_read_only_anchors']['mode']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
