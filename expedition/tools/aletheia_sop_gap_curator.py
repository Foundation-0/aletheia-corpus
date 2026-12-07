#!/usr/bin/env python3
"""
Track S158 (`EXP-Q18` / `REC-10`): Operational Knowledge-Factory `SOP-GAP`
Missing-Skill & Audit-Friction Curator (`tools/aletheia_sop_gap_curator.py`).

Scans `verification/AUDIT_LOG.md` and `verification/reports/AUDIT-*.md` strictly
read-only with fail-closed privacy, host-path, model/CLI-provenance, and energy-policy
scrubbing, computing an exact pure-Z/Q (`fractions.Fraction`) recurrence matrix of
external-audit blockers and auto-generating falsifiable Pre-Audit Hardening Checklists
and Candidate Reusable Skill Specs.

Architecture invariants:
  - 100% pure Python 3 stdlib, ZERO float literals, ZERO `ast.Div`, ZERO `pow`/`**`,
    ZERO bare `assert`s (self-verified via built-in `verify_pure_q_ast`).
  - Strict duplicate-key, CRLF, BOM, NaN/Inf, and float-refusing raw-byte JSON loader.
  - Fail-closed public-output scrubber rejecting host paths, private orgs/repos,
    secrets, collaborator handles, external model/CLI identifiers, and energy claims.
  - Atomic `flock`-guarded writes and tamper-evident canonical `payload_sha256` &
    `report_sha256` verified via `hmac.compare_digest`.
"""
from __future__ import annotations

import argparse
import ast
from contextlib import contextmanager
import fcntl
from fractions import Fraction
import hashlib
import hmac
import json
import os
from pathlib import Path
import re
import secrets
import stat
import sys
import time
from typing import Any, Dict, FrozenSet, Iterator, List, Optional, Sequence, Tuple
import unicodedata


SCHEMA_VERSION = "aletheia.sop_gap_curator.v1"
TELEMETRY_SCOPE_POLICY = "AUDIT_FRICTION_AND_SKILL_CURATION_ONLY"
MAX_JSON_DEPTH = 32
MAX_INT_ABS = 1000000000000000000

_HEX64_RE = re.compile(r"^[0-9a-f]{64}\Z")
_RATIONAL_RE = re.compile(r"^-?[0-9]+/[0-9]+\Z")

_FORBIDDEN_SYS_PREFIXES: Tuple[str, ...] = (
    "/etc",
    "/proc",
    "/sys",
    "/dev",
    "/boot",
    "/usr",
    "/bin",
    "/sbin",
    "/lib",
    "/lib64",
    "/var",
)

_FORBIDDEN_HOST_TOKENS: Tuple[str, ...] = (
    "/" + "home/",
    "/" + "Users/",
    "~" + "/",
    "private-" + "publish/",
    "private-" + "publish\\",
)

_FORBIDDEN_PRIVATE_ORGS_RE = re.compile(
    r"\b(?:"
    + "aska" + "-digital|"
    + "aska" + "-site|"
    + "sta" + "tos|"
    + "eth" + "0s|"
    + "aletheia-" + "corpus"
    + r")\b",
    re.IGNORECASE,
)

_FORBIDDEN_MODEL_CLI_RE = re.compile(
    r"\b(?:"
    + "gr" + "ok|"
    + "deep" + "seek|"
    + "mis" + "tral|"
    + "gl" + "m(?:53|flash|-[0-9])?|"
    + "qw" + "en(?:[0-9]|4max)?|"
    + "cl" + "aude|"
    + "son" + "net|"
    + "op" + "us|"
    + "co" + "dex|"
    + "gem" + "ini|"
    + "vi" + "be|"
    + "ki" + "mi|"
    + "mini" + "max|"
    + "open" + "ai|"
    + "anthr" + "opic"
    + r")\b",
    re.IGNORECASE,
)

_FORBIDDEN_HANDLE_RE = re.compile(r"(?<![A-Za-z0-9_])@[a-z][a-z0-9_-]{1,30}\b")

_SECRET_RE = re.compile(
    r"(?:"
    + "gh" + "p_[A-Za-z0-9]{16,}"
    + "|" + "github_" + "pat_[A-Za-z0-9_]{20,}"
    + "|" + "AK" + "IA[0-9A-Z]{16}"
    + "|" + "BEGIN " + "PRIVATE KEY"
    + "|" + "xo" + "x[baprs]-[A-Za-z0-9-]{10,}"
    + "|" + "hf_" + "[A-Za-z0-9]{20,}"
    + r"|\bsk-[A-Za-z0-9]{20,}"
    + r")"
)

_FORBIDDEN_ENERGY_VALUE_RE = re.compile(
    r"(?:"
    r"\b\d[\d.,]*\s*(?:m|u|\u03bc|k|g|t)?(?:w|wh|whr|watts?|joules?|j)\b"
    r"|\b(?:mj|uj|j|wh|kwh|watts?|joules?)\s*(?:per|/)\s*tok(?:en)?s?\b"
    r"|\btok(?:en)?s?\s*(?:per|/)\s*(?:m|u|\u03bc|k)?(?:j|w|wh|joules?|watts?)\b"
    r"|\b(?:less|lower|reduced)\s+(?:in\s+)?(?:energy|power)\b"
    r"|\b(?:energy|power)\s+(?:reduction|savings?|consumption|draw)\b"
    r")",
    re.IGNORECASE,
)

_BLOCKER_VERDICT_RE = re.compile(
    r"(?:"
    r"\b(?:NEEDS[_ -]?FIX|CHANGES[_ -]?REQUESTED|REJECTED)\b"
    r"|(?:verdict|status|outcome)\s*[:|]\s*\*{0,2}\s*(?:FAIL(?:ED)?|FALSIFIED|PARTIAL(?:/FRAGILE)?|BLOCKED|NEEDS[_ -]?FIX|CHANGES[_ -]?REQUESTED|REJECTED)\b"
    r"|blocking\s+defects?\s*[:=]\s*[1-9]"
    r"|##+\s*blocking\b"
    r"|\bB[1-9]\b[^\n]{0,80}\bblocker\b"
    r")",
    re.IGNORECASE,
)

_DISALLOWED_AST_IMPORTS: FrozenSet[str] = frozenset((
    "math",
    "cmath",
    "decimal",
    "numpy",
    "scipy",
    "torch",
    "random",
    "ctypes",
    "operator",
    "importlib",
    "builtins",
))

_DISALLOWED_AST_CALLS: FrozenSet[str] = frozenset((
    "pow",
    "float",
    "complex",
    "eval",
    "exec",
    "getattr",
    "__import__",
))

_DISALLOWED_AST_ATTRS: FrozenSet[str] = frozenset((
    "__truediv__",
    "__rtruediv__",
    "__itruediv__",
    "__pow__",
    "__rpow__",
    "__ipow__",
    "from_float",
    "from_decimal",
    "__builtins__",
))

_SEVERITY_BONUS: Dict[str, Fraction] = {
    "CRITICAL": Fraction(1, 5),
    "HIGH": Fraction(1, 10),
    "MEDIUM": Fraction(0, 1),
}

_REQUIRED_REPORT_KEYS: FrozenSet[str] = frozenset((
    "schema_version",
    "telemetry_scope_policy",
    "built_utc",
    "corpus_summary",
    "corpus_manifest_sha256",
    "recurrence_matrix",
    "pre_audit_hardening_checklist",
    "candidate_skill_specs",
    "payload_sha256",
    "report_sha256",
))

_REQUIRED_CLUSTER_KEYS: FrozenSet[str] = frozenset((
    "cluster_id",
    "slug",
    "title",
    "severity",
    "total_reports_hit",
    "corpus_prevalence_q",
    "corpus_prevalence_pct",
    "blocker_reports_hit",
    "blocker_prevalence_q",
    "blocker_prevalence_pct",
    "audit_log_rows_hit",
    "audit_log_prevalence_q",
    "priority_score_q",
    "promotion_status",
    "candidate_skill_id",
))

# 12 Canonical SOP-GAP Recurring Audit-Friction & Missing-Skill Clusters.
SOP_GAP_CLUSTERS: Tuple[Dict[str, Any], ...] = (
    {
        "cluster_id": "SOP-GAP-01",
        "slug": "pure_q_ast_escape",
        "title": "Pure-Q / Zero-Float AST Escapes & Bare Assert Leaks",
        "severity": "CRITICAL",
        "candidate_skill_id": "aletheia-pure-q-ast-gate",
        "pattern": re.compile(
            r"(?:ast\.div|__truediv__|2\s*\*\*|pow\(|float\s+literal|fraction\(str\)|from_float|"
            r"bare\s+assert|zero[- ]float|sys\.modules|getattr|ast\s+purity|float\s+bypass)",
            re.IGNORECASE,
        ),
        "checklist": (
            "Enforce AST guard banning ast.Assert, float/complex constants, ast.Div, ast.Pow/pow(), getattr/eval/exec/builtins, __truediv__, sys.modules, relative imports, and 1-arg/str Fraction.",
            "Include >= 12 negative AST bypass fixtures covering every banned node and attribute in the R5 test suite.",
            "Verify zero float literals and zero bare asserts across all verifier and oracle scripts.",
        ),
        "skill_trigger": "Before finalizing any pure-Z/Q verifier, oracle, or mathematical certificate script.",
    },
    {
        "cluster_id": "SOP-GAP-02",
        "slug": "json_canonical_dupkey_crlf",
        "title": "Duplicate-Key JSON, Raw-Byte Canonicality, CRLF & Open Key Allowlists",
        "severity": "CRITICAL",
        "candidate_skill_id": "aletheia-strict-json-receipt",
        "pattern": re.compile(
            r"(?:object_pairs_hook|duplicate[- ]key|crlf|read_bytes|raw[- ]byte|extra_key|"
            r"allowlist|rogue_nested|json_depth|non[- ]finite|allow_nan|\bbom\b|canonical[^\n]{0,40}json)",
            re.IGNORECASE,
        ),
        "checklist": (
            "Load JSON receipts from raw bytes (.read_bytes()), failing closed on CRLF (b'\\r'), UTF-8 BOM, NaN/Infinity, floats, and duplicate keys via object_pairs_hook.",
            "Enforce closed key allowlists on root and every nested dictionary plus iterative depth cap.",
            "Verify exact raw-byte canonicality and raw-byte SHA-256 via hmac.compare_digest.",
        ),
        "skill_trigger": "Whenever designing or auditing JSON certificate/receipt loaders and verifiers.",
    },
    {
        "cluster_id": "SOP-GAP-03",
        "slug": "unbound_external_provenance",
        "title": "Unbound External Digests, Self-Referential Receipts & Stale Manifests",
        "severity": "CRITICAL",
        "candidate_skill_id": "aletheia-on-disk-manifest-binder",
        "pattern": re.compile(
            r"(?:unbound[^\n]{0,40}digest|self[- ]referential|pinned_standalone|stale[^\n]{0,30}sha|manifest[^\n]{0,40}mismatch|"
            r"live[- ]recomput|forged[^\n]{0,30}hash|re-?sign(?:ed|ing)?|provenance[^\n]{0,40}digest|not\s+rehashed|format[- ]only)",
            re.IGNORECASE,
        ),
        "checklist": (
            "Hash every bound file directly on disk (zero format-only 64-hex placeholders or constant fallback SHAs).",
            "Validate receipts against live pure-Q recomputation rather than checking only self-signed hash consistency.",
            "Recompute exact file SHA-256s and counts programmatically after the final edit.",
        ),
        "skill_trigger": "Before committing or opening any PR containing JSON certificates or SHA-256 manifests.",
    },
    {
        "cluster_id": "SOP-GAP-04",
        "slug": "energy_policy_regex_bypass",
        "title": "Uncontrolled Telemetry Scope & Normalization Bypass Edge Cases",
        "severity": "HIGH",
        "candidate_skill_id": "aletheia-telemetry-scope-firewall",
        "pattern": re.compile(
            r"(?:energy[- ]policy|mj/tok|tok/j|homoglyph|nfkc|nfkd|rapl|nvml|nvidia-smi|"
            r"wattage|forbidden_energy|uncontrolled\s+laptop|cf/mn)",
            re.IGNORECASE,
        ),
        "checklist": (
            "Normalize policy-scanned text via NFKC -> NFKD -> strip Cf/Mn -> reject non-ASCII homoglyph letters before regex matching.",
            "Maintain full in-repo adversarial + benign control corpora covering key variants, bare units, forward/inverse token ratios, and hardware counter names.",
            "Confirm zero uncontrolled mobile hardware energy or wattage claims in docs, JSON receipts, and PR bodies.",
        ),
        "skill_trigger": "When implementing hardware telemetry validators, HUDs, or benchmark receipt checkers.",
    },
    {
        "cluster_id": "SOP-GAP-05",
        "slug": "lean4_lexer_and_axiom_escape",
        "title": "Lean 4.36 Lexer Desyncs, Metaprogramming & Axiom / Prose-vs-Kernel Gaps",
        "severity": "CRITICAL",
        "candidate_skill_id": "aletheia-lean4-pure-init-guard",
        "pattern": re.compile(
            r"(?:bv_decide|native_decide|classical\.choice|sorryax|leanchecker|prose[- ]vs[- ]kernel|"
            r"guillemet|interpolatedstr|lakefile|unconstrained\s+struct|lean\s*4\.36|infixl|#eval|"
            r"nested\s+comment|ambiguous\s+lex)",
            re.IGNORECASE,
        ),
        "checklist": (
            "Compile all Lean 4.36 modules cold in a clean ephemeral directory, verify #print axioms subset of {propext, Quot.sound}, and run leanchecker --fresh (EC=0).",
            "Ban bv_decide, native_decide, Classical.choice, sorryAx, custom syntax/infix/#eval in lakefile/proofs, and unconstrained-struct constant stubs.",
            "Use char-literal-safe and 3-char doc-comment-safe lexing when statically auditing Lean sources.",
        ),
        "skill_trigger": "Whenever authoring, auditing, or packaging Lean 4.36 formal proof suites.",
    },
    {
        "cluster_id": "SOP-GAP-06",
        "slug": "path_symlink_and_zone_b_io",
        "title": "Path Traversal, Symlink / TOCTOU, System-Path & Zone-B I/O Safety",
        "severity": "HIGH",
        "candidate_skill_id": "aletheia-zone-b-safe-io",
        "pattern": re.compile(
            r"(?:symlink|o_nofollow|unsafe_path|path\s+traversal|\.\.\s+traversal|/etc/passwd|"
            r"toctou|\bfifo\b|devnull|zone[- ]?b|\bflock\b|atomic\s+write|renameat2|short_write)",
            re.IGNORECASE,
        ),
        "checklist": (
            "Route ALL file reads and writes through _check_safe_path rejecting NUL bytes, '..' parts, root '/', system prefixes (/etc../var), symlink targets, and symlink parents.",
            "Open files with os.O_NOFOLLOW and verify stat.S_ISREG(os.fstat(fd).st_mode) before reading or writing.",
            "Use flock-guarded atomic temp-file writes (O_EXCL | O_NOFOLLOW + fsync + os.replace) for persistent artifacts.",
        ),
        "skill_trigger": "When writing CLI file loaders, state writers, or OS/shell scripts.",
    },
    {
        "cluster_id": "SOP-GAP-07",
        "slug": "mutation_and_boolop_survivors",
        "title": "Mutation Testing, AST BoolOp Survivors & External-Runner Attribution",
        "severity": "HIGH",
        "candidate_skill_id": "aletheia-r5-mutation-hardener",
        "pattern": re.compile(
            r"(?:aletheia\s+mutate|mutants?|survivors?|boolop|guard_require_call|guard_except_reject|"
            r"require_ok|counts?\s+without\s+receipts|work-root)",
            re.IGNORECASE,
        ),
        "checklist": (
            "Run external mutation testing (--max-mutants 0 --timeout 25 --workers 4, default and --guards require_ok) and whole-file AST BoolOp conjunct deletion to 100.0% kill rate.",
            "Distinguish in-repo stdlib test suites from external mutation/audit-check runs explicitly in README and PR descriptions.",
            "Avoid redundant adjacent guards or equivalent early-exit branches that produce unkillable mutants.",
        ),
        "skill_trigger": "Before declaring any verifier or tool R5-complete.",
    },
    {
        "cluster_id": "SOP-GAP-08",
        "slug": "prereg_scope_and_law4_honesty",
        "title": "Preregistration vs. Realized Mixing, Scope Overclaim & Control Leakage",
        "severity": "HIGH",
        "candidate_skill_id": "aletheia-prereg-law4-auditor",
        "pattern": re.compile(
            r"(?:prereg(?:istration)?|pre-?run\s+locked|realized\s+outcome|gate[- ]?5|congruence|overclaim|"
            r"cs-08|compute[- ]scaling|leak[- ]free|holm-bonferroni|falsified|law[- ]?4|law[- ]?5)",
            re.IGNORECASE,
        ),
        "checklist": (
            "Keep pre-registered hypothesis/threshold files strictly immutable and separate from realized experimental outcomes.",
            "State exact mathematical scope boundaries (e.g., exact congruence vs. block elimination, standalone replay vs. live recount, honest PARTIAL/FALSIFIED verdicts).",
            "Verify matched compute/eval budgets and zero train-test leakage across all comparative baselines.",
        ),
        "skill_trigger": "When locking experiment preregistrations, writing study reports, or framing novelty claims.",
    },
    {
        "cluster_id": "SOP-GAP-09",
        "slug": "cuda_ptx_atomic_and_spill",
        "title": "Bare-Metal Kernel Atomic Overflow/Wrap, Spills & NaN-Blind Reductions",
        "severity": "HIGH",
        "candidate_skill_id": "aletheia-sm86-kernel-auditor",
        "pattern": re.compile(
            r"(?:ptxas?|sm_86|0\s*b\s+spill|zero[- ]spill|atom\.(?:add|cas|max)|atomicAdd|atomicCAS|"
            r"std::isfinite|nan[- ]blind|union\s+aliasing|--werror|nvcc|register\s+spill|smem\s+canary|triton\s+kernel|cuda\s+kernel)",
            re.IGNORECASE,
        ),
        "checklist": (
            "Use saturating CAS/separate words rather than raw packed u32 atomic adds so multi-CTA/warp storms cannot carry or wrap bits.",
            "Compile CUDA/C++ benchmarks with strict warning flags (nvcc --Werror all-warnings), guard reductions with std::isfinite, and eliminate union aliasing.",
            "Bind ptxas zero-spill receipts directly to committed .cu source SHA-256 digests.",
        ),
        "skill_trigger": "When writing or auditing CUDA/PTX/Triton/C++ kernels and hardware benchmarks.",
    },
    {
        "cluster_id": "SOP-GAP-10",
        "slug": "public_pr_hygiene_and_attribution",
        "title": "Public PR Hygiene, Host-Path Leaks, Handle Scrubbing & Merge-Tree",
        "severity": "HIGH",
        "candidate_skill_id": "aletheia-public-pr-airlock",
        "pattern": re.compile(
            r"(?:merge-tree|\bdco\b|signed-off-by|home_leaks|at_handles|internal\s+tags|"
            r"bsl-1\.1|isprivate|neutral\s+public|collaborator\s+handle|tilde_dependency|cya-gap)",
            re.IGNORECASE,
        ),
        "checklist": (
            "Verify isPrivate == false, DCO Signed-off-by commit, zero host-home or tilde paths, zero collaborator handles, zero internal codenames or external model/CLI tags, and strict license isolation.",
            "Run live git merge-tree --write-tree against origin/main AND every open PR branch (100% RC=0).",
            "Stage locally with 0 pushes until external verification clears PASS.",
        ),
        "skill_trigger": "Before committing, auditing, or opening any public GitHub PR.",
    },
    {
        "cluster_id": "SOP-GAP-11",
        "slug": "type_domain_and_container_guards",
        "title": "Type/Domain Validators, Bool-as-Int Leaks, Ragged Rows & Depth Caps",
        "severity": "MEDIUM",
        "candidate_skill_id": "aletheia-fail-closed-validators",
        "pattern": re.compile(
            r"(?:ragged\s+row|bool[^\n]{0,20}as[^\n]{0,20}int|type\([^\n]{0,20}\)\s+is\s+int|unhashable|recursionerror|"
            r"depth\s+cap|negative\s+index|\boom\b|overflowerror|keyerror|raw\s+traceback|exit\s+code\s+2)",
            re.IGNORECASE,
        ),
        "checklist": (
            "Enforce exact type checks (type(x) is int to reject bool), bounded integer/container sizes, ragged-matrix rejection, and iterative depth caps.",
            "Guard dict/set lookups against unhashable inputs so malformed payloads raise typed domain errors rather than raw TypeError/KeyError.",
            "Catch typed verifier errors at CLI main() and exit cleanly with code 2 and zero raw tracebacks.",
        ),
        "skill_trigger": "When implementing input parsers, matrix/graph validators, or CLI entrypoints.",
    },
    {
        "cluster_id": "SOP-GAP-12",
        "slug": "ci_workflow_and_3mode_parity",
        "title": "CI Workflow Wiring, Shell Error Traps & 3-Mode Isolated `-I` Parity",
        "severity": "MEDIUM",
        "candidate_skill_id": "aletheia-3mode-ci-harness",
        "pattern": re.compile(
            r"(?:3-?mode|3x\s*-i|-i\s+-o\s+-b|-w\s+error|bit-identical|ci\s+workflow|"
            r"verify\.yml|if\s+grep|pycache|pyc=0|partprobe|shellcheck)",
            re.IGNORECASE,
        ),
        "checklist": (
            "Verify bit-identical stdout and 100% test pass across all 3 isolated Python modes (-I -B, -I -O -B, -I -B -W error) with PYC=0.",
            "Wire new verifiers/tests into CI workflows without breaking existing jobs and avoid shell error-swallowing patterns (|| true, unguarded if grep).",
            "Run audit-check --strict-ancestors --safety-scan --strict-unseeded cleanly before handoff.",
        ),
        "skill_trigger": "When adding CI checks, shell scripts, or finalizing verification bundles.",
    },
)


class SopGapError(ValueError):
    """Fail-closed structured error for the SOP-GAP Curator."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"[{code}] {detail}")


def require_ok(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise SopGapError(code, detail)


def is_hex64(val: Any) -> bool:
    return type(val) is str and _HEX64_RE.fullmatch(val) is not None


def check_nonneg_int(val: Any, name: str) -> int:
    require_ok(type(val) is int and 0 <= val <= MAX_INT_ABS, "BAD_NONNEG_INT", f"{name} must be non-negative int")
    return val


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def parse_rational_str(raw: Any) -> Fraction:
    require_ok(type(raw) is str and _RATIONAL_RE.fullmatch(raw) is not None, "INVALID_RATIONAL", f"bad rational {raw!r}")
    num_s, den_s = raw.split("/")
    den = int(den_s)
    require_ok(den > 0, "ZERO_DENOMINATOR", f"denominator must be > 0 in {raw!r}")
    return Fraction(int(num_s), den)


def fmt_pct_hundredths(q: Fraction) -> str:
    scaled = q * Fraction(10000, 1)
    bp = scaled.numerator // scaled.denominator
    whole, frac = divmod(bp, 100)
    return f"{whole}.{frac:02d}%"


def canonical_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")


def _no_dup_object_pairs(pairs: List[Tuple[str, Any]]) -> Dict[str, Any]:
    out: Dict[str, Any] = {}
    for k, v in pairs:
        require_ok(k not in out, "DUPLICATE_JSON_KEY", f"Duplicate JSON key {k!r}")
        out[k] = v
    return out


def _reject_non_finite(token: str) -> Any:
    raise SopGapError("NON_FINITE_JSON", f"Non-finite JSON constant forbidden: {token!r}")


def _reject_float(token: str) -> Any:
    raise SopGapError("FLOAT_FORBIDDEN", f"Float literal forbidden in JSON: {token!r}")


def loads_strict_canonical_json_bytes(raw_bytes: bytes) -> Any:
    """Fail-closed raw-byte JSON loader rejecting BOM, CRLF, floats, NaN/Inf, and duplicate keys."""
    require_ok(isinstance(raw_bytes, bytes), "BAD_JSON_BYTES", "raw_bytes must be bytes")
    require_ok(not raw_bytes.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", "UTF-8 BOM forbidden in canonical JSON")
    require_ok(b"\r" not in raw_bytes, "CRLF_FORBIDDEN", "CRLF forbidden in canonical JSON")
    try:
        text = raw_bytes.decode("utf-8")
        obj = json.loads(
            text,
            object_pairs_hook=_no_dup_object_pairs,
            parse_constant=_reject_non_finite,
            parse_float=_reject_float,
        )
    except SopGapError:
        raise
    except (UnicodeDecodeError, ValueError, RecursionError) as exc:
        raise SopGapError("BAD_JSON", f"Failed strict JSON parse: {exc}") from exc
    return obj


def _is_forbidden_system_path(path_str: str) -> bool:
    if path_str == "/":
        return True
    if path_str.startswith("/dev/shm/"):
        return False
    return any(path_str == pfx or path_str.startswith(pfx + "/") for pfx in _FORBIDDEN_SYS_PREFIXES)


def _check_safe_path(path: Path, label: str) -> Path:
    require_ok(isinstance(path, Path), "UNSAFE_PATH", f"{label} must be Path")
    raw = str(path)
    require_ok("\x00" not in raw and ".." not in path.parts, "UNSAFE_PATH", f"{label} contains NUL or '..'")
    abs_path = Path(os.path.abspath(raw))
    require_ok(not _is_forbidden_system_path(abs_path.as_posix()), "UNSAFE_PATH", f"{label} targets system path")
    require_ok(not abs_path.is_symlink(), "UNSAFE_PATH", f"{label} symlink target forbidden")
    for parent in abs_path.parents:
        require_ok(not parent.is_symlink(), "UNSAFE_PATH", f"{label} symlink parent forbidden")
    return abs_path


def _read_bytes_safe(path: Path, label: str) -> bytes:
    safe = _check_safe_path(path, label)
    fd: Optional[int] = None
    try:
        fd = os.open(str(safe), os.O_RDONLY | os.O_NOFOLLOW)
        st = os.fstat(fd)
        require_ok(stat.S_ISREG(st.st_mode), "UNSAFE_PATH", f"{label} must be a regular file")
        with os.fdopen(fd, "rb") as fh:
            fd = None
            return fh.read()
    except SopGapError:
        raise
    except OSError as exc:
        raise SopGapError("READ_ERR", f"{label}: {exc}") from exc
    finally:
        if fd is not None:
            os.close(fd)


@contextmanager
def _dir_flock(parent_dir: Path) -> Iterator[None]:
    lock_path = parent_dir.joinpath(".sop_gap_curator.lock")
    fd = os.open(str(lock_path), os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        yield
    finally:
        try:
            fcntl.flock(fd, fcntl.LOCK_UN)
        finally:
            os.close(fd)


def _atomic_write_bytes_safe(path: Path, data: bytes) -> None:
    safe = _check_safe_path(path, "write")
    require_ok(safe.parent.is_dir(), "BAD_WRITE_PARENT", "write parent directory must exist")
    with _dir_flock(safe.parent):
        tmp = safe.parent.joinpath(f".{safe.name}.{os.getpid()}.{secrets.token_hex(6)}.tmp")
        fd: Optional[int] = None
        try:
            fd = os.open(str(tmp), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
            view = memoryview(data)
            pos = 0
            while pos < len(view):
                n = os.write(fd, view[pos:])
                require_ok(n > 0, "SHORT_WRITE", "atomic write returned 0 bytes")
                pos += n
            os.fsync(fd)
            os.close(fd)
            fd = None
            os.replace(str(tmp), str(safe))
        except Exception:
            if fd is not None:
                os.close(fd)
            try:
                tmp.unlink()
            except OSError:
                pass
            raise


def verify_pure_q_ast(source_text: str) -> Dict[str, int]:
    """Fail-closed pure-Z/Q AST verifier banning floats, ast.Div, pow/**, bare asserts, and dynamic escapes."""
    require_ok(type(source_text) is str and len(source_text) > 0, "BAD_AST_SOURCE", "source_text must be non-empty str")
    try:
        tree = ast.parse(source_text)
    except SyntaxError as exc:
        raise SopGapError("AST_SYNTAX_ERROR", f"Invalid Python syntax: {exc}") from exc

    nodes_checked = 0
    for node in ast.walk(tree):
        nodes_checked += 1
        require_ok(not isinstance(node, ast.Assert), "AST_BARE_ASSERT", "Bare assert forbidden")
        if isinstance(node, ast.Constant):
            require_ok(type(node.value) not in (float, complex), "AST_FLOAT_LITERAL", f"Float/complex literal {node.value!r}")
        if isinstance(node, ast.BinOp):
            require_ok(not isinstance(node.op, ast.Div), "AST_TRUE_DIV", "True division '/' forbidden in pure-Q core")
            require_ok(not isinstance(node.op, ast.Pow), "AST_POW_OP", "Power operator '**' forbidden in pure-Q core")
        if isinstance(node, ast.AugAssign):
            require_ok(not isinstance(node.op, (ast.Div, ast.Pow)), "AST_AUG_DIV_POW", "'/=' and '**=' forbidden")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".", 1)[0]
                require_ok(root_mod not in _DISALLOWED_AST_IMPORTS, "AST_DISALLOWED_IMPORT", f"Disallowed import {alias.name!r}")
        if isinstance(node, ast.ImportFrom):
            require_ok(node.level == 0, "AST_RELATIVE_IMPORT", "Relative imports forbidden")
            root_mod = str(node.module).split(".", 1)[0]
            require_ok(root_mod not in _DISALLOWED_AST_IMPORTS, "AST_DISALLOWED_IMPORT", f"Disallowed import-from {node.module!r}")
        if isinstance(node, ast.Name):
            require_ok(node.id != "__builtins__", "AST_DISALLOWED_ATTR", "__builtins__ forbidden")
        if isinstance(node, ast.Attribute):
            require_ok(node.attr not in _DISALLOWED_AST_ATTRS, "AST_DISALLOWED_ATTR", f"Forbidden attribute {node.attr!r}")
            if isinstance(node.value, ast.Name):
                require_ok(
                    not (node.value.id == "sys" and node.attr == "modules"),
                    "AST_SYS_MODULES",
                    "sys.modules access forbidden",
                )
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                require_ok(node.func.id not in _DISALLOWED_AST_CALLS, "AST_DISALLOWED_CALL", f"Forbidden call {node.func.id!r}")
                if node.func.id == "Fraction":
                    require_ok(len(node.args) == 2 and len(node.keywords) == 0, "AST_FRACTION_CALL", "Fraction must take exactly 2 positional args")
                    for arg in node.args:
                        if isinstance(arg, ast.Constant):
                            require_ok(type(arg.value) is int, "AST_FRACTION_ARG", "Fraction literal arg must be int")
            if isinstance(node.func, ast.Attribute):
                require_ok(node.func.attr not in _DISALLOWED_AST_CALLS, "AST_DISALLOWED_CALL", f"Forbidden method {node.func.attr!r}")
    return {"ast_nodes_checked": nodes_checked, "violations": 0}


def validate_public_text_hygiene(text: str, label: str) -> None:
    """Fail-closed public-output scrubber rejecting host paths, private orgs, secrets, handles, model/CLI tags, and energy claims."""
    require_ok(type(text) is str, "BAD_TEXT_TYPE", f"{label} must be str")
    norm = "".join(
        ch for ch in unicodedata.normalize("NFKD", unicodedata.normalize("NFKC", text))
        if unicodedata.category(ch) not in ("Cf", "Mn")
    )
    require_ok(not any(tok in norm for tok in _FORBIDDEN_HOST_TOKENS), "PRIVACY_VIOLATION", f"{label} contains host/private path")
    require_ok(_FORBIDDEN_PRIVATE_ORGS_RE.search(norm) is None, "PRIVACY_VIOLATION", f"{label} mentions private org/repo")
    require_ok(_SECRET_RE.search(norm) is None, "PRIVACY_VIOLATION", f"{label} contains secret pattern")
    require_ok(_FORBIDDEN_HANDLE_RE.search(norm) is None, "PUBLIC_HYGIENE_VIOLATION", f"{label} contains @ handle")
    require_ok(_FORBIDDEN_MODEL_CLI_RE.search(norm) is None, "PROVENANCE_LEAK", f"{label} leaks external model/CLI identifier")
    require_ok(_FORBIDDEN_ENERGY_VALUE_RE.search(norm) is None, "FORBIDDEN_ENERGY_CLAIM", f"{label} contains energy/wattage claim")


def validate_public_json_tree(root: Any, max_depth: int = MAX_JSON_DEPTH) -> None:
    """Iterative depth-capped JSON tree validator enforcing zero floats and strict public-output hygiene."""
    depth_cap = check_nonneg_int(max_depth, "max_depth")
    stack: List[Tuple[Any, int]] = [(root, 0)]
    while stack:
        node, depth = stack.pop()
        require_ok(depth <= depth_cap, "JSON_DEPTH", "JSON nesting exceeds depth cap")
        t = type(node)
        if t is float:
            raise SopGapError("FLOAT_FORBIDDEN", "Float forbidden in SOP-GAP report")
        if t is dict:
            for k, v in node.items():
                require_ok(type(k) is str, "BAD_KEY", "Dict key must be str")
                validate_public_text_hygiene(k, f"key:{k}")
                stack.append((v, depth + 1))
        elif t is list:
            for item in node:
                stack.append((item, depth + 1))
        elif t is str:
            validate_public_text_hygiene(node, "value")
        elif t in (int, bool) or node is None:
            continue
        else:
            raise SopGapError("BAD_JSON_TYPE", f"Unsupported JSON type {t.__name__}")


def _extract_audit_log_rows(audit_log_text: str) -> List[str]:
    rows: List[str] = []
    for line in audit_log_text.splitlines():
        s = line.strip()
        if s.startswith("|") and "AUDIT-" in s:
            rows.append(s)
    return rows


def collect_audit_corpus(verification_dir: Path) -> Dict[str, Any]:
    """Read-only scan of verification/AUDIT_LOG.md and verification/reports/AUDIT-*.md with raw-byte SHA-256 binding."""
    safe_ver_dir = _check_safe_path(verification_dir, "verification_dir")
    require_ok(safe_ver_dir.is_dir(), "MISSING_VERIFICATION_DIR", "verification directory missing")
    audit_log_path = safe_ver_dir.joinpath("AUDIT_LOG.md")
    reports_dir = safe_ver_dir.joinpath("reports")
    require_ok(audit_log_path.is_file(), "MISSING_AUDIT_LOG", "verification/AUDIT_LOG.md missing")
    require_ok(reports_dir.is_dir(), "MISSING_REPORTS_DIR", "verification/reports directory missing")

    log_bytes = _read_bytes_safe(audit_log_path, "AUDIT_LOG.md")
    log_sha = hashlib.sha256(log_bytes).hexdigest()
    log_text = log_bytes.decode("utf-8", errors="replace")

    report_files = sorted(reports_dir.glob("AUDIT-*.md"))

    manifest_entries: List[List[Any]] = [["AUDIT_LOG.md", len(log_bytes), log_sha]]
    reports: List[Dict[str, Any]] = []
    for rpath in report_files:
        if rpath.is_symlink():
            continue
        raw = _read_bytes_safe(rpath, rpath.name)
        rsha = hashlib.sha256(raw).hexdigest()
        manifest_entries.append([rpath.name, len(raw), rsha])
        rtext = raw.decode("utf-8", errors="replace")
        is_blocker = _BLOCKER_VERDICT_RE.search(rtext) is not None
        reports.append({
            "sha256": rsha,
            "bytes": len(raw),
            "is_blocker": is_blocker,
            "text": rtext,
        })

    require_ok(len(reports) >= 1, "EMPTY_REPORTS_CORPUS", "No regular AUDIT-*.md files found")
    corpus_manifest_sha = hashlib.sha256(canonical_json_bytes(manifest_entries)).hexdigest()
    return {
        "audit_log_sha256": log_sha,
        "audit_log_bytes": len(log_bytes),
        "audit_log_rows": _extract_audit_log_rows(log_text),
        "reports": reports,
        "corpus_manifest_sha256": corpus_manifest_sha,
    }


def build_sop_gap_report(
    corpus: Dict[str, Any],
    *,
    built_utc: Optional[str] = None,
) -> Dict[str, Any]:
    """Compute deterministic pure-Fraction SOP-GAP recurrence matrix, checklists, and skill specs."""
    require_ok(type(corpus) is dict, "BAD_CORPUS", "corpus must be dict")
    reports = corpus.get("reports")
    log_rows = corpus.get("audit_log_rows")
    manifest_sha = corpus.get("corpus_manifest_sha256")
    require_ok(type(reports) is list and len(reports) >= 1, "EMPTY_REPORTS_CORPUS", "reports must be non-empty list")
    require_ok(type(log_rows) is list, "BAD_AUDIT_LOG_ROWS", "audit_log_rows must be list")

    total_reports = len(reports)
    blocker_reports = [r for r in reports if r.get("is_blocker") is True]
    total_blockers = len(blocker_reports)
    total_log_rows = len(log_rows)
    blocker_rate_q = Fraction(total_blockers, total_reports)

    matrix: List[Dict[str, Any]] = []
    checklists: List[Dict[str, Any]] = []
    skill_specs: List[Dict[str, Any]] = []

    for spec in SOP_GAP_CLUSTERS:
        pat = spec["pattern"]
        rep_hits = sum(1 for r in reports if pat.search(str(r.get("text", ""))) is not None)
        blk_hits = sum(1 for r in blocker_reports if pat.search(str(r.get("text", ""))) is not None)
        log_hits = sum(1 for row in log_rows if pat.search(str(row)) is not None)

        corp_q = Fraction(rep_hits, total_reports)
        blk_q = Fraction(blk_hits, total_blockers) if total_blockers > 0 else Fraction(0, 1)
        log_q = Fraction(log_hits, total_log_rows) if total_log_rows > 0 else Fraction(0, 1)
        prio_q = Fraction(3, 5) * blk_q + Fraction(2, 5) * corp_q + _SEVERITY_BONUS[spec["severity"]]

        promote = rep_hits >= 10 or blk_q >= Fraction(1, 10)
        promo_status = "PROMOTE_TO_SKILL" if promote else "CHECKLIST_ONLY"

        matrix.append({
            "cluster_id": spec["cluster_id"],
            "slug": spec["slug"],
            "title": spec["title"],
            "severity": spec["severity"],
            "total_reports_hit": rep_hits,
            "corpus_prevalence_q": frac_str(corp_q),
            "corpus_prevalence_pct": fmt_pct_hundredths(corp_q),
            "blocker_reports_hit": blk_hits,
            "blocker_prevalence_q": frac_str(blk_q),
            "blocker_prevalence_pct": fmt_pct_hundredths(blk_q),
            "audit_log_rows_hit": log_hits,
            "audit_log_prevalence_q": frac_str(log_q),
            "priority_score_q": frac_str(prio_q),
            "promotion_status": promo_status,
            "candidate_skill_id": spec["candidate_skill_id"],
        })
        checklists.append({
            "cluster_id": spec["cluster_id"],
            "title": spec["title"],
            "severity": spec["severity"],
            "priority_score_q": frac_str(prio_q),
            "gates": list(spec["checklist"]),
        })
        if promote:
            skill_specs.append({
                "skill_id": spec["candidate_skill_id"],
                "source_cluster_id": spec["cluster_id"],
                "title": spec["title"],
                "severity": spec["severity"],
                "trigger_condition": spec["skill_trigger"],
                "priority_score_q": frac_str(prio_q),
                "mandatory_checks": list(spec["checklist"]),
            })

    matrix.sort(key=lambda row: (-parse_rational_str(row["priority_score_q"]), row["cluster_id"]))
    checklists.sort(key=lambda row: (-parse_rational_str(row["priority_score_q"]), row["cluster_id"]))
    skill_specs.sort(key=lambda row: (-parse_rational_str(row["priority_score_q"]), row["skill_id"]))

    payload: Dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "telemetry_scope_policy": TELEMETRY_SCOPE_POLICY,
        "built_utc": built_utc if built_utc is not None else time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "corpus_summary": {
            "total_reports_scanned": total_reports,
            "blocker_or_friction_reports": total_blockers,
            "blocker_report_share_q": frac_str(blocker_rate_q),
            "blocker_report_share_pct": fmt_pct_hundredths(blocker_rate_q),
            "audit_log_rows_scanned": total_log_rows,
            "clusters_evaluated": len(matrix),
            "skills_promoted": len(skill_specs),
        },
        "corpus_manifest_sha256": manifest_sha,
        "recurrence_matrix": matrix,
        "pre_audit_hardening_checklist": checklists,
        "candidate_skill_specs": skill_specs,
    }
    p_sha = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    report = dict(payload)
    report["payload_sha256"] = p_sha
    report["report_sha256"] = hashlib.sha256(canonical_json_bytes(report)).hexdigest()
    validate_sop_gap_report(report)
    return report


def validate_sop_gap_report(report: Any) -> None:
    """Fail-closed schema, pure-Q rational, public-hygiene, and cryptographic SHA-256 verification."""
    validate_public_json_tree(report)
    require_ok(type(report) is dict, "BAD_REPORT_ROOT", "Report root must be dict")
    require_ok(set(report.keys()) == _REQUIRED_REPORT_KEYS, "BAD_REPORT_KEYS", "Report top-level key mismatch")
    require_ok(report["schema_version"] == SCHEMA_VERSION, "BAD_SCHEMA", "Schema version mismatch")
    require_ok(report["telemetry_scope_policy"] == TELEMETRY_SCOPE_POLICY, "BAD_SCOPE_POLICY", "Invalid telemetry scope policy")
    require_ok(is_hex64(report["corpus_manifest_sha256"]), "BAD_MANIFEST_SHA", "corpus_manifest_sha256 must be 64-hex")

    summary = report["corpus_summary"]
    require_ok(type(summary) is dict, "BAD_SUMMARY", "corpus_summary must be dict")
    total_r = check_nonneg_int(summary.get("total_reports_scanned"), "total_reports_scanned")
    require_ok(total_r >= 1, "EMPTY_REPORTS_CORPUS", "total_reports_scanned must be >= 1")
    blk_r = check_nonneg_int(summary.get("blocker_or_friction_reports"), "blocker_or_friction_reports")
    require_ok(blk_r <= total_r, "BAD_BLOCKER_COUNT", "blocker_or_friction_reports > total_reports_scanned")
    require_ok(
        parse_rational_str(summary.get("blocker_report_share_q")) == Fraction(blk_r, total_r),
        "BAD_BLOCKER_SHARE",
        "blocker_report_share_q mismatch",
    )

    matrix = report["recurrence_matrix"]
    require_ok(type(matrix) is list and len(matrix) == len(SOP_GAP_CLUSTERS), "BAD_MATRIX", "recurrence_matrix length mismatch")
    prev_key: Optional[Tuple[Fraction, str]] = None
    for row in matrix:
        require_ok(type(row) is dict and set(row.keys()) == _REQUIRED_CLUSTER_KEYS, "BAD_CLUSTER_ROW", "Cluster row key mismatch")
        rep_h = check_nonneg_int(row["total_reports_hit"], "total_reports_hit")
        blk_h = check_nonneg_int(row["blocker_reports_hit"], "blocker_reports_hit")
        check_nonneg_int(row["audit_log_rows_hit"], "audit_log_rows_hit")
        require_ok(
            parse_rational_str(row["corpus_prevalence_q"]) == Fraction(rep_h, total_r),
            "BAD_CORPUS_PREVALENCE",
            "corpus_prevalence_q mismatch",
        )
        expected_blk_q = Fraction(blk_h, blk_r) if blk_r > 0 else Fraction(0, 1)
        require_ok(
            parse_rational_str(row["blocker_prevalence_q"]) == expected_blk_q,
            "BAD_BLOCKER_PREVALENCE",
            "blocker_prevalence_q mismatch",
        )
        parse_rational_str(row["audit_log_prevalence_q"])
        prio = parse_rational_str(row["priority_score_q"])
        require_ok(row["promotion_status"] in ("PROMOTE_TO_SKILL", "CHECKLIST_ONLY"), "BAD_PROMO_STATUS", "Invalid promotion_status")
        cur_key = (prio, row["cluster_id"])
        if prev_key is not None:
            require_ok(
                cur_key[0] < prev_key[0] or (cur_key[0] == prev_key[0] and cur_key[1] > prev_key[1]),
                "UNSORTED_MATRIX",
                "recurrence_matrix must be sorted descending by priority_score_q",
            )
        prev_key = cur_key

    payload = {k: report[k] for k in report if k not in ("payload_sha256", "report_sha256")}
    exp_p = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    got_p = report["payload_sha256"]
    require_ok(type(got_p) is str and hmac.compare_digest(got_p, exp_p), "PAYLOAD_SHA_MISMATCH", "payload_sha256 mismatch")

    body = dict(payload)
    body["payload_sha256"] = exp_p
    exp_r = hashlib.sha256(canonical_json_bytes(body)).hexdigest()
    got_r = report["report_sha256"]
    require_ok(type(got_r) is str and hmac.compare_digest(got_r, exp_r), "REPORT_SHA_MISMATCH", "report_sha256 mismatch")


def render_report_markdown(report: Dict[str, Any]) -> str:
    """Render concise public-clean REPORT_S158_SOP_GAP_CURATOR.md (zero leaks, zero model/CLI names)."""
    validate_sop_gap_report(report)
    cs = report["corpus_summary"]
    lines: List[str] = [
        "# Operational Knowledge-Factory SOP-GAP Recurrence Matrix & Pre-Audit Skill Curator",
        "",
        f"- **Schema Version:** `{report['schema_version']}`",
        f"- **Built (UTC):** `{report['built_utc']}`",
        f"- **Corpus Manifest SHA-256 (On-Disk Raw-Byte Binding):** `{report['corpus_manifest_sha256']}`",
        f"- **Payload SHA-256:** `{report['payload_sha256']}`",
        f"- **Report SHA-256:** `{report['report_sha256']}`",
        f"- **Audit Corpus Scanned:** `{cs['total_reports_scanned']}` verification reports (`{cs['blocker_or_friction_reports']}` containing blocker/friction signals, `{cs['blocker_report_share_pct']}` = `{cs['blocker_report_share_q']}`) + `{cs['audit_log_rows_scanned']}` `AUDIT_LOG.md` entries.",
        f"- **Promoted Candidate Skills:** `{cs['skills_promoted']}` / `{cs['clusters_evaluated']}` clusters.",
        "",
        "---",
        "",
        "## 1. Pure-Q Ranked Audit-Friction Recurrence Matrix",
        "",
        "| Rank | Cluster ID | Severity | Reports Hit (`Q` / `%`) | Blocker Reports (`Q` / `%`) | Log Rows | Priority (`Q`) | Status | Candidate Skill |",
        "|---:|---|---|---:|---:|---:|---:|---|---|",
    ]
    for idx, row in enumerate(report["recurrence_matrix"], start=1):
        lines.append(
            f"| `{idx}` | `{row['cluster_id']}` ({row['title']}) | `{row['severity']}` | "
            f"`{row['total_reports_hit']}` (`{row['corpus_prevalence_q']}`, `{row['corpus_prevalence_pct']}`) | "
            f"`{row['blocker_reports_hit']}` (`{row['blocker_prevalence_q']}`, `{row['blocker_prevalence_pct']}`) | "
            f"`{row['audit_log_rows_hit']}` | `{row['priority_score_q']}` | `{row['promotion_status']}` | `{row['candidate_skill_id']}` |"
        )

    lines.extend(["", "---", "", "## 2. Falsifiable Pre-Audit Hardening Checklists", ""])
    for item in report["pre_audit_hardening_checklist"]:
        lines.append(f"### {item['cluster_id']} — {item['title']} (`{item['severity']}`, Priority `{item['priority_score_q']}`)")
        for gate in item["gates"]:
            lines.append(f"- [ ] {gate}")
        lines.append("")

    lines.extend(["---", "", "## 3. Candidate Reusable Skill Specifications", ""])
    for sk in report["candidate_skill_specs"]:
        lines.append(f"### `{sk['skill_id']}` (Source: `{sk['source_cluster_id']}`, Priority `{sk['priority_score_q']}`)")
        lines.append(f"- **Trigger:** {sk['trigger_condition']}")
        for chk in sk["mandatory_checks"]:
            lines.append(f"- **Mandatory Gate:** {chk}")
        lines.append("")

    md = "\n".join(lines) + "\n"
    validate_public_text_hygiene(md, "rendered_markdown")
    return md


def check_report_file(report_path: Path, verification_dir: Optional[Path] = None) -> Dict[str, Any]:
    """Fail-closed raw-byte canonical check of s158_sop_gap_report.json (+ optional live corpus binding)."""
    raw_bytes = _read_bytes_safe(report_path, "report_json")
    data = loads_strict_canonical_json_bytes(raw_bytes)
    validate_sop_gap_report(data)
    expected_bytes = canonical_json_bytes(data)
    require_ok(raw_bytes == expected_bytes, "RAW_JSON_NOT_CANONICAL", "Report JSON bytes are not canonical")
    if verification_dir is not None:
        corpus = collect_audit_corpus(verification_dir)
        live = build_sop_gap_report(corpus, built_utc=data["built_utc"])
        require_ok(
            hmac.compare_digest(data["report_sha256"], live["report_sha256"]),
            "LIVE_RECOMPUTE_MISMATCH",
            "On-disk report does not match live audit corpus recomputation",
        )
    return {
        "verified": True,
        "schema_version": data["schema_version"],
        "corpus_manifest_sha256": data["corpus_manifest_sha256"],
        "payload_sha256": data["payload_sha256"],
        "report_sha256": data["report_sha256"],
        "file_sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "total_reports_scanned": data["corpus_summary"]["total_reports_scanned"],
        "skills_promoted": data["corpus_summary"]["skills_promoted"],
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    default_exp = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description="Aletheia Pure-Q Operational SOP-GAP & Skill Curator")
    parser.add_argument("--build", action="store_true", help="Scan verification corpus and write JSON + MD reports")
    parser.add_argument("--check", type=Path, default=None, help="Fail-closed verify canonical report JSON on disk")
    parser.add_argument("--verify-live", action="store_true", help="With --check, also recompute against live verification dir")
    parser.add_argument("--verify-ast", action="store_true", help="Run built-in pure-Q AST check on this module")
    parser.add_argument("--verification-dir", type=Path, default=default_exp.joinpath("verification"))
    parser.add_argument(
        "--out-json",
        type=Path,
        default=default_exp.joinpath("track-s158-sop-gap-curator", "s158_sop_gap_report.json"),
    )
    parser.add_argument(
        "--out-md",
        type=Path,
        default=default_exp.joinpath("track-s158-sop-gap-curator", "REPORT_S158_SOP_GAP_CURATOR.md"),
    )
    parser.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output")
    args = parser.parse_args(argv)

    try:
        require_ok(
            args.build or args.check is not None or args.verify_ast,
            "NO_ACTION_SPECIFIED",
            "Specify one of --build, --check <path>, or --verify-ast",
        )
        if args.verify_ast:
            self_bytes = _read_bytes_safe(Path(__file__).resolve(), "self_source")
            result = verify_pure_q_ast(self_bytes.decode("utf-8"))
        elif args.build:
            self_bytes = _read_bytes_safe(Path(__file__).resolve(), "self_source")
            ast_res = verify_pure_q_ast(self_bytes.decode("utf-8"))
            corpus = collect_audit_corpus(args.verification_dir)
            report = build_sop_gap_report(corpus)
            md_text = render_report_markdown(report)
            safe_out_json = _check_safe_path(args.out_json, "out_json")
            safe_out_md = _check_safe_path(args.out_md, "out_md")
            safe_out_json.parent.mkdir(parents=True, exist_ok=True)
            safe_out_md.parent.mkdir(parents=True, exist_ok=True)
            _atomic_write_bytes_safe(safe_out_json, canonical_json_bytes(report))
            _atomic_write_bytes_safe(safe_out_md, md_text.encode("utf-8"))
            result = check_report_file(safe_out_json, verification_dir=args.verification_dir)
            result["ast_nodes_checked"] = ast_res["ast_nodes_checked"]
        else:
            vdir = args.verification_dir if args.verify_live else None
            result = check_report_file(args.check, verification_dir=vdir)
    except SopGapError as exc:
        sys.stderr.write(f"ERROR: {exc}\n")
        return 2

    sys.stdout.write(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
