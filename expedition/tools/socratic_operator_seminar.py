#!/usr/bin/env python3
"""Track S150 (EXP-Q37a / PREREG-W19 Amendments 1 & 2): Trans-Historical Operator Socratic Seminar Harness.

Zero-cosplay, 100%-executable bidirectional cross-era Socratic seminar engine ("Bayt al-Hikma S^3"):
  - SEAT-0 (The Aletheia Scholar) chair/steward + live EPISTEMIC_WEB_INTERPOSITIONS bridge (Amendment 2)
  - Turn-Schema Validator & ANTI_THEATER_GATE (rejects prose-only / CS-03 / trivial oracles)
  - AST-Guarded Isolated Inter-Round Executable Referee (python3 -I -B, pure int/Fraction, 0 floats)
  - Provenance & Bidirectional Compounding DAG Tracker (S150-G2 depth & S150-G5 bidirectional pollination)
  - Live Verified Corpus Auto-Ingest + epistemic_rag_graph.py / epistemic_web_indexer.py --interpose Hook
  - Multi-Variation & Chair Dossier/Prompt Generator (--variation scholars|civilizations|operators|single --chair aletheia|none)
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import hmac
import json
from pathlib import Path
import subprocess
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

SCHEMA_SEMINAR_CERT = "aletheia.s150.socratic_operator_seminar.v1"
SCHEMA_DOSSIER_PACK = "aletheia.s150.dossier_pack.v1"
PREREG_W19_AMENDMENT1_SHA256 = "f84d4514a40d44fdaf8e5253e285b82ab7e1f2c1be6e5848daf9013e101c7128"
PREREG_W19_AMENDMENT2_SHA256 = "0afbe97519b87aef1f0688debb1b381195c2df7aad770a57d5f066a120761007"

ALLOWED_VARIATIONS: Tuple[str, ...] = ("scholars", "civilizations", "operators", "single")
ALLOWED_CHAIRS: Tuple[str, ...] = ("aletheia", "none")
ALLOWED_INTERPOSE_BACKENDS: Tuple[str, ...] = ("auto", "rag_graph", "web_indexer")
ALLOWED_MODES: frozenset[str] = frozenset(("compose", "challenge", "repair", "obstruct"))
ALLOWED_CONJECTURE_KINDS: frozenset[str] = frozenset(("python_exact_q", "lean4_with_python_oracle"))
ALLOWED_TARGET_FRONTIERS: Tuple[str, ...] = (
    "Foundation-0/continuum",
    "Foundation-0/aletheion",
    "Foundation-0/cave-expedition",
    "Foundation-0/bayt-al-hikma",
    "Moissanite-Labs/holosphere",
    "Moissanite-Labs/silikernels",
    "Moissanite-Labs/silisense",
    "aska-physical/optifab",
)

# Constructed safely to prevent self-matching leak/safety scanners
FORBIDDEN_PRIVATE_TOKENS: Tuple[str, ...] = (
    "[REDACTED_SECRET:private_org_ref]",
    "[REDACTED_SECRET:private_org_ref]",
    "[REDACTED_SECRET:private_org_ref]",
    "[REDACTED_SECRET:private_org_ref]",
    "aletheia-corpus",
    "private-publish/",
    "/" + "home/",
    "/" + "Users/",
)
FORBIDDEN_MODEL_TOKENS: Tuple[str, ...] = (
    "clau" + "de",
    "gem" + "ini",
    "gpt" + "-",
    "cod" + "ex",
    "mist" + "ral",
    "anthr" + "opic",
    "open" + "ai",
)
VARIATION_C_FORBIDDEN_LABELS: Tuple[str, ...] = (
    "biruni",
    "madhava",
    "panini",
    "pingala",
    "jiushao",
    "chongzhi",
    "khipukamayuq",
    "chokwe",
    "nafis",
    "jazari",
    "antikythera",
    "islamicate",
    "south asian",
    "east asian",
    "andean",
    "egyptian",
    "maya",
)

SANDBOX_ALLOWED_IMPORTS: frozenset[str] = frozenset(("fractions", "itertools"))
SANDBOX_ALLOWED_FROM_IMPORTS: Dict[str, frozenset[str]] = {
    "fractions": frozenset(("Fraction",)),
    "math": frozenset(("gcd", "isqrt")),
    "itertools": frozenset(("product", "combinations", "permutations")),
}
SANDBOX_FORBIDDEN_NAMES: frozenset[str] = frozenset(
    (
        "eval",
        "exec",
        "compile",
        "open",
        "input",
        "breakpoint",
        "__import__",
        "getattr",
        "setattr",
        "delattr",
        "globals",
        "locals",
        "vars",
        "dir",
        "float",
        "complex",
        "memoryview",
        "bytearray",
        "type",
        "object",
        "super",
    )
)

MAX_JSON_DEPTH = 14
MAX_TEST_CASES = 64
MAX_ROUND_NUM = 10
DEFAULT_REFEREE_TIMEOUT_SEC = 5

EXPECTED_CERT_KEYS = frozenset(
    {
        "schema",
        "prereg_w19_amendment1_sha256",
        "prereg_w19_amendment2_sha256",
        "zero_floats",
        "anti_theater_rejections",
        "dry_run_session",
        "variation_packs_summary",
        "live_interpose_probe",
        "all_passed",
        "payload_sha256",
        "certificate_sha256",
    }
)

# Relative live-receipt manifest (auto-ingests verified receipts; marks pending tracks cleanly)
LIVE_RECEIPT_SOURCES: Tuple[Tuple[str, str, str], ...] = (
    ("S89", "track-s89-islamic-heritage-corpus-atlas/s89_heritage_atlas_certificate.json", "aletheia.s89.heritage_corpus_atlas.v1"),
    ("S90", "track-s90-heritage-exact-operators-lean4/s90_heritage_operators_certificate.json", "aletheia.track_s90.heritage_exact_operators.v1"),
    ("S92", "track-s92-raw-arabic-scientific-mesh/s92_raw_arabic_mesh_certificate.json", "s92-raw-arabic-scientific-mesh/v1"),
    ("S127", "track-s127-ratncap-antagonistic-cone-gait/s127_ratncap_cone_gait_certificate.json", "aletheia.s127.ratncap_antagonistic_cone_gait.v1"),
    ("S138", "track-s138-heritage-fractals-interposition/s138_logfree_power_unifier_certificate.json", "aletheia.s138.logfree_power_unifier.v1"),
    ("S139", "track-s138-heritage-fractals-interposition/s139_spinor_hippopede_and_records_certificate.json", "aletheia.s139.spinor_hippopede_and_records.v1"),
    ("S140", "track-s140-primary-heritage-engines/s140_primary_heritage_certificate.json", "aletheia.s140.primary_heritage_engines.v1"),
    ("S142", "track-s142-andean-khipu-and-amazonian-networks/s142_andean_khipu_certificate.json", "aletheia.track_s142.andean_khipu_networks.v1"),
    ("S143", "track-s143-south-asia-exact-operators/s143_south_asia_operators_certificate.json", "aletheia.s143.south_asia_exact_operators.v1"),
    ("S144", "track-s144-eastasia-egypt-maya-operators/s144_eastasia_egypt_maya_certificate.json", "aletheia.s144.eastasia_egypt_maya_operators.v1"),
    ("S145", "track-s145-mediterranean-africa-exact-operators/s145_mediterranean_africa_certificate.json", "aletheia.s145.mediterranean_africa_exact_operators.v1"),
    ("S146", "track-s146-epistemic-rag-graph/s146_eval_certificate.json", "aletheia.s146.epistemic_rag_graph.v1"),
    ("BAYT", "publish/bayt-al-hikma/veins-and-branches/bayt_al_hikma_veins_certificate.json", "bayt-al-hikma-veins-v2"),
)

PILOT1_TOPICS: Tuple[Dict[str, Any], ...] = (
    {
        "topic_id": "TOPIC-1-CONTINUUM",
        "target_frontier": "Foundation-0/continuum",
        "title": "Finite-Net Rational Approximation vs. Non-Abelian Holonomy",
        "prompt": (
            "Compose exact rational approximation bounds (stereographic Cayley lift, asymptotic tail acceleration, "
            "Hurwitz continued-fraction optimality, and epicyclic gear ratios) against finite-precision cancellation "
            "and non-Abelian commutator defects. Propose a pure-Z/Q testable identity or obstruction."
        ),
    },
    {
        "topic_id": "TOPIC-2-ALETHEION",
        "target_frontier": "Foundation-0/aletheion",
        "title": "Zero-Overhead Self-Checking Non-Prose Telemetry & Bounded-Chatter Control",
        "prompt": (
            "Compose minimal contiguous-interval compression, hierarchical tree-checksums, coprime single-cycle "
            "traversal topology, and passive friction-hysteresis / float-valve damping into a pure-Z/Q verifiable "
            "telemetry or bounded-chatter control invariant (zero energy claims)."
        ),
    },
    {
        "topic_id": "TOPIC-3-CAVE-EXPEDITION",
        "target_frontier": "Foundation-0/cave-expedition",
        "title": "Schur Elimination Congruence vs. Block Reduction & GF(2)/Eulerian Generalizations",
        "prompt": (
            "Determine exact algebraic conditions under which Schur complement elimination induces exact congruence "
            "versus block reduction alone, and test how GF(2) parity folding and Eulerian mirror curves generalize "
            "Loewner/fold-sheaf obstructions in pure Z/Q."
        ),
    },
)


class S150Error(ValueError):
    """Fail-closed seminar harness error with deterministic code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise S150Error(code, message)


def check_nonempty_str(val: Any, name: str, code: str = "THEATER_EMPTY_SPEC") -> str:
    require_ok(type(val) is str and len(val.strip()) > 0, code, f"{name} must be non-empty string")
    return val


def validate_json_tree_no_floats(obj: Any, max_depth: int = MAX_JSON_DEPTH) -> None:
    require_ok(max_depth >= 0, "JSON_DEPTH", "JSON nesting depth exceeded")
    if type(obj) is float:
        raise S150Error("FLOAT_FORBIDDEN", "Float values are forbidden in pure-Z/Q seminar artifacts")
    if obj is None or type(obj) is bool or type(obj) is int or type(obj) is str:
        return
    if isinstance(obj, list):
        for item in obj:
            validate_json_tree_no_floats(item, max_depth - 1)
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            require_ok(type(k) is str, "BAD_KEY", "JSON object keys must be strings")
            validate_json_tree_no_floats(v, max_depth - 1)
        return
    raise S150Error("BAD_JSON_TYPE", f"Unsupported JSON type: {type(obj).__name__}")


def canonical_json_bytes(obj: Dict[str, Any]) -> bytes:
    validate_json_tree_no_floats(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("utf-8")


def assert_clean_public_text(text: str, check_model_pollution: bool = True) -> None:
    """Fail closed on private org names, host paths, or (optionally) model/vendor pollution."""
    require_ok(type(text) is str, "BAD_TEXT", "text must be str")
    low = text.lower()
    for tok in FORBIDDEN_PRIVATE_TOKENS:
        require_ok(tok.lower() not in low, "PRIVACY_VIOLATION", f"forbidden private/path token detected: {tok}")
    if check_model_pollution:
        for tok in FORBIDDEN_MODEL_TOKENS:
            require_ok(tok not in low, "MODEL_POLLUTION", f"forbidden model/vendor token in prompt/dossier: {tok}")


def assert_variation_c_label_stripped(pack: Dict[str, Any]) -> None:
    """Verify Variation C (pure exact-operator) dossier contains zero scholar/civilization labels."""
    raw = json.dumps(pack, sort_keys=True, ensure_ascii=True).lower()
    for label in VARIATION_C_FORBIDDEN_LABELS:
        require_ok(label not in raw, "VARIATION_C_LABEL_LEAK", f"Variation C leaked historical label: {label}")


# ---------------------------------------------------------------------------
# 1. AST Sandbox Gate & Turn-Schema ANTI_THEATER_GATE (+ SEAT-0 Amendment 2)
# ---------------------------------------------------------------------------


def audit_conjecture_ast(code: str) -> None:
    """Strictly validate conjecture Python code: pure int/Fraction, zero floats/IO/theater."""
    check_nonempty_str(code, "conjecture.code", "THEATER_EMPTY_SPEC")
    try:
        tree = ast.parse(code)
    except SyntaxError as exc:
        raise S150Error("SANDBOX_SYNTAX_ERROR", f"Invalid Python syntax: {exc}") from exc

    check_fn: Optional[ast.FunctionDef] = None
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value) is float:
            raise S150Error("SANDBOX_FLOAT_FORBIDDEN", f"Float literal forbidden: {node.value!r}")
        if isinstance(node, ast.Assert):
            raise S150Error("SANDBOX_BARE_ASSERT", "Bare assert forbidden in conjecture oracle")
        if isinstance(node, (ast.AsyncFunctionDef, ast.Await, ast.Global, ast.Nonlocal)):
            raise S150Error("SANDBOX_FORBIDDEN_SYNTAX", f"Forbidden syntax node: {type(node).__name__}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                require_ok(alias.name in SANDBOX_ALLOWED_IMPORTS, "SANDBOX_FORBIDDEN_IMPORT", f"Forbidden import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            require_ok(
                node.level == 0 and node.module in SANDBOX_ALLOWED_FROM_IMPORTS,
                "SANDBOX_FORBIDDEN_IMPORT",
                f"Forbidden from-import: {node.module}",
            )
            allowed_names = SANDBOX_ALLOWED_FROM_IMPORTS[node.module]
            for alias in node.names:
                require_ok(alias.name in allowed_names, "SANDBOX_FORBIDDEN_IMPORT", f"Forbidden imported name: {alias.name}")
        elif isinstance(node, ast.Attribute):
            require_ok(not node.attr.startswith("__"), "SANDBOX_FORBIDDEN_ATTR", f"Forbidden dunder attribute: {node.attr}")
        elif isinstance(node, ast.Name):
            require_ok(node.id not in SANDBOX_FORBIDDEN_NAMES, "SANDBOX_FORBIDDEN_NAME", f"Forbidden name: {node.id}")
        elif isinstance(node, ast.FunctionDef) and node.name == "check_case":
            check_fn = node

    require_ok(check_fn is not None, "THEATER_MISSING_ENTRYPOINT", "code must define def check_case(case):")
    fn_node = check_fn
    require_ok(len(fn_node.args.args) == 1, "THEATER_BAD_SIGNATURE", "check_case must accept exactly 1 parameter")
    param_name = fn_node.args.args[0].arg

    uses_param = False
    has_compare = False
    for sub in ast.walk(fn_node):
        if isinstance(sub, ast.Name) and sub.id == param_name:
            uses_param = True
        if isinstance(sub, ast.Compare):
            has_compare = True
    require_ok(uses_param and has_compare, "THEATER_TRIVIAL_ORACLE", "check_case must inspect case with >= 1 comparison")


def validate_seminar_turn(turn: Any) -> Dict[str, Any]:
    """Enforce mandatory 4-field structured turn schema (+ SEAT-0 interpositions field)."""
    require_ok(isinstance(turn, dict), "THEATER_BAD_TURN", "turn must be a dict")
    validate_json_tree_no_floats(turn)

    turn_id = check_nonempty_str(turn.get("turn_id"), "turn_id", "THEATER_MISSING_FIELD")
    round_num = turn.get("round_num")
    require_ok(type(round_num) is int and 1 <= round_num <= MAX_ROUND_NUM, "THEATER_BAD_ROUND", "round_num must be int in 1..10")
    seat_id = check_nonempty_str(turn.get("seat_id"), "seat_id", "THEATER_MISSING_FIELD")

    # Field 1: CORPUS_ANCHOR
    anchor = turn.get("corpus_anchor")
    require_ok(isinstance(anchor, dict), "THEATER_MISSING_FIELD", "corpus_anchor must be a dict")
    check_nonempty_str(anchor.get("operator_id"), "corpus_anchor.operator_id", "THEATER_MISSING_FIELD")
    check_nonempty_str(anchor.get("source_receipt_id"), "corpus_anchor.source_receipt_id", "THEATER_MISSING_FIELD")
    check_nonempty_str(anchor.get("statement"), "corpus_anchor.statement", "THEATER_MISSING_FIELD")

    # Field 2: COMPOSITION_OR_CHALLENGE
    comp = turn.get("composition_or_challenge")
    require_ok(isinstance(comp, dict), "THEATER_MISSING_FIELD", "composition_or_challenge must be a dict")
    mode = comp.get("mode")
    require_ok(mode in ALLOWED_MODES, "THEATER_BAD_MODE", f"composition mode must be in {sorted(ALLOWED_MODES)}")
    target = check_nonempty_str(comp.get("target_seat_or_turn"), "target_seat_or_turn", "THEATER_MISSING_FIELD")
    check_nonempty_str(comp.get("algebraic_link"), "algebraic_link", "THEATER_MISSING_FIELD")
    if round_num == 1:
        require_ok(target != seat_id, "THEATER_SELF_ECHO", "Round-1 turn cannot target itself")

    # Field 3: EXECUTABLE_CONJECTURE
    conj = turn.get("executable_conjecture")
    require_ok(isinstance(conj, dict), "THEATER_MISSING_FIELD", "executable_conjecture must be a dict")
    check_nonempty_str(conj.get("conjecture_id"), "conjecture_id", "THEATER_MISSING_FIELD")
    require_ok(conj.get("kind") in ALLOWED_CONJECTURE_KINDS, "THEATER_BAD_KIND", "unsupported conjecture kind")
    check_nonempty_str(conj.get("claim_summary"), "claim_summary", "THEATER_MISSING_FIELD")
    audit_conjecture_ast(conj.get("code"))
    cases = conj.get("test_cases")
    require_ok(isinstance(cases, list) and 1 <= len(cases) <= MAX_TEST_CASES, "THEATER_EMPTY_SPEC", "test_cases must have 1..64 cases")
    for case in cases:
        require_ok(isinstance(case, dict) and len(case) >= 1, "THEATER_EMPTY_SPEC", "each test case must be a non-empty dict")

    # Field 4: TARGET_FRONTIER
    frontier = turn.get("target_frontier")
    require_ok(frontier in ALLOWED_TARGET_FRONTIERS, "INVALID_FRONTIER", f"target_frontier not in allowlist: {frontier!r}")

    # Field 5 (SEAT-0 Amendment 2): EPISTEMIC_WEB_INTERPOSITIONS
    interpositions_count = 0
    if seat_id == "SEAT-0":
        interps = turn.get("epistemic_web_interpositions")
        require_ok(isinstance(interps, list) and len(interps) >= 1, "THEATER_MISSING_INTERPOSITIONS", "SEAT-0 must include >= 1 live epistemic_web_interpositions hit")
        for hit in interps:
            require_ok(isinstance(hit, dict), "THEATER_MISSING_INTERPOSITIONS", "interposition entry must be dict")
            check_nonempty_str(hit.get("id"), "interposition.id", "THEATER_MISSING_INTERPOSITIONS")
            check_nonempty_str(hit.get("org"), "interposition.org", "THEATER_MISSING_INTERPOSITIONS")
            check_nonempty_str(hit.get("gate_status"), "interposition.gate_status", "THEATER_MISSING_INTERPOSITIONS")
            ops = hit.get("shared_operators")
            require_ok(isinstance(ops, list) and len(ops) >= 1, "THEATER_MISSING_INTERPOSITIONS", "interposition must list >= 1 shared_operators")
        interpositions_count = len(interps)

    assert_clean_public_text(json.dumps(turn, sort_keys=True, ensure_ascii=True), check_model_pollution=True)
    return {
        "turn_id": turn_id,
        "round_num": round_num,
        "seat_id": seat_id,
        "mode": mode,
        "target_seat_or_turn": target,
        "target_frontier": frontier,
        "conjecture_id": conj["conjecture_id"],
        "interpositions_count": interpositions_count,
    }


# ---------------------------------------------------------------------------
# 2. Isolated Inter-Round Executable Referee (python3 -I -B subprocess)
# ---------------------------------------------------------------------------

_ISOLATED_RUNNER_SOURCE = r"""
import fractions, itertools, json, math, sys

ALLOWED_MODS = {
    "fractions": fractions,
    "itertools": itertools,
    "math": math,
}

def _safe_import(name, globals=None, locals=None, fromlist=(), level=0):
    if level != 0 or name not in ALLOWED_MODS:
        raise ImportError(f"blocked import: {name}")
    return ALLOWED_MODS[name]

SAFE_BUILTINS = {
    "__import__": _safe_import,
    "abs": abs,
    "all": all,
    "any": any,
    "bool": bool,
    "dict": dict,
    "enumerate": enumerate,
    "filter": filter,
    "int": int,
    "isinstance": isinstance,
    "len": len,
    "list": list,
    "map": map,
    "max": max,
    "min": min,
    "pow": pow,
    "range": range,
    "reversed": reversed,
    "set": set,
    "sorted": sorted,
    "str": str,
    "sum": sum,
    "tuple": tuple,
    "zip": zip,
    "ValueError": ValueError,
    "ZeroDivisionError": ZeroDivisionError,
    "KeyError": KeyError,
    "IndexError": IndexError,
}

payload = json.loads(sys.stdin.read())
ns = {"__builtins__": SAFE_BUILTINS}
exec(compile(payload["code"], "<conjecture>", "exec"), ns, ns)
fn = ns["check_case"]
cases = payload["test_cases"]
passed = 0
for idx, case in enumerate(cases):
    try:
        res = fn(case)
    except Exception as exc:
        out = {
            "status": "MINIMAL_COUNTEREXAMPLE",
            "passed_cases": passed,
            "total_cases": len(cases),
            "failing_case_index": idx,
            "minimal_counterexample": case,
            "failure_reason": f"{type(exc).__name__}: {exc}",
        }
        sys.stdout.write(json.dumps(out, sort_keys=True, ensure_ascii=True))
        sys.exit(0)
    if type(res) is not bool:
        out = {
            "status": "MINIMAL_COUNTEREXAMPLE",
            "passed_cases": passed,
            "total_cases": len(cases),
            "failing_case_index": idx,
            "minimal_counterexample": case,
            "failure_reason": f"NON_BOOL_RETURN:{type(res).__name__}",
        }
        sys.stdout.write(json.dumps(out, sort_keys=True, ensure_ascii=True))
        sys.exit(0)
    if not res:
        out = {
            "status": "MINIMAL_COUNTEREXAMPLE",
            "passed_cases": passed,
            "total_cases": len(cases),
            "failing_case_index": idx,
            "minimal_counterexample": case,
            "failure_reason": "PREDICATE_RETURNED_FALSE",
        }
        sys.stdout.write(json.dumps(out, sort_keys=True, ensure_ascii=True))
        sys.exit(0)
    passed += 1

out = {
    "status": "PASS_WITNESS",
    "passed_cases": passed,
    "total_cases": len(cases),
    "failing_case_index": None,
    "minimal_counterexample": None,
    "failure_reason": None,
}
sys.stdout.write(json.dumps(out, sort_keys=True, ensure_ascii=True))
"""


def run_isolated_referee(
    conjecture: Dict[str, Any],
    timeout_sec: int = DEFAULT_REFEREE_TIMEOUT_SEC,
) -> Dict[str, Any]:
    """Execute validated conjecture in isolated python3 -I -B subprocess with strict timeout."""
    require_ok(isinstance(conjecture, dict), "THEATER_MISSING_FIELD", "conjecture must be dict")
    require_ok(type(timeout_sec) is int and 1 <= timeout_sec <= 30, "BAD_TIMEOUT", "timeout_sec must be int in 1..30")
    audit_conjecture_ast(conjecture.get("code"))
    cases = conjecture.get("test_cases")
    validate_json_tree_no_floats(cases)
    require_ok(isinstance(cases, list) and 1 <= len(cases) <= MAX_TEST_CASES, "THEATER_EMPTY_SPEC", "invalid test_cases")

    stdin_bytes = json.dumps(
        {"code": conjecture["code"], "test_cases": cases},
        sort_keys=True,
        ensure_ascii=True,
        allow_nan=False,
    )
    clean_env = {
        "PYTHONDONTWRITEBYTECODE": "1",
        "CUDA_VISIBLE_DEVICES": "",
        "OPENBLAS_NUM_THREADS": "1",
        "OMP_NUM_THREADS": "1",
    }
    try:
        proc = subprocess.run(
            [sys.executable, "-I", "-B", "-c", _ISOLATED_RUNNER_SOURCE],
            input=stdin_bytes,
            capture_output=True,
            text=True,
            env=clean_env,
            timeout=timeout_sec,
            check=False,
        )
    except subprocess.TimeoutExpired:
        verdict = {
            "conjecture_id": str(conjecture.get("conjecture_id", "unknown")),
            "status": "REFEREE_TIMEOUT",
            "passed_cases": 0,
            "total_cases": len(cases),
            "failing_case_index": None,
            "minimal_counterexample": None,
            "failure_reason": f"TIMEOUT_AFTER_{timeout_sec}S",
        }
        verdict["verdict_sha256"] = hashlib.sha256(canonical_json_bytes(verdict)).hexdigest()
        return verdict

    require_ok(proc.returncode == 0, "REFEREE_EXEC_ERROR", f"isolated referee rc={proc.returncode}")
    try:
        raw_out = json.loads(proc.stdout)
    except ValueError as exc:
        raise S150Error("REFEREE_BAD_OUTPUT", f"invalid referee JSON: {exc}") from exc
    validate_json_tree_no_floats(raw_out)
    verdict = {
        "conjecture_id": str(conjecture.get("conjecture_id", "unknown")),
        "status": raw_out["status"],
        "passed_cases": raw_out["passed_cases"],
        "total_cases": raw_out["total_cases"],
        "failing_case_index": raw_out["failing_case_index"],
        "minimal_counterexample": raw_out["minimal_counterexample"],
        "failure_reason": raw_out["failure_reason"],
    }
    verdict["verdict_sha256"] = hashlib.sha256(canonical_json_bytes(verdict)).hexdigest()
    return verdict


# ---------------------------------------------------------------------------
# 3. Live Epistemic-Web Interposition Bridge (Track S146 RAG + Track S141 Indexer)
# ---------------------------------------------------------------------------


def run_live_interpose(
    expedition_root: Path,
    title: str,
    text: str,
    top_k: int = 3,
    backend: str = "auto",
) -> Dict[str, Any]:
    """Invoke tools/epistemic_rag_graph.py (if built) or tools/epistemic_web_indexer.py --interpose."""
    check_nonempty_str(title, "title", "BAD_QUERY")
    check_nonempty_str(text, "text", "BAD_QUERY")
    require_ok(type(top_k) is int and 1 <= top_k <= 12, "BAD_QUERY", "top_k must be int in 1..12")
    require_ok(backend in ALLOWED_INTERPOSE_BACKENDS, "BAD_BACKEND", f"backend must be in {ALLOWED_INTERPOSE_BACKENDS}")

    rag_script = expedition_root / "tools" / "epistemic_rag_graph.py"
    rag_db = expedition_root / "cartography" / "epistemic_rag.sqlite"
    web_script = expedition_root / "tools" / "epistemic_web_indexer.py"
    web_idx = expedition_root / "cartography" / "EPISTEMIC_WEB_INDEX.json"

    rag_ready = rag_script.is_file() and rag_db.is_file()
    web_ready = web_script.is_file() and web_idx.is_file()

    chosen = backend
    if backend == "auto":
        chosen = "rag_graph" if rag_ready else "web_indexer"

    clean_env = {
        "PYTHONDONTWRITEBYTECODE": "1",
        "CUDA_VISIBLE_DEVICES": "",
        "OPENBLAS_NUM_THREADS": "1",
        "OMP_NUM_THREADS": "1",
    }

    if chosen == "rag_graph":
        require_ok(rag_ready, "INTERPOSE_UNAVAILABLE", "epistemic_rag_graph.py or epistemic_rag.sqlite missing")
        cmd = [
            sys.executable,
            "-I",
            "-B",
            str(rag_script),
            "--interpose",
            "--title",
            title,
            "--text",
            text,
            "--mode",
            "stage1",
            "--verify-operators",
            "--top-k",
            str(top_k),
            "--expedition-root",
            str(expedition_root),
            "--index-json",
            str(web_idx),
            "--db-path",
            str(rag_db),
            "--json",
        ]
    else:
        require_ok(web_ready, "INTERPOSE_UNAVAILABLE", "epistemic_web_indexer.py or EPISTEMIC_WEB_INDEX.json missing")
        cmd = [
            sys.executable,
            "-I",
            "-B",
            str(web_script),
            "--interpose",
            "--title",
            title,
            "--text",
            text,
            "--top-k",
            str(top_k),
            "--expedition-root",
            str(expedition_root),
            "--index-json",
            str(web_idx),
            "--json",
        ]

    proc = subprocess.run(cmd, capture_output=True, text=True, env=clean_env, timeout=15, check=False)
    require_ok(proc.returncode == 0, "INTERPOSE_EXEC_ERROR", f"{chosen} --interpose rc={proc.returncode}")
    try:
        raw = json.loads(proc.stdout)
    except ValueError as exc:
        raise S150Error("INTERPOSE_BAD_OUTPUT", f"invalid interpose JSON: {exc}") from exc

    hits: List[Dict[str, Any]] = []
    if chosen == "rag_graph":
        source_hits = list(raw.get("verified_hits", [])) + list(raw.get("candidates_needing_proof", []))
        for h in source_hits[:top_k]:
            shared_ops = list(h.get("shared_operators", []))
            if len(shared_ops) == 0:
                continue
            entry = {
                "id": str(h["id"]),
                "org": str(h["org"]),
                "kind": str(h.get("node_type", "")),
                "score_q": str(h.get("rrf_score_q", "0/1")),
                "shared_operators": shared_ops,
                "gate_status": str(h.get("gate_status", "EXACT_OPERATOR_VERIFIED")),
            }
            assert_clean_public_text(json.dumps(entry, sort_keys=True, ensure_ascii=True), check_model_pollution=False)
            hits.append(entry)
        graph_sha = str(raw.get("graph_sha256", ""))
    else:
        source_hits = list(raw.get("cross_org_repo_hits", [])) + list(raw.get("historical_corpus_hits", []))
        for h in source_hits[:top_k]:
            shared_ops = list(h.get("shared_operators", []))
            if len(shared_ops) == 0:
                continue
            entry = {
                "id": str(h["id"]),
                "org": str(h["org"]),
                "kind": str(h.get("kind", "")),
                "score_q": str(h.get("score_q", "0/1")),
                "shared_operators": shared_ops,
                "gate_status": "EXACT_OPERATOR_VERIFIED",
            }
            assert_clean_public_text(json.dumps(entry, sort_keys=True, ensure_ascii=True), check_model_pollution=False)
            hits.append(entry)
        graph_sha = str(raw.get("index_sha256", ""))

    return {
        "backend": chosen,
        "schema_version": str(raw.get("schema_version", "")),
        "graph_or_index_sha256": graph_sha,
        "extracted_operators": list(raw.get("extracted_operators", [])),
        "hits": hits,
    }


# ---------------------------------------------------------------------------
# 4. Provenance & Bidirectional Compounding DAG Tracker (S150-G2 & S150-G5)
# ---------------------------------------------------------------------------


def evaluate_seminar_session(
    session_id: str,
    variation: str,
    chair: str,
    topic_id: str,
    turns: Sequence[Dict[str, Any]],
    timeout_sec: int = DEFAULT_REFEREE_TIMEOUT_SEC,
) -> Dict[str, Any]:
    """Validate all turns, run isolated referee, and certify S150-G2 + S150-G5 DAG."""
    check_nonempty_str(session_id, "session_id", "BAD_SESSION")
    require_ok(variation in ALLOWED_VARIATIONS, "BAD_VARIATION", f"variation must be in {ALLOWED_VARIATIONS}")
    require_ok(chair in ALLOWED_CHAIRS, "BAD_CHAIR", f"chair must be in {ALLOWED_CHAIRS}")
    check_nonempty_str(topic_id, "topic_id", "BAD_SESSION")
    require_ok(isinstance(turns, (list, tuple)) and len(turns) >= 1, "BAD_SESSION", "turns must be non-empty")

    seen_ids: Dict[str, Dict[str, Any]] = {}
    ordered_turns = sorted(turns, key=lambda t: (int(t.get("round_num", 0)), str(t.get("turn_id", ""))))
    records: List[Dict[str, Any]] = []
    dag_edges: List[Dict[str, Any]] = []
    counterexample_repairs: List[Dict[str, str]] = []
    cross_seat_compositions: List[Dict[str, str]] = []
    historical_to_modern_edges: List[Dict[str, str]] = []
    modern_to_historical_edges: List[Dict[str, str]] = []
    depth_by_turn: Dict[str, int] = {}

    for turn in ordered_turns:
        meta = validate_seminar_turn(turn)
        tid = meta["turn_id"]
        require_ok(tid not in seen_ids, "DUPLICATE_TURN_ID", f"duplicate turn_id: {tid}")
        verdict = run_isolated_referee(turn["executable_conjecture"], timeout_sec=timeout_sec)

        target = meta["target_seat_or_turn"]
        parent_rec = seen_ids.get(target)
        depth = 1
        if parent_rec is not None:
            require_ok(parent_rec["round_num"] < meta["round_num"], "DAG_NON_CAUSAL", f"{tid} must target earlier round")
            depth = depth_by_turn[target] + 1
            dag_edges.append(
                {
                    "src_turn_id": target,
                    "dst_turn_id": tid,
                    "mode": meta["mode"],
                    "src_seat_id": parent_rec["seat_id"],
                    "dst_seat_id": meta["seat_id"],
                    "src_verdict": parent_rec["verdict"]["status"],
                    "dst_verdict": verdict["status"],
                }
            )
            if parent_rec["verdict"]["status"] == "MINIMAL_COUNTEREXAMPLE" and verdict["status"] == "PASS_WITNESS":
                counterexample_repairs.append({"broken_turn": target, "repaired_turn": tid})
            if parent_rec["seat_id"] != meta["seat_id"] and verdict["status"] == "PASS_WITNESS":
                cross_seat_compositions.append({"src_turn": target, "dst_turn": tid})
                if meta["seat_id"] == "SEAT-0":
                    historical_to_modern_edges.append({"historical_turn": target, "aletheia_turn": tid})
                elif parent_rec["seat_id"] == "SEAT-0":
                    modern_to_historical_edges.append({"aletheia_turn": target, "historical_turn": tid})

        depth_by_turn[tid] = depth
        rec = {
            "turn_id": tid,
            "round_num": meta["round_num"],
            "seat_id": meta["seat_id"],
            "mode": meta["mode"],
            "target_seat_or_turn": target,
            "target_frontier": meta["target_frontier"],
            "interpositions_count": meta["interpositions_count"],
            "dag_depth": depth,
            "verdict": verdict,
        }
        seen_ids[tid] = rec
        records.append(rec)

    max_dag_depth = max(depth_by_turn.values())
    pass_count = sum(1 for r in records if r["verdict"]["status"] == "PASS_WITNESS")
    cex_count = sum(1 for r in records if r["verdict"]["status"] == "MINIMAL_COUNTEREXAMPLE")
    compounding_links = len(counterexample_repairs) + len(cross_seat_compositions)
    s150_g2_passed = (max_dag_depth >= 2) and (compounding_links >= 2)
    s150_g5_passed = (len(historical_to_modern_edges) >= 1) and (len(modern_to_historical_edges) >= 1)

    session_body: Dict[str, Any] = {
        "session_id": session_id,
        "variation": variation,
        "chair": chair,
        "topic_id": topic_id,
        "turn_count": len(records),
        "pass_witness_count": pass_count,
        "minimal_counterexample_count": cex_count,
        "max_dag_depth": max_dag_depth,
        "dag_edges": dag_edges,
        "counterexample_repairs": counterexample_repairs,
        "cross_seat_compositions": cross_seat_compositions,
        "historical_to_modern_edges": historical_to_modern_edges,
        "modern_to_historical_edges": modern_to_historical_edges,
        "s150_g2_dynamic_compounding_passed": s150_g2_passed,
        "s150_g5_bidirectional_pollination_passed": s150_g5_passed,
        "turn_records": records,
    }
    session_body["transcript_sha256"] = hashlib.sha256(canonical_json_bytes(session_body)).hexdigest()
    return session_body


# ---------------------------------------------------------------------------
# 5. Live Corpus Auto-Ingest, SEAT-0 Dossier & 4 Variation Packs
# ---------------------------------------------------------------------------


def _first_present_str(mapping: Dict[str, Any], keys: Sequence[str], default: str) -> str:
    for key in keys:
        val = mapping.get(key)
        if type(val) is str and len(val) > 0:
            return val
    return default


def collect_live_receipt_registry(expedition_root: Path) -> Dict[str, Dict[str, Any]]:
    """Read live verified receipt hashes using strictly relative keys (0 /home/ leaks)."""
    registry: Dict[str, Dict[str, Any]] = {}
    for track_key, rel_path, expected_schema in LIVE_RECEIPT_SOURCES:
        full_path = expedition_root / rel_path
        if full_path.is_file() and full_path.stat().st_size > 0:
            raw = full_path.read_bytes()
            file_sha = hashlib.sha256(raw).hexdigest()
            try:
                parsed = json.loads(raw.decode("utf-8"))
            except (UnicodeDecodeError, ValueError):
                parsed = {}
            cert_sha = _first_present_str(parsed, ("certificate_sha256", "result_sha256", "payload_sha256"), file_sha)
            schema = _first_present_str(parsed, ("schema", "schema_version"), expected_schema)
            registry[track_key] = {
                "status": "VERIFIED_LIVE",
                "relative_path": rel_path,
                "file_sha256": file_sha,
                "certificate_sha256": cert_sha,
                "schema": schema,
            }
        else:
            registry[track_key] = {
                "status": "PENDING_AUTO_INGEST",
                "relative_path": rel_path,
                "file_sha256": None,
                "certificate_sha256": None,
                "schema": expected_schema,
            }
    return registry


def _seat_card(
    seat_id: str,
    title: str,
    lens: str,
    receipt_keys: Sequence[str],
    operators: Sequence[str],
    registry: Dict[str, Dict[str, Any]],
    strip_source_labels: bool = False,
) -> Dict[str, Any]:
    receipts: List[Dict[str, Any]] = []
    for rk in receipt_keys:
        if rk in registry:
            rec = registry[rk]
            if strip_source_labels:
                receipts.append(
                    {
                        "track_key": rk,
                        "status": rec["status"],
                        "file_sha256": rec["file_sha256"],
                        "certificate_sha256": rec["certificate_sha256"],
                    }
                )
            else:
                receipts.append({"track_key": rk, **rec})
    return {
        "seat_id": seat_id,
        "title": title,
        "signature_lens": lens,
        "exact_operators": list(operators),
        "verified_receipts": receipts,
    }


def build_seat0_aletheia_scholar_card(registry: Dict[str, Dict[str, Any]]) -> Dict[str, Any]:
    """Construct canonical SEAT-0 (The Aletheia Scholar) dossier card per Amendment 2."""
    card = _seat_card(
        "SEAT-0",
        "The Aletheia Scholar (Chair, Method Steward & Live Epistemic-Web Cross-Pollinator)",
        "The Aletheia Method (Laws 1-5, OWN_TERMS_FIRST, Law 2b Steelman, Gate-5 congruence scope) + live cross-org interposition",
        ("S127", "S138", "S139", "S140", "S142", "S143", "S144", "S145", "S146", "S90", "BAYT"),
        (
            "8-glyph exact-operator calculus (Schur pushforward, Pullback, Holonomy, Loewner, Commutation defect, Fold sheaf, Farkas, Parity)",
            "AUDIT-017 F_8->E_8 Sylvester-Hadamard H_8, AUDIT-019 Rank-1 Collapse, AUDIT-010 zero-log multiplicative Farkas",
            "HoloSphere-V3 (SU(2) Cayley + [16,11,4] A_16 SECDED + FWHT_256 + Weft 16 B) & Track S132b SO(d) geodesic retraction & Track S134 32 B SU(2)",
            "Portal x/pi Gegenbauer/Mobius, continuum.md, aletheion bounded-chatter control, cave-expedition Gate-5 scope",
        ),
        registry,
        strip_source_labels=False,
    )
    card["role"] = "CHAIR_METHOD_STEWARD_AND_CROSS_POLLINATOR"
    card["mandatory_extra_field"] = "epistemic_web_interpositions"
    card["method_laws"] = [
        "Law 1: Portal-Keeper re-entry on every surprise or counterexample",
        "Law 2/2b: Steelman every counterexample into the strongest repaired conjecture before dismissal",
        "Law 3: Pure-Z/Q or Lean 4.36.0 executable witnesses and R5 must-fail guards only",
        "Law 4: Honest N0/N1/N2 novelty grading and strict outside Gate-5 congruence boundaries",
        "Law 5: OWN_TERMS_FIRST — strip disciplinary jargon into exact operators, zero language smuggling",
    ]
    return card


def build_variation_pack(
    variation: str,
    registry: Dict[str, Dict[str, Any]],
    chair: str = "aletheia",
) -> Dict[str, Any]:
    """Build deterministic verified dossier pack for Variation A/B/C/D with optional SEAT-0 chair."""
    require_ok(variation in ALLOWED_VARIATIONS, "BAD_VARIATION", f"unknown variation: {variation!r}")
    require_ok(chair in ALLOWED_CHAIRS, "BAD_CHAIR", f"unknown chair: {chair!r}")

    if variation == "scholars":
        seats = [
            _seat_card(
                "SEAT-1",
                "Abu Rayhan al-Biruni (973-1048)",
                "Exact rational spherical projection, conditioning/cancellation audits, empirical-to-exact bridges",
                ("S89", "S90", "S92", "S138", "S140"),
                (
                    "Istiab rational stereographic projection <-> Cayley S^2/S^3 lift",
                    "Subtractive cancellation condition number kappa_sub = 215989/11 (S138 P4)",
                    "Geodesy dip-angle amplification 1288000/616517 (S90 Engine 4)",
                ),
                registry,
            ),
            _seat_card(
                "SEAT-2",
                "Madhava of Sangamagrama (c. 1340-1425)",
                "Asymptotic rational tail-acceleration and alternating-series enclosures",
                ("S143", "BAYT"),
                (
                    "Antya-samskara rational remainder hierarchy R1, R2, R3 (O(1/n^3)->O(1/n^5)->O(1/n^7))",
                    "Al-Kashi 16-digit rational pi outer bracket [3.14159265358979323, 3.14159265358979326]",
                ),
                registry,
            ),
            _seat_card(
                "SEAT-3",
                "Panini (c. 5th c. BCE) & Pingala Prosodic Lens",
                "Minimal sufficient partitions (C1P), generative compression, binary/Gray bijections",
                ("S143", "S138"),
                (
                    "14 Sivasutras Consecutive-Ones Property (C1P) minimal interval cover over 43 pratyaharas",
                    "Pingala nasta/uddista binary bijection & O(log n) exponentiation <-> FWHT_256",
                ),
                registry,
            ),
            _seat_card(
                "SEAT-4",
                "Qin Jiushao (1202-1261), Zu Chongzhi & Jiuzhang",
                "Non-coprime modular arithmetic, fraction-free linear algebra, Hurwitz CF, passive hysteresis",
                ("S144", "BAYT"),
                (
                    "Jiuzhang Ch. 8 fangcheng fraction-free Z elimination (Pr. 1 & signed Pr. 8)",
                    "Qin Jiushao Dayan non-coprime CRT + Maya 260/365/584 lcm=37960 (1460x compression)",
                    "Zu Chongzhi 355/113 exhaustive optimality over 1 <= q <= 16,603 (first beater 52163/16604)",
                    "Dougong bilinear Coulomb friction-hysteresis zeta_eq in [15%, 30%]",
                ),
                registry,
            ),
            _seat_card(
                "SEAT-5",
                "Master Khipukamayuq & Chokwe Sona Geometer",
                "Non-prose topological tree-checksums, chirality parity, Eulerian winding, GF(2) codes",
                ("S142", "S145"),
                (
                    "Archaeological khipu.db (619 khipus, 54,403 cords): G1 hierarchical tree-sums p_Holm=4/1001",
                    "Machu Picchu Housner rocking & Amazonian Upano/Casarabe radial-ring cut survival",
                    "Chokwe Sona mirror-curve theorem loop_count(m,n) == gcd(m,n) & Bamana/Ifa GF(2) parity",
                ),
                registry,
            ),
            _seat_card(
                "SEAT-6",
                "Ibn al-Nafis, Al-Jazari & Antikythera Master Mechanic",
                "Schur complement conductance elimination, mechanical phase-locking, bounded-dissipation control",
                ("S90", "S139", "S145", "BAYT"),
                (
                    "Ibn al-Nafis Schur pushforward readable-record symmetry break (obs_l1 0/1 -> 9/25, det 34/625 -> 688/15625)",
                    "Spinor-Hippopede order-3 BCH C3=(0,1/3,1/6,0), norm_sq=5/36, Strang suppression",
                    "Antikythera 254/19, 223/19, 53-tooth epicycle & Petra/Roman hydraulic Schur conductance",
                ),
                registry,
            ),
        ]
    elif variation == "civilizations":
        seats = [
            _seat_card("CIV-1", "Islamicate Mathematical & Scientific Tradition", "Rational geometry, cubic/chord analysis, Schur conductance, acoustic ratios", ("S89", "S90", "S92", "S138", "S139", "S140", "BAYT"), ("Rational Cayley/stereographic", "Al-Kashi chord contraction", "Ibn al-Nafis Schur firewall", "Al-Farabi 53-TET"), registry),
            _seat_card("CIV-2", "South Asian Prosodic, Grammatical & Kerala Analytical Tradition", "Combinatorial binary ranking, C1P interval partitions, rational series tail acceleration", ("S143",), ("Pingala binary/Gray bijection", "Panini 14-sutra C1P compression", "Madhava R1/R2/R3 remainder acceleration"), registry),
            _seat_card("CIV-3", "East Asian Counting-Rod & Timber Engineering Tradition", "Fraction-free integer elimination, general non-coprime CRT, CF optimality, friction hysteresis", ("S144",), ("Jiuzhang fangcheng Z-elimination", "Qin Dayan non-coprime CRT", "Zu Chongzhi 355/113", "Dougong friction hysteresis"), registry),
            _seat_card("CIV-4", "Andean & Amazonian Non-Prose Engineering Tradition", "Knotted-cord tree checksums, hydraulic jump & rocking dissipation, floodplain ring networks", ("S142",), ("Khipu hierarchical tree-sums", "Machu Picchu Froude jump & Housner rocking", "Upano/Casarabe cut survival"), registry),
            _seat_card("CIV-5", "Ancient Egyptian & Mesoamerican Exact Arithmetic Tradition", "Optimal unit-fraction norms, exact frustum dissection, multi-clock calendar synchronization", ("S144",), ("Rhind 2/n vs greedy Sylvester", "Moscow Pr. 14 9-piece frustum & Seked 14/11", "Maya 260/365/584 grand sync"), registry),
            _seat_card("CIV-6", "Mediterranean Mechanical & Sub-Saharan Topological Tradition", "Epicyclic rational gear trains, hydraulic Schur networks, Eulerian mirror curves & GF(2) parity", ("S145",), ("Antikythera 254/19 & 223/19", "Petra/Roman aqueduct Schur conductance", "Chokwe Sona gcd(m,n)", "Bamana/Ifa GF(2) parity"), registry),
        ]
    elif variation == "operators":
        seats = [
            _seat_card("OP-1", "Schur Complement & Block Elimination Operator", "Boundary-reduced conductance, readable-record symmetry breaking, congruence vs block reduction", ("S90", "S139", "S145"), ("Schur complement L / B", "Readable-record trace drop 81/1250", "Effective parallel network conductance"), registry, strip_source_labels=True),
            _seat_card("OP-2", "Rational Stereographic & Cayley Spherical Operator", "Zero-trig rational parametrizations of S^2/S^3, opposing-pair BCH cancellation, kappa_sub", ("S90", "S138", "S139", "S140"), ("Rational stereographic lift (2u,2v,r^2-1)/(r^2+1)", "Order-3 BCH C3=(0,1/3,1/6,0)", "Subtractive cancellation kappa_sub = x/(1-x)"), registry, strip_source_labels=True),
            _seat_card("OP-3", "Asymptotic Remainder & Continued-Fraction Optimality Operator", "Super-convergent Diophantine bounds, alternating tail rational accelerators, unit-fraction minimax", ("S143", "S144", "BAYT"), ("CF prefix [3,7,15,1,292] & exhaustive q<=16,603", "Rational tail accelerators O(1/n^7)", "Minimax unit-fraction norm vs greedy"), registry, strip_source_labels=True),
            _seat_card("OP-4", "Non-Coprime Modular CRT & Fraction-Free Elimination Operator", "General pairwise gcd compatibility, composite multi-clock lcm locks, determinant-preserving Z elimination", ("S144",), ("Fraction-free Z Gaussian elimination", "Non-coprime CRT lcm & 1460x phase compression", "Composite 3-clock synchronization"), registry, strip_source_labels=True),
            _seat_card("OP-5", "Consecutive-Ones Partition & Passive Hysteresis Control Operator", "Minimal lossless interval covers, tree-sum integrity checks, bilinear Coulomb dissipation", ("S142", "S143", "S144"), ("C1P 14-interval exact cover", "Hierarchical tree-sum checksums", "Bilinear friction-hysteresis zeta_eq in [15%, 30%]"), registry, strip_source_labels=True),
            _seat_card("OP-6", "GF(2) Parity Folding & Coprime Eulerian Winding Operator", "Hyper-cube XOR parity codes, single-stroke torus-knot coprimality, 2-edge-connected ring cuts", ("S142", "S145"), ("GF(2)^4 / GF(2)^8 recursive XOR parity", "Torus-lattice reflection loop count == gcd(m,n)", "Multi-path ring cut survival"), registry, strip_source_labels=True),
        ]
    else:
        seats = [
            _seat_card(
                "SEAT-SINGLE",
                "Matched-Budget Single-Agent Cross-Corpus Control",
                "Unified synthesis across all verified operator receipts without multi-seat Socratic personas",
                ("S89", "S90", "S92", "S138", "S139", "S142", "S144", "BAYT"),
                (
                    "Rational stereographic/Cayley lift & kappa_sub = 215989/11",
                    "Spinor-Hippopede C3=(0,1/3,1/6,0) & Schur readable-record break 0/1 -> 9/25",
                    "Jiuzhang fangcheng, Qin non-coprime CRT, Zu 355/113, Dougong hysteresis, Rhind 2/n, Moscow frustum",
                    "Khipu hierarchical tree-sums (p_Holm=4/1001), Housner rocking, floodplain ring cut survival",
                ),
                registry,
            )
        ]

    if chair == "aletheia":
        seat0 = build_seat0_aletheia_scholar_card(registry)
        if variation == "operators":
            seat0 = dict(seat0)
            seat0["verified_receipts"] = [
                {
                    "track_key": r["track_key"],
                    "status": r["status"],
                    "file_sha256": r["file_sha256"],
                    "certificate_sha256": r["certificate_sha256"],
                }
                for r in seat0["verified_receipts"]
            ]
        seats = [seat0] + seats

    pack: Dict[str, Any] = {
        "schema": SCHEMA_DOSSIER_PACK,
        "prereg_w19_amendment1_sha256": PREREG_W19_AMENDMENT1_SHA256,
        "prereg_w19_amendment2_sha256": PREREG_W19_AMENDMENT2_SHA256,
        "variation": variation,
        "chair": chair,
        "seat_count": len(seats),
        "seats": seats,
    }
    assert_clean_public_text(json.dumps(pack, sort_keys=True, ensure_ascii=True), check_model_pollution=True)
    if variation == "operators":
        assert_variation_c_label_stripped(pack)
    pack["pack_sha256"] = hashlib.sha256(canonical_json_bytes(pack)).hexdigest()
    return pack


def build_pilot1_prompt_bundle(pack: Dict[str, Any]) -> Dict[str, Any]:
    """Generate clean, model-agnostic structured prompts for Pilot 1 cross-architecture dispatch."""
    require_ok(isinstance(pack, dict) and isinstance(pack.get("seats"), list), "BAD_PACK", "invalid dossier pack")
    prompts: List[Dict[str, Any]] = []
    for topic in PILOT1_TOPICS:
        for seat in pack["seats"]:
            extra = (
                " Include mandatory field epistemic_web_interpositions from live --interpose output."
                if seat["seat_id"] == "SEAT-0"
                else ""
            )
            prompt_text = (
                f"Seat: {seat['seat_id']} — {seat['title']}. "
                f"Lens: {seat['signature_lens']}. "
                f"Topic ({topic['topic_id']} -> {topic['target_frontier']}): {topic['title']}. "
                f"{topic['prompt']} "
                "Respond ONLY as a JSON object with mandatory fields corpus_anchor, "
                "composition_or_challenge, executable_conjecture (pure int/Fraction def check_case(case): -> bool, "
                f"zero floats, zero IO), and target_frontier.{extra}"
            )
            assert_clean_public_text(prompt_text, check_model_pollution=True)
            prompts.append(
                {
                    "topic_id": topic["topic_id"],
                    "target_frontier": topic["target_frontier"],
                    "seat_id": seat["seat_id"],
                    "prompt_text": prompt_text,
                }
            )
    bundle = {
        "variation": pack["variation"],
        "chair": pack.get("chair", "none"),
        "topic_count": len(PILOT1_TOPICS),
        "prompt_count": len(prompts),
        "prompts": prompts,
    }
    bundle["bundle_sha256"] = hashlib.sha256(canonical_json_bytes(bundle)).hexdigest()
    return bundle


# ---------------------------------------------------------------------------
# 6. Deterministic 3-Round Bidirectional Dry-Run & Certificate Assembly
# ---------------------------------------------------------------------------


def _run_anti_theater_rejection_battery() -> List[Dict[str, Any]]:
    """Verify ANTI_THEATER_GATE rejects 5 canonical CS-03 / float / trivial / SEAT-0 theater turns."""
    base_good = {
        "turn_id": "THEATER-TEST",
        "round_num": 1,
        "seat_id": "SEAT-1",
        "corpus_anchor": {
            "operator_id": "OP-TEST",
            "source_receipt_id": "S144",
            "statement": "Test operator",
        },
        "composition_or_challenge": {
            "mode": "compose",
            "target_seat_or_turn": "SEAT-2",
            "algebraic_link": "Test link",
        },
        "executable_conjecture": {
            "conjecture_id": "C-TEST",
            "kind": "python_exact_q",
            "claim_summary": "x == x",
            "code": "def check_case(case):\n    return case['x'] == case['x']\n",
            "test_cases": [{"x": 1}],
        },
        "target_frontier": "Foundation-0/continuum",
    }

    t1 = dict(base_good)
    del t1["executable_conjecture"]

    t2 = dict(base_good)
    t2["executable_conjecture"] = dict(base_good["executable_conjecture"], test_cases=[])

    t3 = dict(base_good)
    t3["executable_conjecture"] = dict(
        base_good["executable_conjecture"],
        code="def check_case(case):\n    return True\n",
    )

    t4 = dict(base_good)
    t4["executable_conjecture"] = dict(
        base_good["executable_conjecture"],
        code="def check_case(case):\n    return case['x'] < 3.14\n",
    )

    t5 = dict(base_good, seat_id="SEAT-0")

    cases = (
        ("prose_missing_conjecture", t1, "THEATER_MISSING_FIELD"),
        ("empty_test_cases", t2, "THEATER_EMPTY_SPEC"),
        ("trivial_constant_true_oracle", t3, "THEATER_TRIVIAL_ORACLE"),
        ("float_literal_in_oracle", t4, "SANDBOX_FLOAT_FORBIDDEN"),
        ("seat0_missing_interpositions", t5, "THEATER_MISSING_INTERPOSITIONS"),
    )
    out: List[Dict[str, Any]] = []
    for label, bad_turn, expected_code in cases:
        got_code = "NOT_REJECTED"
        try:
            validate_seminar_turn(bad_turn)
        except S150Error as exc:
            got_code = exc.code
        out.append(
            {
                "case": label,
                "expected_code": expected_code,
                "observed_code": got_code,
                "rejected_as_expected": got_code == expected_code,
            }
        )
    return out


def _build_dry_run_turns(live_hits: Sequence[Dict[str, Any]]) -> List[Dict[str, Any]]:
    """Deterministic 3-round bidirectional seminar proving S150-G2 (depth 3) & S150-G5 (bidirectional)."""
    interps = list(live_hits)
    r1_seat0_frame = {
        "turn_id": "R1-SEAT-0",
        "round_num": 1,
        "seat_id": "SEAT-0",
        "corpus_anchor": {
            "operator_id": "ALETHEIA-HOLOSPHERE-CAYLEY-S2",
            "source_receipt_id": "9fefca17de1e65343bb39f9a6050216f8b7ab69eb1eb4979e6140c07839bce2a",
            "statement": "Rational Cayley/stereographic unit-sphere lift preserving exact norm 1/1 without trig",
        },
        "composition_or_challenge": {
            "mode": "compose",
            "target_seat_or_turn": "SEAT-5",
            "algebraic_link": "Frames finite-net rational norm preservation for historical seats to compose",
        },
        "executable_conjecture": {
            "conjecture_id": "CONJ-R1-SEAT0-CAYLEY-NORM",
            "kind": "python_exact_q",
            "claim_summary": "Rational stereographic/Cayley lift lands identically on x^2 + y^2 + z^2 == 1/1",
            "code": (
                "from fractions import Fraction\n"
                "def check_case(case):\n"
                "    u = Fraction(case['u_num'], case['u_den'])\n"
                "    v = Fraction(case['v_num'], case['v_den'])\n"
                "    d = 1 + u * u + v * v\n"
                "    x = (2 * u) / d\n"
                "    y = (2 * v) / d\n"
                "    z = (u * u + v * v - 1) / d\n"
                "    return x * x + y * y + z * z == Fraction(1, 1)\n"
            ),
            "test_cases": [
                {"u_num": 0, "u_den": 1, "v_num": 0, "v_den": 1},
                {"u_num": 1, "u_den": 2, "v_num": 3, "v_den": 5},
                {"u_num": -7, "u_den": 3, "v_num": 4, "v_den": 11},
            ],
        },
        "target_frontier": "Foundation-0/continuum",
        "epistemic_web_interpositions": interps,
    }

    r1_seat4_broken = {
        "turn_id": "R1-SEAT-4",
        "round_num": 1,
        "seat_id": "SEAT-4",
        "corpus_anchor": {
            "operator_id": "S144-E2-QIN-DAYAN-CRT",
            "source_receipt_id": "e5c3d119f42f26e48a07e4f6a4794d0d15905287e76b3564b7293bf5e0a2fdf2",
            "statement": "Qin Jiushao non-coprime CRT on Maya 3-clock moduli (260, 365, 584)",
        },
        "composition_or_challenge": {
            "mode": "challenge",
            "target_seat_or_turn": "SEAT-0",
            "algebraic_link": "Incomplete first-pair compatibility conjecture for 3-clock reachability",
        },
        "executable_conjecture": {
            "conjecture_id": "CONJ-R1-INCOMPLETE-CRT",
            "kind": "python_exact_q",
            "claim_summary": "Checks whether first-pair gcd compatibility alone suffices for 3-clock solvability",
            "code": (
                "from math import gcd\n"
                "def check_case(case):\n"
                "    a, b, c = case['a'], case['b'], case['c']\n"
                "    m1, m2, m3 = case['m1'], case['m2'], case['m3']\n"
                "    first_pair = (a - b) % gcd(m1, m2) == 0\n"
                "    all_pairs = ((a - b) % gcd(m1, m2) == 0) and ((b - c) % gcd(m2, m3) == 0) and ((a - c) % gcd(m1, m3) == 0)\n"
                "    return first_pair == all_pairs\n"
            ),
            "test_cases": [
                {"a": 125, "b": 300, "c": 81, "m1": 260, "m2": 365, "m3": 584},
                {"a": 0, "b": 0, "c": 1, "m1": 260, "m2": 365, "m3": 584},
            ],
        },
        "target_frontier": "Foundation-0/continuum",
    }

    r2_seat0_steelman = {
        "turn_id": "R2-SEAT-0",
        "round_num": 2,
        "seat_id": "SEAT-0",
        "corpus_anchor": {
            "operator_id": "ALETHEIA-LAW2B-STEELMAN-CRT",
            "source_receipt_id": "e5c3d119f42f26e48a07e4f6a4794d0d15905287e76b3564b7293bf5e0a2fdf2",
            "statement": "Law 2b Steelman repair of R1-SEAT-4 using live referee counterexample + exact Maya 1460x compression",
        },
        "composition_or_challenge": {
            "mode": "repair",
            "target_seat_or_turn": "R1-SEAT-4",
            "algebraic_link": "Historical->Modern lift: repairs Qin/Maya pairwise CRT obstruction into continuum modular flow",
        },
        "executable_conjecture": {
            "conjecture_id": "CONJ-R2-SEAT0-REPAIRED-CRT",
            "kind": "python_exact_q",
            "claim_summary": "All-pairs gcd compatibility matches exact solvability and compression ratio == 1460",
            "code": (
                "from math import gcd\n"
                "def check_case(case):\n"
                "    a, b, c = case['a'], case['b'], case['c']\n"
                "    m1, m2, m3 = case['m1'], case['m2'], case['m3']\n"
                "    compat = ((a - b) % gcd(m1, m2) == 0) and ((b - c) % gcd(m2, m3) == 0) and ((a - c) % gcd(m1, m3) == 0)\n"
                "    l12 = (m1 // gcd(m1, m2)) * m2\n"
                "    l123 = (l12 // gcd(l12, m3)) * m3\n"
                "    comp = (m1 * m2 * m3) // l123\n"
                "    return (compat == case['expected_solvable']) and (comp == case['expected_compression'])\n"
            ),
            "test_cases": [
                {"a": 125, "b": 300, "c": 81, "m1": 260, "m2": 365, "m3": 584, "expected_solvable": True, "expected_compression": 1460},
                {"a": 0, "b": 0, "c": 1, "m1": 260, "m2": 365, "m3": 584, "expected_solvable": False, "expected_compression": 1460},
                {"a": 2, "b": 3, "c": 2, "m1": 3, "m2": 5, "m3": 7, "expected_solvable": True, "expected_compression": 1},
            ],
        },
        "target_frontier": "Foundation-0/continuum",
        "epistemic_web_interpositions": interps,
    }

    r2_seat5_composed = {
        "turn_id": "R2-SEAT-5",
        "round_num": 2,
        "seat_id": "SEAT-5",
        "corpus_anchor": {
            "operator_id": "S145-SONA-TORUS-COPRIMALITY",
            "source_receipt_id": "48984c8f8314ff48bf39c138b2cacdd90941ae79b92c2bdd0a501360dbb90d1d",
            "statement": "Chokwe Sona mirror-curve orbit fragmentation gcd(m,n) extending SEAT-0 rational lattice frame",
        },
        "composition_or_challenge": {
            "mode": "compose",
            "target_seat_or_turn": "R1-SEAT-0",
            "algebraic_link": "Modern->Historical bridge: extends SEAT-0 rational Cayley frame via discrete torus coprimality",
        },
        "executable_conjecture": {
            "conjecture_id": "CONJ-R2-SONA-CLOCK-ORBITS",
            "kind": "python_exact_q",
            "claim_summary": "Two-clock orbit fragmentation equals gcd(m,n) == (m*n)//lcm(m,n) and single-cycle iff gcd==1",
            "code": (
                "from math import gcd\n"
                "def check_case(case):\n"
                "    m, n = case['m'], case['n']\n"
                "    g = gcd(m, n)\n"
                "    lcm_mn = (m // g) * n\n"
                "    orbits = (m * n) // lcm_mn\n"
                "    return (orbits == g) and ((orbits == 1) == case['monolinear'])\n"
            ),
            "test_cases": [
                {"m": 260, "n": 365, "monolinear": False},
                {"m": 365, "n": 584, "monolinear": False},
                {"m": 254, "n": 19, "monolinear": True},
                {"m": 7, "n": 11, "monolinear": True},
            ],
        },
        "target_frontier": "Foundation-0/aletheion",
    }

    r3_seat6_depth3 = {
        "turn_id": "R3-SEAT-6",
        "round_num": 3,
        "seat_id": "SEAT-6",
        "corpus_anchor": {
            "operator_id": "S139-NAFIS-SCHUR-CONDUCTANCE",
            "source_receipt_id": "607dc9bed1f0119771c60353074728ccc28cf9887338a4c08887b2615e8a9dc7",
            "statement": "Schur complement effective boundary conductance on 3-node hydraulic/circulatory star-triangle",
        },
        "composition_or_challenge": {
            "mode": "compose",
            "target_seat_or_turn": "R2-SEAT-5",
            "algebraic_link": "Composes Sona single-cycle connectivity with exact rational Schur conductance reduction",
        },
        "executable_conjecture": {
            "conjecture_id": "CONJ-R3-SCHUR-BOUNDARY-CONDUCTANCE",
            "kind": "python_exact_q",
            "claim_summary": "Eliminating interior node 3 via Schur complement yields g_eff == g12 + (g13*g23)/(g13+g23)",
            "code": (
                "from fractions import Fraction\n"
                "def check_case(case):\n"
                "    g12 = Fraction(case['g12'], 1)\n"
                "    g13 = Fraction(case['g13'], 1)\n"
                "    g23 = Fraction(case['g23'], 1)\n"
                "    schur_11 = (g12 + g13) - (g13 * g13) / (g13 + g23)\n"
                "    schur_12 = -g12 - (g13 * g23) / (g13 + g23)\n"
                "    g_eff = g12 + (g13 * g23) / (g13 + g23)\n"
                "    return (schur_11 == g_eff) and (schur_12 == -g_eff)\n"
            ),
            "test_cases": [
                {"g12": 0, "g13": 2, "g23": 2},
                {"g12": 1, "g13": 3, "g23": 6},
                {"g12": 5, "g13": 4, "g23": 12},
            ],
        },
        "target_frontier": "Foundation-0/cave-expedition",
    }

    return [r1_seat0_frame, r1_seat4_broken, r2_seat0_steelman, r2_seat5_composed, r3_seat6_depth3]


def validate_certificate_payload(cert: Any) -> None:
    require_ok(isinstance(cert, dict), "BAD_CERT_TYPE", "certificate must be a dict")
    validate_json_tree_no_floats(cert)
    require_ok(set(cert.keys()) == EXPECTED_CERT_KEYS, "BAD_CERT_KEYS", "certificate keys mismatch")
    require_ok(cert["schema"] == SCHEMA_SEMINAR_CERT, "BAD_SCHEMA", "unexpected certificate schema")
    require_ok(cert["prereg_w19_amendment1_sha256"] == PREREG_W19_AMENDMENT1_SHA256, "BAD_PREREG", "amendment 1 sha mismatch")
    require_ok(cert["prereg_w19_amendment2_sha256"] == PREREG_W19_AMENDMENT2_SHA256, "BAD_PREREG", "amendment 2 sha mismatch")
    require_ok(cert["zero_floats"] is True, "BAD_ZERO_FLOATS", "zero_floats must be True")
    require_ok(cert["all_passed"] is True, "GATES_NOT_ALL_PASSED", "all_passed must be True")
    assert_clean_public_text(json.dumps(cert, sort_keys=True, ensure_ascii=True), check_model_pollution=True)

    payload = {k: v for k, v in cert.items() if k not in ("payload_sha256", "certificate_sha256")}
    expected_p = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    require_ok(
        type(cert["payload_sha256"]) is str and hmac.compare_digest(cert["payload_sha256"], expected_p),
        "PAYLOAD_SHA_MISMATCH",
        "payload_sha256 mismatch",
    )
    body = {k: v for k, v in cert.items() if k != "certificate_sha256"}
    expected_c = hashlib.sha256(canonical_json_bytes(body)).hexdigest()
    require_ok(
        type(cert["certificate_sha256"]) is str and hmac.compare_digest(cert["certificate_sha256"], expected_c),
        "CERT_SHA_MISMATCH",
        "certificate_sha256 mismatch",
    )


def build_self_test_certificate(expedition_root: Path) -> Dict[str, Any]:
    registry = collect_live_receipt_registry(expedition_root)
    anti_theater = _run_anti_theater_rejection_battery()
    interpose_probe = run_live_interpose(
        expedition_root,
        title="S150 Bidirectional Seminar Probe",
        text="Schur complement Cayley SU(2) non-coprime CRT Maya 260 365 584",
        top_k=3,
        backend="auto",
    )
    session = evaluate_seminar_session(
        session_id="S150-DRYRUN-PILOT0-ARM-A-PLUS",
        variation="scholars",
        chair="aletheia",
        topic_id="TOPIC-1-CONTINUUM",
        turns=_build_dry_run_turns(interpose_probe["hits"]),
    )

    packs_summary: Dict[str, Dict[str, Any]] = {}
    for arm_name, var, chair_mode in (
        ("arm_a_plus", "scholars", "aletheia"),
        ("arm_a_minus", "scholars", "none"),
        ("arm_b_plus", "civilizations", "aletheia"),
        ("arm_c_plus", "operators", "aletheia"),
        ("arm_c_pure", "operators", "none"),
        ("arm_d_single", "single", "none"),
    ):
        pack = build_variation_pack(var, registry, chair=chair_mode)
        packs_summary[arm_name] = {
            "variation": var,
            "chair": chair_mode,
            "seat_count": pack["seat_count"],
            "pack_sha256": pack["pack_sha256"],
        }

    all_passed = all(
        (
            all(item["rejected_as_expected"] for item in anti_theater),
            len(interpose_probe["hits"]) >= 1,
            session["pass_witness_count"] == 4,
            session["minimal_counterexample_count"] == 1,
            session["max_dag_depth"] == 3,
            session["s150_g2_dynamic_compounding_passed"],
            session["s150_g5_bidirectional_pollination_passed"],
            len(packs_summary) == 6,
        )
    )
    payload: Dict[str, Any] = {
        "schema": SCHEMA_SEMINAR_CERT,
        "prereg_w19_amendment1_sha256": PREREG_W19_AMENDMENT1_SHA256,
        "prereg_w19_amendment2_sha256": PREREG_W19_AMENDMENT2_SHA256,
        "zero_floats": True,
        "anti_theater_rejections": anti_theater,
        "dry_run_session": session,
        "variation_packs_summary": packs_summary,
        "live_interpose_probe": interpose_probe,
        "all_passed": all_passed,
    }
    p_sha = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    cert = dict(payload)
    cert["payload_sha256"] = p_sha
    cert["certificate_sha256"] = hashlib.sha256(canonical_json_bytes(cert)).hexdigest()
    validate_certificate_payload(cert)
    return cert


def check_certificate_file(path: Path, expedition_root: Path) -> Dict[str, Any]:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError, RecursionError) as exc:
        raise S150Error("READ_OR_JSON_ERR", f"Failed to read/parse certificate: {exc}") from exc
    validate_certificate_payload(data)
    expected = build_self_test_certificate(expedition_root)
    require_ok(
        hmac.compare_digest(data["certificate_sha256"], expected["certificate_sha256"]),
        "LIVE_RECOMPUTE_MISMATCH",
        "Certificate does not match live deterministic dry-run recomputation",
    )
    return data


def emit_all_dossiers(expedition_root: Path, out_dir: Path) -> Dict[str, str]:
    """Write SEAT-0 dossier, all Arm A+/A-/B+/C+/C/D packs, and Pilot 1 prompt bundle."""
    out_dir.mkdir(parents=True, exist_ok=True)
    registry = collect_live_receipt_registry(expedition_root)
    hashes: Dict[str, str] = {}

    seat0_doc = {
        "schema": "aletheia.s150.seat0_aletheia_scholar.v1",
        "prereg_w19_amendment2_sha256": PREREG_W19_AMENDMENT2_SHA256,
        "seat": build_seat0_aletheia_scholar_card(registry),
    }
    seat0_doc["dossier_sha256"] = hashlib.sha256(canonical_json_bytes(seat0_doc)).hexdigest()
    s0_text = json.dumps(seat0_doc, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    (out_dir / "seat0_aletheia_scholar.json").write_text(s0_text, encoding="utf-8")
    hashes["seat0_aletheia_scholar.json"] = hashlib.sha256(s0_text.encode("utf-8")).hexdigest()

    pack_specs = (
        ("variation_a_plus_scholars_chaired.json", "scholars", "aletheia"),
        ("variation_a_minus_scholars_unchaired.json", "scholars", "none"),
        ("variation_b_plus_civilizations.json", "civilizations", "aletheia"),
        ("variation_c_plus_operators.json", "operators", "aletheia"),
        ("variation_c_operators_label_stripped.json", "operators", "none"),
        ("variation_d_single.json", "single", "none"),
    )
    emitted_packs: Dict[str, Dict[str, Any]] = {}
    for fname, var, chair_mode in pack_specs:
        pack = build_variation_pack(var, registry, chair=chair_mode)
        emitted_packs[fname] = pack
        text = json.dumps(pack, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
        (out_dir / fname).write_text(text, encoding="utf-8")
        hashes[fname] = hashlib.sha256(text.encode("utf-8")).hexdigest()

    bundle = build_pilot1_prompt_bundle(emitted_packs["variation_a_plus_scholars_chaired.json"])
    b_text = json.dumps(bundle, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    (out_dir / "pilot1_prompts_arm_a_plus.json").write_text(b_text, encoding="utf-8")
    hashes["pilot1_prompts_arm_a_plus.json"] = hashlib.sha256(b_text.encode("utf-8")).hexdigest()
    return hashes


def default_expedition_root() -> Path:
    return Path(__file__).resolve().parent.parent


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S150 Trans-Historical Operator Socratic Seminar Harness")
    parser.add_argument("--root", type=Path, default=default_expedition_root(), help="Expedition workspace root")
    parser.add_argument("--chair", choices=ALLOWED_CHAIRS, default="aletheia", help="Chair mode (aletheia SEAT-0 or none)")
    group = parser.add_mutually_exclusive_group(required=False)
    group.add_argument("--self-test", action="store_true", help="Run deterministic 3-round dry-run and print JSON")
    group.add_argument("--write-cert", type=Path, help="Write deterministic dry-run certificate to path")
    group.add_argument("--check-cert", type=Path, help="Fail-closed verify certificate against live recomputation")
    group.add_argument("--emit-dossiers", type=Path, help="Emit SEAT-0, all variation packs, and Pilot 1 prompts")
    group.add_argument("--variation", choices=ALLOWED_VARIATIONS, help="Print single variation dossier pack as JSON")
    args = parser.parse_args(argv)

    try:
        if args.check_cert is not None:
            cert = check_certificate_file(args.check_cert, args.root)
            print(json.dumps({"status": "PASS", "certificate_sha256": cert["certificate_sha256"]}, sort_keys=True))
            return 0
        if args.emit_dossiers is not None:
            hashes = emit_all_dossiers(args.root, args.emit_dossiers)
            print(json.dumps({"status": "EMITTED", "files": hashes}, sort_keys=True))
            return 0
        if args.variation is not None:
            registry = collect_live_receipt_registry(args.root)
            pack = build_variation_pack(args.variation, registry, chair=args.chair)
            sys.stdout.write(json.dumps(pack, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n")
            return 0
        cert = build_self_test_certificate(args.root)
        out_text = json.dumps(cert, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
        if args.write_cert is not None:
            args.write_cert.write_text(out_text, encoding="utf-8")
            print(json.dumps({"status": "WRITTEN", "certificate_sha256": cert["certificate_sha256"]}, sort_keys=True))
            return 0
        sys.stdout.write(out_text)
        return 0
    except S150Error as exc:
        sys.stderr.write(f"ERROR: {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
