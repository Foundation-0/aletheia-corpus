#!/usr/bin/env python3
"""Track S148 Stage 1 (EXP-Q36c / PREREG-W19 / W19-P2-A1): `hyperspheric_hud.py`
Pure-Python-stdlib zero-float S^3 Hyperspheric Epistemic Integration Telemetry HUD
upgrading `Foundation-0/aletheion/bin/toroid-hud.py`.

Reads `EPISTEMIC_WEB_INDEX.json` (Track S141), `board.jsonl`, `members.json`, and
optional `HostContentionSentinel` (Track S128) & `epistemic_rag.sqlite` (Track S146)
hooks. Zero IEEE-754 float literals in AST, zero bare asserts, zero uncontrolled
laptop energy/power claims (rejects forbidden energy keys fail-closed).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import hmac
import json
from pathlib import Path
import re
import sqlite3
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple
import unicodedata

SCHEMA_S148_HUD = "aletheia.s148.hyperspheric_hud.v1"
PREREG_W19_SHA256 = "45b69817f62c9f40c81b4360a7dea7a34478005933e226b9c2982a76b867a010"
MAX_JSON_DEPTH = 32
MAX_INT_ABS = 10**18

_POLOIDAL_AGENTS = frozenset({"session-cartographer", "portal-keeper", "peer-weaver", "corpus-compiler"})
_FORBIDDEN_ENERGY_KEY_RE = re.compile(
    r"(?:^|_)(?:mj_?per_?tok|joules?_?per_?tok|watts?|power_?draw|energy_?reduction|pkg_?energy|tdp_?w)(?:$|_)",
    re.IGNORECASE,
)
_FORBIDDEN_ENERGY_VAL_RE = re.compile(
    r"\b\d+(?:\.\d+)?\s*(?:mj/tok|j/tok|kwh|wh|mw|uw|µw|w)\b",
    re.IGNORECASE,
)


class HypersphericHudError(ValueError):
    """Fail-closed error for Track S148 Hyperspheric HUD."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"[{code}] {detail}")


def require_ok(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise HypersphericHudError(code, detail)


def check_nonneg_int(val: Any, name: str) -> int:
    require_ok(type(val) is int and 0 <= val <= MAX_INT_ABS, "BAD_NONNEG_INT", f"{name} must be non-negative int")
    return val


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def fmt_pct_tenths(num: int, den: int) -> str:
    """Exact integer percentage to one decimal place (zero floats)."""
    n = check_nonneg_int(num, "num")
    d = check_nonneg_int(den, "den")
    if d == 0:
        return "0.0%"
    tenths = (n * 1000) // d
    whole, frac = divmod(tenths, 10)
    return f"{whole}.{frac}%"


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("utf-8")


def validate_no_floats_or_energy_claims(root: Any, max_depth: int = MAX_JSON_DEPTH) -> None:
    """Iterative depth-capped tree validator rejecting floats, non-str keys, and forbidden energy keys."""
    stack: List[Tuple[Any, int]] = [(root, 0)]
    while stack:
        node, depth = stack.pop()
        require_ok(depth <= max_depth, "JSON_DEPTH", "JSON nesting exceeds cap")
        t = type(node)
        if t is float:
            raise HypersphericHudError("FLOAT_FORBIDDEN", "Float forbidden in zero-float HUD payload")
        if t is dict:
            for k, v in node.items():
                require_ok(type(k) is str, "BAD_KEY", "Dict key must be str")
                norm_k = unicodedata.normalize("NFKC", k)
                require_ok(_FORBIDDEN_ENERGY_KEY_RE.search(norm_k) is None, "FORBIDDEN_ENERGY_KEY", f"Energy key forbidden: {k}")
                stack.append((v, depth + 1))
        elif t is list:
            for item in node:
                stack.append((item, depth + 1))
        elif t is str:
            norm_s = unicodedata.normalize("NFKC", node)
            require_ok(_FORBIDDEN_ENERGY_VAL_RE.search(norm_s) is None, "FORBIDDEN_ENERGY_VAL", f"Energy unit claim forbidden: {node}")
        elif t in (int, bool) or node is None:
            continue
        else:
            raise HypersphericHudError("BAD_JSON_TYPE", f"Unsupported type {t.__name__}")


def _check_safe_path(path: Path, label: str) -> None:
    raw = str(path)
    require_ok("\x00" not in raw and ".." not in path.parts, "UNSAFE_PATH", f"{label} contains NUL or '..'")


def summarize_epistemic_web_index(data: Any) -> Dict[str, Any]:
    """Compute exact pure-Q S^3 Hyperspheric epistemic integration metrics from EPISTEMIC_WEB_INDEX JSON."""
    require_ok(type(data) is dict, "BAD_INDEX_ROOT", "EPISTEMIC_WEB_INDEX must be a dict")
    node_count = check_nonneg_int(data.get("node_count"), "node_count")
    cross_edges = check_nonneg_int(data.get("total_cross_org_edges"), "total_cross_org_edges")
    hist_edges = check_nonneg_int(data.get("total_historical_edges"), "total_historical_edges")
    op_tax = check_nonneg_int(data.get("operator_taxonomy_count"), "operator_taxonomy_count")
    obs_tax = check_nonneg_int(data.get("obstruction_taxonomy_count"), "obstruction_taxonomy_count")
    org_counts = data.get("org_counts")
    bridge_matrix = data.get("cross_org_bridge_matrix")
    idx_sha = data.get("index_sha256")
    require_ok(type(org_counts) is dict and len(org_counts) >= 1, "BAD_ORG_COUNTS", "org_counts must be non-empty dict")
    require_ok(type(bridge_matrix) is dict, "BAD_BRIDGE_MATRIX", "cross_org_bridge_matrix must be dict")
    require_ok(type(idx_sha) is str and len(idx_sha) == 64, "BAD_INDEX_SHA", "index_sha256 must be 64-char hex")

    n_orgs = len(org_counts)
    max_org_pairs = (n_orgs * (n_orgs - 1)) // 2
    active_org_pairs = sum(1 for v in bridge_matrix.values() if type(v) is int and v > 0)

    hist_share = Fraction(hist_edges, cross_edges) if cross_edges > 0 else Fraction(0, 1)
    bridge_density = Fraction(active_org_pairs, max_org_pairs) if max_org_pairs > 0 else Fraction(0, 1)
    mean_cross_deg = Fraction(cross_edges, node_count) if node_count > 0 else Fraction(0, 1)

    return {
        "index_sha256": idx_sha,
        "node_count": node_count,
        "total_cross_org_edges": cross_edges,
        "total_historical_edges": hist_edges,
        "operator_taxonomy_count": op_tax,
        "obstruction_taxonomy_count": obs_tax,
        "org_bucket_count": n_orgs,
        "active_org_bridge_pairs": active_org_pairs,
        "max_org_bridge_pairs": max_org_pairs,
        "historical_interposition_share_q": frac_str(hist_share),
        "historical_interposition_share_pct": fmt_pct_tenths(hist_edges, cross_edges),
        "bridge_pair_density_q": frac_str(bridge_density),
        "bridge_pair_density_pct": fmt_pct_tenths(active_org_pairs, max_org_pairs),
        "mean_cross_org_degree_q": frac_str(mean_cross_deg),
    }


def summarize_swarm_board_and_members(
    board_lines: Sequence[str],
    members_obj: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Compute exact pure-Z poloidal vs toroidal board integration and active member counts."""
    total_msgs = 0
    poloidal_msgs = 0
    done_msgs = 0
    for line in board_lines:
        stripped = line.strip()
        if not stripped:
            continue
        try:
            rec = json.loads(stripped)
        except ValueError as exc:
            raise HypersphericHudError("BAD_BOARD_JSONL", f"Malformed board JSONL line: {exc}") from exc
        require_ok(type(rec) is dict, "BAD_BOARD_REC", "Board line must be JSON object")
        total_msgs += 1
        agent = str(rec.get("agent", ""))
        text = str(rec.get("text", ""))
        if agent in _POLOIDAL_AGENTS:
            poloidal_msgs += 1
        if "[done]" in text:
            done_msgs += 1

    members_total = 0
    members_working = 0
    if members_obj is not None:
        require_ok(type(members_obj) is dict, "BAD_MEMBERS_ROOT", "members.json must be dict")
        roster = members_obj.get("members", [])
        require_ok(type(roster) is list, "BAD_MEMBERS_LIST", "members field must be list")
        members_total = len(roster)
        members_working = sum(1 for m in roster if type(m) is dict and m.get("state") == "working")

    return {
        "board_messages": total_msgs,
        "poloidal_messages": poloidal_msgs,
        "done_messages": done_msgs,
        "poloidal_share_pct": fmt_pct_tenths(poloidal_msgs, total_msgs),
        "members_total": members_total,
        "members_working": members_working,
    }


def inspect_contention_hook(data: Optional[Dict[str, Any]]) -> Dict[str, Any]:
    """Validate optional Track S128 HostContentionSentinel receipt (zero uncontrolled energy claims)."""
    if data is None:
        return {"status": "not_provided", "contended": False, "power_band": "unknown"}
    validate_no_floats_or_energy_claims(data)
    require_ok(type(data) is dict, "BAD_CONTENTION_ROOT", "Contention receipt must be dict")
    env = data.get("environment", data)
    require_ok(type(env) is dict, "BAD_CONTENTION_ENV", "Contention environment must be dict")
    contended = env.get("contended")
    require_ok(type(contended) is bool, "BAD_CONTENDED_FLAG", "contended flag must be bool")
    band = env.get("power_band", "unknown")
    require_ok(type(band) is str, "BAD_POWER_BAND", "power_band must be str")
    return {
        "status": "wired",
        "contended": contended,
        "power_band": band,
        "energy_policy": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
    }


def inspect_rag_sqlite_hook(db_path: Optional[Path]) -> Dict[str, Any]:
    """Read-only probe for optional Track S146 epistemic_rag.sqlite database."""
    if db_path is None:
        return {"status": "not_wired_yet", "tables": 0, "nodes_rows": 0, "edges_rows": 0}
    _check_safe_path(db_path, "rag_db")
    if not db_path.is_file():
        return {"status": "missing_db", "tables": 0, "nodes_rows": 0, "edges_rows": 0}
    uri = f"file:{db_path.resolve()}?mode=ro"
    try:
        conn = sqlite3.connect(uri, uri=True)
        try:
            cur = conn.cursor()
            tables = {row[0] for row in cur.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()}
            n_nodes = int(cur.execute("SELECT COUNT(*) FROM nodes").fetchone()[0]) if "nodes" in tables else 0
            n_edges = int(cur.execute("SELECT COUNT(*) FROM edges").fetchone()[0]) if "edges" in tables else 0
        finally:
            conn.close()
    except sqlite3.Error as exc:
        raise HypersphericHudError("BAD_RAG_SQLITE", f"Failed reading RAG sqlite: {exc}") from exc
    return {"status": "wired", "tables": len(tables), "nodes_rows": n_nodes, "edges_rows": n_edges}


def build_hud_snapshot(
    web_index_data: Dict[str, Any],
    *,
    board_lines: Sequence[str] = (),
    members_obj: Optional[Dict[str, Any]] = None,
    contention_data: Optional[Dict[str, Any]] = None,
    rag_db_path: Optional[Path] = None,
    captured_unix_s: int = 0,
) -> Dict[str, Any]:
    """Build deterministic zero-float S^3 Hyperspheric HUD snapshot with canonical snapshot_sha256."""
    ts = check_nonneg_int(captured_unix_s, "captured_unix_s")
    web_summary = summarize_epistemic_web_index(web_index_data)
    swarm_summary = summarize_swarm_board_and_members(board_lines, members_obj)
    contention_summary = inspect_contention_hook(contention_data)
    rag_summary = inspect_rag_sqlite_hook(rag_db_path)

    payload: Dict[str, Any] = {
        "schema": SCHEMA_S148_HUD,
        "prereg_w19_sha256": PREREG_W19_SHA256,
        "zero_floats": True,
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "hyperspheric_web": web_summary,
        "swarm_dynamics": swarm_summary,
        "contention_hook": contention_summary,
        "rag_hook": rag_summary,
    }
    snap_sha = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    snap = dict(payload)
    snap["captured_unix_s"] = ts
    snap["snapshot_sha256"] = snap_sha
    validate_hud_snapshot(snap)
    return snap


def validate_hud_snapshot(snap: Any) -> None:
    """Fail-closed validation of HUD snapshot payload and snapshot_sha256 (excluding captured_unix_s)."""
    validate_no_floats_or_energy_claims(snap)
    require_ok(type(snap) is dict, "BAD_SNAP_ROOT", "HUD snapshot must be dict")
    req = (
        "schema",
        "prereg_w19_sha256",
        "zero_floats",
        "energy_power_status",
        "hyperspheric_web",
        "swarm_dynamics",
        "contention_hook",
        "rag_hook",
        "captured_unix_s",
        "snapshot_sha256",
    )
    for k in req:
        require_ok(k in snap, "MISSING_KEY", f"Missing key {k}")
    require_ok(snap["schema"] == SCHEMA_S148_HUD, "BAD_SCHEMA", "HUD schema mismatch")
    require_ok(snap["prereg_w19_sha256"] == PREREG_W19_SHA256, "BAD_PREREG", "PREREG-W19 SHA mismatch")
    require_ok(snap["zero_floats"] is True, "BAD_ZERO_FLOATS", "zero_floats must be True")
    require_ok(snap["energy_power_status"] == "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "BAD_ENERGY_STATUS", "Invalid energy policy status")
    check_nonneg_int(snap["captured_unix_s"], "captured_unix_s")
    payload = {k: snap[k] for k in snap if k not in ("captured_unix_s", "snapshot_sha256")}
    exp_sha = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    got_sha = snap["snapshot_sha256"]
    require_ok(type(got_sha) is str and hmac.compare_digest(got_sha, exp_sha), "SNAP_SHA_MISMATCH", "snapshot_sha256 mismatch")


def render_screenpad_panel(snap: Dict[str, Any]) -> str:
    """Compact deterministic 3840x1100 ScreenPad Plus summary view."""
    validate_hud_snapshot(snap)
    w = snap["hyperspheric_web"]
    s = snap["swarm_dynamics"]
    c = snap["contention_hook"]
    r = snap["rag_hook"]
    lines = [
        f"ALETHEION S^3 HYPERSPHERIC HUD | sha={snap['snapshot_sha256'][:12]}",
        f"WEB: nodes={w['node_count']} cross_edges={w['total_cross_org_edges']} hist_edges={w['total_historical_edges']} ({w['historical_interposition_share_pct']}) bridges={w['active_org_bridge_pairs']}/{w['max_org_bridge_pairs']} ({w['bridge_pair_density_pct']})",
        f"SWARM: msgs={s['board_messages']} poloidal={s['poloidal_messages']} ({s['poloidal_share_pct']}) done={s['done_messages']} working={s['members_working']}/{s['members_total']}",
        f"HOOKS: contention={c['status']}(contended={c['contended']},band={c['power_band']}) | rag={r['status']}(nodes={r['nodes_rows']},edges={r['edges_rows']})",
    ]
    return "\n".join(lines) + "\n"


def run_selftest() -> Dict[str, Any]:
    """Deterministic offline pure-Z/Q self-test (no external filesystem dependencies)."""
    sample_web = {
        "index_sha256": "d54db9b15efd517f8f990c97731bcbe179a62af42c5e2dd8b51552af414ef001",
        "node_count": 777,
        "total_cross_org_edges": 64951,
        "total_historical_edges": 29227,
        "operator_taxonomy_count": 24,
        "obstruction_taxonomy_count": 10,
        "org_counts": {"Foundation-0": 100, "Moissanite-Labs": 50, "historical_corpus": 200},
        "cross_org_bridge_matrix": {"a": 10, "b": 20, "c": 30},
    }
    sample_board = [
        json.dumps({"agent": "session-cartographer", "text": "[done] pass 53"}),
        json.dumps({"agent": "bio-geometry", "text": "[done] S138"}),
    ]
    sample_members = {"members": [{"name": "bio-geometry", "state": "working"}, {"name": "peer-weaver", "state": "waiting"}]}
    sample_cont = {"environment": {"contended": False, "power_band": "quiet_ac"}}
    return build_hud_snapshot(
        sample_web,
        board_lines=sample_board,
        members_obj=sample_members,
        contention_data=sample_cont,
        captured_unix_s=0,
    )


def _load_json_file(path: Path, label: str) -> Any:
    _check_safe_path(path, label)
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError, RecursionError) as exc:
        raise HypersphericHudError("READ_OR_JSON_ERR", f"{label}: {exc}") from exc


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S148 Pure-Q S^3 Hyperspheric Epistemic HUD")
    parser.add_argument("--self-test", action="store_true", help="Run deterministic offline self-test (default)")
    parser.add_argument("--once", action="store_true", help="Emit single snapshot from --web-index")
    parser.add_argument("--json", action="store_true", dest="as_json", help="Emit canonical JSON")
    parser.add_argument("--screenpad", action="store_true", help="Emit compact ScreenPad Plus text panel")
    parser.add_argument("--web-index", type=Path, default=None, help="Path to EPISTEMIC_WEB_INDEX.json")
    parser.add_argument("--board", type=Path, default=None, help="Optional path to board.jsonl")
    parser.add_argument("--members", type=Path, default=None, help="Optional path to members.json")
    parser.add_argument("--contention-json", type=Path, default=None, help="Optional Track S128 contention receipt JSON")
    parser.add_argument("--rag-db", type=Path, default=None, help="Optional Track S146 epistemic_rag.sqlite path")
    parser.add_argument("--live-clock", action="store_true", help="Stamp live wall-clock unix seconds instead of deterministic 0")
    args = parser.parse_args(argv)
    try:
        if args.once and args.web_index is not None:
            web_data = _load_json_file(args.web_index, "web_index")
            board_lines: List[str] = []
            if args.board is not None:
                _check_safe_path(args.board, "board")
                board_lines = args.board.read_text(encoding="utf-8").splitlines()
            members_data = _load_json_file(args.members, "members") if args.members is not None else None
            cont_data = _load_json_file(args.contention_json, "contention") if args.contention_json is not None else None
            snap = build_hud_snapshot(
                web_data,
                board_lines=board_lines,
                members_obj=members_data,
                contention_data=cont_data,
                rag_db_path=args.rag_db,
                captured_unix_s=int(time.time()) if args.live_clock else 0,
            )
        else:
            snap = run_selftest()
        if args.screenpad:
            sys.stdout.write(render_screenpad_panel(snap))
        else:
            sys.stdout.write(json.dumps(snap, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n")
        return 0
    except (HypersphericHudError, OSError) as exc:
        sys.stderr.write(f"ERROR: {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
