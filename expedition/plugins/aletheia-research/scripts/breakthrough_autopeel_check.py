#!/usr/bin/env python3
"""
`scripts/breakthrough_autopeel_check.py`: Aletheia `LPI-108` / `LPI-160` SOP-27 Why-Peel Trigger.

Every newly landed `N1`/`N2`/`B2+` breakthrough must be followed by SOP-27 Recursive Why-Peeling
(L0->L5), LPI-95 5-Lens Neighbor Excavation (U-1..U-5), an exact-Q verifier and an LPI-103
target-repo `FUTURE_BACK_UNLOCKS.md` WITHOUT the PI having to ask. This script detects
breakthrough receipts that have no Why-Peel treatise yet and nudges the agent exactly once.
Unexpected results also require SOP-25 x SOP-27 peeling and the four-test false-bedrock sieve.
Stage-1 verdict JSON, summaries and existing receipt formats are checked for surprise markers.
Surprise debt has its own cluster ID and requires a fresh SOP27_WHY_PEEL or FALSE_BEDROCK_PEEL
companion. The hook prompts for the sieve; file detection does not certify a bedrock proof.

Modes:
  --scan [--json] [--strict]       Read-only summary of peeled vs unpeeled breakthroughs
                                   (exit 0; with --strict exit 1 when any are unpeeled).
  --mark-peeled CID [--treatise P] Record a cluster as peeled in the state file.
  --hook posttool                  `PostToolUse` (`run_command|write_file`): if the finished tool
                                   call touched breakthrough-shaped files, queue newly detected
                                   unpeeled breakthroughs as `pending`. Always prints `{}`:
                                   agy's PostToolUse contract only accepts `{}`/`overwriteResult`,
                                   so the message itself is delivered by the next PreInvocation.
  --hook preinvocation             `PreInvocation`: emits one `injectSteps` systemMessage for
                                   unpeeled breakthroughs not yet alerted, deduplicated by
                                   `(cluster_id, artifact_sha256[:12])` -> fires at most ONCE per
                                   breakthrough artifact. Silent for subagent/worker roles.

Detection (deterministic):
  Candidates: `*_receipt.txt`, `*_CERT.json`, `*_REPORT.md`, `FULL_PAPER_DOSSIER.md` under the root
  (depth <= 3, mtime within --lookback-hours, default 72). A candidate is a breakthrough iff it
  carries a strong marker (`VERDICT=N1|N2`, JSON `"verdict": "N1..."`, `N1 exact`, `N1 candidate`,
  `PROMOTE_TO_STAGE2`, `TIER=B2..B4`) OR `STATUS=PASS` together with `CERT_SHA256=` /
  `TOP_PURE_INIT_LEAN_TARGETS=`, and is not packaging/PR/PDF/audit noise (`PR_URL=` content or
  `pr_receipt`, `sop26_`, `palomar_`, `persist_`, `baseten_`, `aletheia_corpus`, ... path tokens).
  Cluster id = first directory under the root, or the receipt stem for root-level files.
  Peeled iff the state file marks it, or a `*WHY_PEEL*.md` / `COMPANION_AND_KMS_ANALYSIS.md`
  exists in the cluster directory, or a root-level Why-Peel treatise names the cluster.

Stdlib-only, zero bare asserts, zero home literals, fail-open (`{}` on any error, hard 1.2 s scan
budget), atomic `O_EXCL` + `os.replace` state writes, R4-parity across `-I -B`, `-I -O -B`,
`-I -B -W error`.

This runs before every model call, so two things keep it cheap: `autopeel_memo.json` (next to the
state file) remembers how each unchanged file was classified, and state updates hold a lock only
while they re-read, change and write the state, never during the scan.
"""
from __future__ import annotations

from contextlib import contextmanager
from datetime import datetime, timezone
import fcntl
import hashlib
from itertools import chain
import json
import os
from pathlib import Path
import re
import select
import stat
import sys
import time

TYPE_CHECKING = False  # `typing` costs ~2 ms per hook call and is only needed by type checkers.
if TYPE_CHECKING:
    from typing import Any, Iterable, Iterator, Sequence


SCHEMA_VERSION = "aletheia.plugin.breakthrough_autopeel.v1"
STATE_SCHEMA = "aletheia.autopeel_state.v1"
ENV_ROOT = "ALETHEIA_AUTOPEEL_ROOT"
ENV_STATE = "ALETHEIA_AUTOPEEL_STATE"
ENV_ROLE = "ALETHEIA_AUTOPEEL_ROLE"

SURPRISE_BASELINE_UTC = "2026-12-19T04:00:00Z"
SURPRISE_BASELINE_TS = datetime.fromisoformat(SURPRISE_BASELINE_UTC).timestamp()
DEFAULT_LOOKBACK_HOURS = 72.0
MAX_DEPTH = 3
SCAN_BUDGET_S = 1.2
MAX_READ_BYTES = 98_304
MAX_HASH_BYTES = 4 * 1024 * 1024
MAX_STATE_BYTES = 1_048_576
MAX_ALERTED = 4096
MAX_PER_MESSAGE = 3
MEMO_SCHEMA = "aletheia.autopeel_memo.v1"
MAX_MEMO_BYTES = 4 * 1024 * 1024
MEMO_RACY_NS = 2_000_000_000  # A file this fresh may change again without its mtime moving.
STATE_LOCK_WAIT_S = 1.0

_CID_RE = re.compile(r"\A[A-Za-z0-9._-]{1,128}\Z")
_ISO_Z_RE = re.compile(r"\A\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ\Z")
_CID_SANITIZE_RE = re.compile(r"[^A-Za-z0-9._-]+")
_STEM_SUFFIX_RE = re.compile(r"(?:_receipt|_CERT|_REPORT)\Z", re.IGNORECASE)

# (label, case-folded literal prefilter, regex): the literal gate keeps scans O(bytes) fast.
_STRONG_MARKERS: tuple[tuple[str, str, re.Pattern[str]], ...] = (
    ("VERDICT=N1/N2", "verdict", re.compile(r"\bVERDICT\s*=\s*N[12](?![0-9])")),
    ("verdict:N1/N2", "\"verdict\"", re.compile(r"\"verdict\"\s*:\s*\"N[12](?![0-9])", re.IGNORECASE)),
    ("N1 exact", "exact", re.compile(r"\bN1[ _-]exact\b", re.IGNORECASE)),
    ("N1 candidate", "candidate", re.compile(r"\bN1[ _-]candidate\b", re.IGNORECASE)),
    (
        "N1/N2 claim",
        "n",
        re.compile(
            r"\bN[12]\s+(?:PROVED|DISPROVED|SHARPENED|SHARP|local|breakthrough|theorem|bound|wall|obstruction|unlock)\b",
            re.IGNORECASE,
        ),
    ),
    ("PROMOTE_TO_STAGE2", "promote_to_stage2", re.compile(r"\bPROMOTE_TO_STAGE2\b")),
    ("TIER=B2+", "=", re.compile(r"\b(?:BREAKTHROUGH_)?(?:TIER|VERDICT)\s*=\s*B[2-4]\b")),
)
_PASS_RE = re.compile(r"\b(STATUS|VERIFY_3X_I)\s*[:=]\s*PASS\b")
_PASS_COMPANION_RE = re.compile(r"\b(CERT_SHA256|TOP_PURE_INIT_LEAN_TARGETS)\s*[:=]")
_NEG_CONTENT = ("PR_URL=",)
_NEG_PATH_TOKENS = (
    "pr_receipt",
    "sop26_",
    "palomar_",
    "persist_",
    "baseten_",
    "aletheia_corpus",
    "autopeel",
    "auto_sop27",
    "pdf_layout",
    "_pdf_",
    "audit_",
    "why_peel",
    "summary_housekeeping",
    "future_back_unlocks",
)
_SKIP_DIRS = frozenset({".git", ".lake", "node_modules", "__pycache__", ".venv", "venv", ".cache"})
_RELEVANT_ARG_RE = re.compile(
    r"_receipt\.txt|_CERT\.json|_REPORT\.md|REPORT_[^/\s]+\.md|FULL_PAPER_DOSSIER|WHY_PEEL|COMPANION_AND_KMS|scratch"
    r"|STAGE1_[^/\s]*VERDICT[^/\s]*\.json|SUMMARY_[^/\s]+\.md|FALSE_BEDROCK_PEEL",
    re.IGNORECASE,
)
_PATH_ARG_KEYS = ("targetfile", "absolutepath", "path", "file_path", "filepath", "target_file")
_EMERGENCE_HEADING_RE = re.compile(
    r"^#{1,4}\s+.*(?:\bN[12]\s+(?:theorem|emergence|breakthrough|proved|disproved|unlock|sharp|local|finite)"
    r"|\b(?:new|brand-new|fifth|organic)\s+(?:N[12]|braid|emergence)\b)",
    re.IGNORECASE | re.MULTILINE,
)
_EMERGENCE_THEOREM_RE = re.compile(
    r"^(?:>\s*)?(?:#{1,4}\s+|\*\*)?(?:Theorem|Proposition|Corollary)\s+[A-Z0-9]+[\.:]",
    re.IGNORECASE | re.MULTILINE,
)
_EMERGENCE_LAW4_BULLET_RE = re.compile(
    r"^\s*[-*]\s+\*\*N[12]\b(?![^\n]*\bnone\b)",
    re.IGNORECASE | re.MULTILINE,
)
_EMERGENCE_BRACKET_RE = re.compile(r"\[N[12]\b[^\]]*\]")
_EMERGENCE_EXPLICIT_RE = re.compile(
    r"(?:<!--\s*SOP27-EMERGENCE\s*:|SECOND_ORDER_EMERGENCE\s*:)\s*(?!NONE\b)\S+",
    re.IGNORECASE,
)
_BEDROCK_STOP_RE = re.compile(
    r"(?:<!--\s*SOP27-BEDROCK\s*:\s*STOP\s*-->|SECOND_ORDER_EMERGENCE\s*:\s*NONE\b)",
    re.IGNORECASE,
)
_TERMINAL_PEEL_RE = re.compile(r"(?:_D2|_DEPTH2|_EMERGENCE)(?=\.md\Z)", re.IGNORECASE)
_PEEL_NOISE_TOKENS = ("sop26_", "palomar_", "aletheia_corpus", "autopeel", "auto_sop27")
_STAGE1_VERDICT_RE = re.compile(r"STAGE1_.*VERDICT.*\.json\Z", re.IGNORECASE)
_SUMMARY_RE = re.compile(r"SUMMARY_.+\.md\Z", re.IGNORECASE)
_SURPRISE_RE = re.compile(
    r"(?<![A-Za-z0-9])(?:FALSIFIED|KILLED|PARTIAL|SURPRISE|ANOMALY|MISMATCH|UNEXPECTED|"
    r"FALSE[_ -]BEDROCK(?:[_ -]SUSPECT)?|KILL[_ -]GATE[_ -]TRIPPED|STALLED[_ -]WALL)(?![A-Za-z0-9])",
    re.IGNORECASE,
)
_KILL_RE = re.compile(r"(?<![A-Za-z0-9_])KILL\b(?![ _-]GATES?\b)", re.IGNORECASE)
_CAVEAT_RE = re.compile(r"\bCAVEATS?\b", re.IGNORECASE)
_FAIL_VERDICT_RE = re.compile(r"\AFAIL(?:ED|URE)?(?![A-Za-z0-9])", re.IGNORECASE)


def _peel_text_flags(ptxt: str) -> list[bool]:
    """Text-only facts about a peel treatise: `[explicit second-order marker, N1/N2 emergence shape]`."""
    if _BEDROCK_STOP_RE.search(ptxt):
        return [False, False]
    return [
        _EMERGENCE_EXPLICIT_RE.search(ptxt) is not None,
        any(rx.search(ptxt) for rx in (
            _EMERGENCE_HEADING_RE, _EMERGENCE_THEOREM_RE, _EMERGENCE_LAW4_BULLET_RE, _EMERGENCE_BRACKET_RE,
        )),
    ]


def _peel_emergence_markers(path: Path, flags: Sequence[bool], peel_mtime: float) -> list[str]:
    """Second-order breakthroughs inside a non-terminal peel treatise."""
    explicit, emergent = flags
    hits = ["SECOND_ORDER_EXPLICIT"] if explicit else []
    if not emergent:
        return hits
    hits.append("SECOND_ORDER_N1_EMERGENCE")
    try:
        with os.scandir(path.parent) as it:
            certs = sorted(
                (e.stat(follow_symlinks=False).st_mtime, e.name)
                for e in it if e.name.endswith("_CERT.json") and e.is_file(follow_symlinks=False)
            )
    except OSError:
        certs = []
    if len(certs) >= 2 and any(
        mt >= certs[0][0] + 10.0 and peel_mtime - 900.0 <= mt <= peel_mtime + 60.0 for mt, _ in certs[1:]
    ):
        hits.append("SECOND_ORDER_CERT_MINTED")
    return hits


TRIGGER_TEMPLATE = (
    "[ALETHEIA AUTO-SOP27 TRIGGER] Unpeeled breakthrough detected: {cid} ({artifact}). "
    "Automatically launch SOP-27 Recursive Why-Peeling (L0->L5) + LPI-95 5-Lens Neighbor Excavation "
    "(U-1..U-5) + exact-Q verifier + LPI-103 target-repo FUTURE_BACK_UNLOCKS.md without waiting for PI prompt."
)
SURPRISE_TRIGGER_TEMPLATE = (
    "[ALETHEIA AUTO-SOP27 SURPRISE/FALSE-BEDROCK TRIGGER] Unpeeled unexpected result: {cid} ({artifact}). "
    "Immediately apply SOP-25 x SOP-27 recursive Why-Peeling and the four-test false-bedrock sieve: "
    "T1 prototype/capacity/bug split, T2 basis/metric/representation swap, T3 dual/quotient/inversion flip, "
    "T4 explicit true-bedrock certificate. Without T4 tag FALSE_BEDROCK_SUSPECT and keep peeling. "
    "Record the tested layers and certificate or open boundary in SOP27_WHY_PEEL_*.md or FALSE_BEDROCK_PEEL_*.md "
    "in the cluster, without waiting for PI prompt."
)


# ---------------------------------------------------------------------------
# Paths & small helpers
# ---------------------------------------------------------------------------

def default_root() -> Path:
    env = os.environ.get(ENV_ROOT, "").strip()
    return Path(env).expanduser() if env else Path.home() / "Projects" / "expedition" / "scratch"


def default_state_path() -> Path:
    env = os.environ.get(ENV_STATE, "").strip()
    return Path(env).expanduser() if env else Path.home() / ".cache" / "aletheia-state" / "autopeel_state.json"


def _display(path: Path) -> str:
    """Render a path without leaking the absolute home prefix."""
    try:
        return "~/" + path.relative_to(Path.home()).as_posix()
    except ValueError:
        return path.as_posix()


def _iso(ts: float) -> str:
    return datetime.fromtimestamp(ts, tz=timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _now_iso() -> str:
    return _iso(time.time())


def sanitize_cluster_id(raw: str) -> str:
    cid = _CID_SANITIZE_RE.sub("_", raw).strip("._-")[:128]
    return cid or "root"


def _is_candidate_name(name: str) -> bool:
    return (
        name.endswith("_receipt.txt")
        or name.endswith("_CERT.json")
        or name.endswith("_REPORT.md")
        or (name.startswith("REPORT_") and name.endswith(".md"))
        or name == "FULL_PAPER_DOSSIER.md"
        or bool(_STAGE1_VERDICT_RE.fullmatch(name))
        or bool(_SUMMARY_RE.fullmatch(name))
    )


def _is_peel_name(name: str) -> bool:
    return name.endswith(".md") and ("WHY_PEEL" in name.upper() or name == "COMPANION_AND_KMS_ANALYSIS.md")


def _is_surprise_peel_name(name: str) -> bool:
    return name.upper().startswith(("SOP27_WHY_PEEL_", "FALSE_BEDROCK_PEEL_")) and name.lower().endswith(".md")


def _is_terminal_peel_name(name: str) -> bool:
    return _is_peel_name(name) and bool(_TERMINAL_PEEL_RE.search(name))


def _parse_iso_ts(raw: Any) -> float | None:
    if not isinstance(raw, str) or not _ISO_Z_RE.match(raw):
        return None
    try:
        return datetime.fromisoformat(raw).timestamp()
    except ValueError:
        return None


def _path_is_noise(rel_posix: str) -> bool:
    low = rel_posix.lower()
    return any(tok in low for tok in _NEG_PATH_TOKENS)


def _read_head(path: Path, limit: int = MAX_READ_BYTES) -> str | None:
    try:
        flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_CLOEXEC", 0)
        fd = os.open(str(path), flags)
        try:
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode):
                return None
            data = os.read(fd, limit)
        finally:
            os.close(fd)
        return data.decode("utf-8", "replace")
    except OSError:
        return None


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    try:
        flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_CLOEXEC", 0)
        fd = os.open(str(path), flags)
        with os.fdopen(fd, "rb") as handle:
            remaining = MAX_HASH_BYTES
            while remaining > 0:
                chunk = handle.read(min(65536, remaining))
                if not chunk:
                    break
                h.update(chunk)
                remaining -= len(chunk)
    except OSError:
        return "0" * 64
    return h.hexdigest()


def classify_text(text: str) -> list[str]:
    """Return breakthrough markers found in `text` (empty list -> not a breakthrough)."""
    if any(neg in text for neg in _NEG_CONTENT):
        return []
    low = text.lower()
    if (
        "n1" not in low
        and "n2" not in low
        and "stage2" not in low
        and "status" not in low
        and "verify_3x_i" not in low
        and "b2" not in low
        and "b3" not in low
        and "b4" not in low
    ):
        return []
    found = [label for label, lit, rx in _STRONG_MARKERS if lit in low and rx.search(text)]
    pass_match = _PASS_RE.search(text) if ("STATUS" in text or "VERIFY_3X_I" in text) else None
    if pass_match is not None:
        companions = sorted(set(_PASS_COMPANION_RE.findall(text)))
        if companions:
            found.append(f"{pass_match.group(1)}=PASS+" + "+".join(companions))
    return found


def classify_surprise(name: str, text: str) -> list[str]:
    """Detect result markers, ignoring JSON field names such as kill_gates."""
    if any(neg in text for neg in _NEG_CONTENT):
        return []
    found: set[str] = set()
    if name.lower().endswith(".json"):
        try:
            values = [json.loads(text)]
        except (ValueError, RecursionError):
            return []
        parts = []
        while values:
            value = values.pop()
            if isinstance(value, dict):
                values.extend(value.values())
                if _STAGE1_VERDICT_RE.fullmatch(name):
                    for key, result in value.items():
                        key = key.lower()
                        if key.endswith(("verdict", "status", "outcome", "result")) and isinstance(result, str):
                            if _FAIL_VERDICT_RE.match(result):
                                found.add("FAIL")
                        if key == "kill_gate_tripped" and result is True:
                            found.add("KILL_GATE_TRIPPED")
                        if key in ("overall_pass", "all_checks_pass") and result is False:
                            found.add("FAIL")
            elif isinstance(value, list):
                values.extend(value)
            elif isinstance(value, str):
                parts.append(value)
        text = "\n".join(parts)
    found.update(match.group().upper().replace("-", "_").replace(" ", "_") for match in _SURPRISE_RE.finditer(text))
    if _KILL_RE.search(text):
        found.add("KILL")
    if _SUMMARY_RE.fullmatch(name) and _CAVEAT_RE.search(text):
        found.add("CAVEAT")
    return sorted(found)


# ---------------------------------------------------------------------------
# Filesystem walk (bounded depth, no symlink following, hard time budget)
# ---------------------------------------------------------------------------

def _walk(root: Path, deadline: float) -> Iterable[tuple[Path, tuple[str, ...], os.stat_result]]:
    stack: list[tuple[str, tuple[str, ...]]] = [(str(root), ())]
    while stack:
        if time.monotonic() > deadline:
            return
        cur, rel = stack.pop()
        try:
            with os.scandir(cur) as it:
                entries = list(it)
        except OSError:
            continue
        descend = len(rel) + 1 < MAX_DEPTH
        for entry in entries:
            name = entry.name
            try:
                if entry.is_dir(follow_symlinks=False):
                    if descend and name not in _SKIP_DIRS and not name.startswith("."):
                        stack.append((entry.path, rel + (name,)))
                    continue
                # Every name below ends in one of these; most of scratch/ does not.
                if name[-5:].lower().endswith((".md", ".txt", ".json")) and (
                    _is_candidate_name(name) or _is_peel_name(name) or _is_surprise_peel_name(name)
                ) and entry.is_file(follow_symlinks=False):
                    yield Path(entry.path), rel + (name,), entry.stat(follow_symlinks=False)
            except OSError:
                continue


def cluster_for(rel_parts: Sequence[str]) -> str:
    if len(rel_parts) >= 2:
        if rel_parts[0].startswith("sprint_"):
            return sanitize_cluster_id("_".join(rel_parts[:2]))
        return sanitize_cluster_id(rel_parts[0])
    stem = rel_parts[0].rsplit(".", 1)[0]
    return sanitize_cluster_id(_STEM_SUFFIX_RE.sub("", stem))


def _find_peel_in_dir(
    cluster_dir: Path,
    deadline: float,
    *,
    min_mtime: float | None = None,
    exclude_rel: str | None = None,
    surprise: bool = False,
) -> str | None:
    stack: list[tuple[Path, int]] = [(cluster_dir, 0)]
    while stack:
        if time.monotonic() > deadline:
            return None
        cur, depth = stack.pop()
        try:
            with os.scandir(cur) as it:
                entries = list(it)
        except OSError:
            continue
        for entry in entries:
            if time.monotonic() > deadline:
                return None
            try:
                if entry.is_symlink():
                    continue
                is_peel = _is_surprise_peel_name(entry.name) if surprise else _is_peel_name(entry.name)
                if entry.is_file(follow_symlinks=False) and is_peel:
                    rel_hit = Path(entry.path).relative_to(cluster_dir).as_posix()
                    if exclude_rel is not None and rel_hit == exclude_rel:
                        continue
                    if min_mtime is not None:
                        st = entry.stat(follow_symlinks=False)
                        if st.st_mtime < min_mtime:
                            continue
                    return rel_hit
                if entry.is_dir(follow_symlinks=False) and depth + 1 < MAX_DEPTH and entry.name not in _SKIP_DIRS:
                    stack.append((Path(entry.path), depth + 1))
            except OSError:
                continue
    return None


# ---------------------------------------------------------------------------
# State file (atomic, symlink-safe, bounded)
# ---------------------------------------------------------------------------

def _empty_state() -> dict[str, Any]:
    return {"schema": STATE_SCHEMA, "peeled": {}, "alerted": {}, "pending": {}}


def load_state(path: Path) -> dict[str, Any]:
    state = _empty_state()
    try:
        flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_CLOEXEC", 0)
        fd = os.open(str(path), flags)
        try:
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode) or st.st_size > MAX_STATE_BYTES:
                return state
            raw = os.read(fd, MAX_STATE_BYTES).decode("utf-8", "replace")
        finally:
            os.close(fd)
        obj = json.loads(raw)
    except (OSError, ValueError):
        return state
    if not isinstance(obj, dict):
        return state
    for key in ("peeled", "alerted", "pending"):
        val = obj.get(key)
        if isinstance(val, dict):
            state[key] = {k: v for k, v in val.items() if isinstance(k, str)}
    return state


def save_state(path: Path, state: dict[str, Any]) -> bool:
    alerted = state.get("alerted", {})
    if isinstance(alerted, dict) and len(alerted) > MAX_ALERTED:
        keep = sorted(alerted.items(), key=lambda kv: float(kv[1]) if isinstance(kv[1], (int, float)) else 0.0)
        state["alerted"] = dict(keep[-MAX_ALERTED:])
    state["schema"] = STATE_SCHEMA
    parent = path.parent
    try:
        os.makedirs(parent, mode=0o700, exist_ok=True)
        pst = os.lstat(parent)
        if stat.S_ISLNK(pst.st_mode) or not stat.S_ISDIR(pst.st_mode):
            return False
        if path.is_symlink():
            path.unlink()
    except OSError:
        return False
    tmp = parent / f".{path.name}.{os.getpid()}.tmp"
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_CLOEXEC", 0)
    data = json.dumps(state, sort_keys=True, separators=(",", ":")).encode("utf-8")
    try:
        fd = os.open(str(tmp), flags, 0o600)
        try:
            os.write(fd, data)
        finally:
            os.close(fd)
        os.replace(tmp, path)
        return True
    except OSError:
        try:
            tmp.unlink(missing_ok=True)
        except OSError:
            pass
        return False


@contextmanager
def _state_lock(path: Path) -> Iterator[None]:
    """Serialise read-modify-write of the state file between concurrent hooks and `--mark-peeled`.

    Waits at most STATE_LOCK_WAIT_S and then carries on unlocked: a hook must never block a turn.
    """
    fd = -1
    try:
        os.makedirs(path.parent, mode=0o700, exist_ok=True)
        fd = os.open(path.parent / f".{path.name}.lock", os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
        deadline = time.monotonic() + STATE_LOCK_WAIT_S
        while True:
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                if time.monotonic() >= deadline:
                    break
                time.sleep(0.005)
    except OSError:
        pass
    try:
        yield
    finally:
        if fd >= 0:
            os.close(fd)


# ---------------------------------------------------------------------------
# Classification memo: what each file said, valid while the file is unchanged
# ---------------------------------------------------------------------------

class _Memo:
    """`rel path -> [identity, facts]`. Any edit to this script or to the file makes the entry stale."""

    def __init__(self, path: Path | None, root: Path) -> None:
        self.path = path
        self.old: dict[str, Any] = {}
        self.new: dict[str, Any] = {}
        self.misses = 0
        try:
            st = os.stat(__file__)
            self.tag = f"{MEMO_SCHEMA}|{st.st_mtime_ns}|{st.st_size}|{root}"
        except OSError:
            self.path = None
        if self.path is None:
            return
        try:
            fd = os.open(str(self.path), os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
            with os.fdopen(fd, "rb") as handle:
                obj = json.loads(handle.read(MAX_MEMO_BYTES))
            if obj["tag"] == self.tag and isinstance(obj["files"], dict):
                self.old = obj["files"]
        except (OSError, ValueError, KeyError, TypeError):
            pass

    def facts(self, rel: str, path: Path, st: os.stat_result, kind: str) -> dict[str, Any] | None:
        """Return the facts for `path`, reading it only when the memo has nothing current."""
        ident = [kind, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns]
        hit = self.old.get(rel)
        if isinstance(hit, list) and len(hit) == 2 and hit[0] == ident and isinstance(hit[1], dict):
            self.new[rel] = hit
            return hit[1]
        if kind == "peel":
            text = _read_head(path, 65536)
            if text is None:
                return None
            facts: dict[str, Any] = {"flags": _peel_text_flags(text)}
            relevant = any(facts["flags"])
        else:
            text = _read_head(path)
            if text is None:
                return None
            facts = {"markers": classify_text(text), "surprise": classify_surprise(path.name, text)}
            relevant = bool(facts["markers"] or facts["surprise"])
        if relevant:
            facts["sha12"] = _sha256_file(path)[:12]
        self.misses += 1
        if time.time_ns() - max(st.st_mtime_ns, st.st_ctime_ns) > MEMO_RACY_NS:
            self.new[rel] = [ident, facts]
        return facts

    def save(self) -> None:
        """Atomically replace the memo with the files seen by this scan (best effort)."""
        if self.path is None or (not self.misses and len(self.new) == len(self.old)):
            return
        tmp = self.path.parent / f".{self.path.name}.{os.getpid()}.tmp"
        try:
            os.makedirs(self.path.parent, mode=0o700, exist_ok=True)
            fd = os.open(str(tmp), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
            with os.fdopen(fd, "w", encoding="utf-8") as handle:
                json.dump({"tag": self.tag, "files": self.new}, handle, separators=(",", ":"))
            os.replace(tmp, self.path)
        except OSError:
            try:
                tmp.unlink(missing_ok=True)
            except OSError:
                pass


def memo_path_for(state_path: Path) -> Path:
    return state_path.with_name("autopeel_memo.json")


# ---------------------------------------------------------------------------
# Core scan (never writes state; writes the memo only with `save_memo`)
# ---------------------------------------------------------------------------

def scan(
    root: Path | None = None,
    *,
    state: dict[str, Any] | None = None,
    state_path: Path | None = None,
    lookback_hours: float = DEFAULT_LOOKBACK_HOURS,
    extra_paths: Sequence[Path] = (),
    now: float | None = None,
    budget_s: float = SCAN_BUDGET_S,
    include_historical_surprises: bool = False,
    memo_path: Path | None = None,
    save_memo: bool = False,
) -> dict[str, Any]:
    """Classify recent breakthroughs and surprises as peeled / unpeeled. Never writes state."""
    t0 = time.monotonic()
    deadline = t0 + budget_s
    root = (root or default_root()).expanduser()
    if state is None:
        state = load_state(state_path or default_state_path())
    now_ts = time.time() if now is None else now
    cutoff = now_ts - max(0.0, float(lookback_hours)) * 3600.0

    clusters: dict[str, dict[str, Any]] = {}
    root_peels: list[tuple[str, Path]] = []
    candidates = 0
    truncated = False

    items: list[tuple[Path, tuple[str, ...], os.stat_result]] = []
    try:
        root_ok = root.is_dir() and not root.is_symlink()
    except OSError:
        root_ok = False
    root_resolved = root.resolve() if root_ok else None
    seen: set[tuple[str, ...]] = set()
    for extra in extra_paths:
        if time.monotonic() > deadline:
            truncated = True
            break
        try:
            ep = Path(extra)
            if root_resolved is None or ep.is_symlink() or not ep.is_file():
                continue
            resolved = ep.resolve()
            rel = resolved.relative_to(root_resolved).parts
            if resolved != root_resolved.joinpath(*ep.absolute().relative_to(root.absolute()).parts):
                continue
            if rel and rel not in seen and _is_candidate_name(ep.name):
                items.append((ep, tuple(rel), ep.stat()))
                seen.add(rel)
        except (OSError, ValueError):
            continue

    memo = _Memo(memo_path, root)
    walked = (item for item in _walk(root, deadline) if item[1] not in seen) if root_ok else ()
    for path, rel, st in chain(items, walked):
        if time.monotonic() > deadline:
            truncated = True
            break
        name = rel[-1]
        if _is_peel_name(name) or _is_surprise_peel_name(name):
            if len(rel) == 1:
                root_peels.append((name, path))
            elif _is_peel_name(name) and st.st_mtime >= cutoff and not _is_terminal_peel_name(name):
                rel_posix = "/".join(rel)
                low_rel = rel_posix.lower()
                if not any(tok in low_rel for tok in _PEEL_NOISE_TOKENS):
                    facts = memo.facts(rel_posix, path, st, "peel")
                    em_markers = _peel_emergence_markers(path, facts["flags"], st.st_mtime) if facts else []
                    if facts and em_markers:
                        base_cid = cluster_for(rel)
                        em_cid = sanitize_cluster_id(f"{base_cid}__emergence")
                        rec = clusters.setdefault(
                            em_cid,
                            {
                                "cluster_id": em_cid,
                                "base_cid": base_cid,
                                "exclude_rel": "/".join(rel[1:]),
                                "artifacts": [],
                            },
                        )
                        rec["artifacts"].append({
                            "artifact": rel_posix,
                            "sha12": facts["sha12"],
                            "markers": em_markers,
                            "mtime": st.st_mtime,
                        })
            continue
        if st.st_mtime < cutoff:
            continue
        rel_posix = "/".join(rel)
        if _path_is_noise(rel_posix):
            continue
        candidates += 1
        if time.monotonic() > deadline:
            truncated = True
            break
        facts = memo.facts(rel_posix, path, st, "result")
        if facts is None:
            continue
        markers = facts["markers"]
        surprise_markers = facts["surprise"] if include_historical_surprises or st.st_mtime >= SURPRISE_BASELINE_TS else []
        if not markers and not surprise_markers:
            continue
        cid = cluster_for(rel)
        artifact = {
            "artifact": rel_posix,
            "sha12": facts["sha12"],
            "mtime": st.st_mtime,
        }
        if markers:
            rec = clusters.setdefault(cid, {"cluster_id": cid, "artifacts": []})
            rec["artifacts"].append({**artifact, "markers": markers})
        if surprise_markers:
            surprise_cid = f"{cid[:118]}__surprise"
            rec = clusters.setdefault(surprise_cid, {
                "cluster_id": surprise_cid, "surprise": True, "base_cid": cid,
                "artifacts": [],
            })
            rec["artifacts"].append({**artifact, "markers": surprise_markers})

    peeled_state = state.get("peeled", {}) if isinstance(state.get("peeled"), dict) else {}
    peeled: list[dict[str, Any]] = []
    unpeeled: list[dict[str, Any]] = []
    root_peel_heads: dict[str, str] = {}
    for cid in sorted(clusters):
        rec = clusters[cid]
        rec["artifacts"].sort(key=lambda a: (-a["mtime"], a["artifact"]))
        newest = rec["artifacts"][0]
        evidence: str | None = None
        surprise = rec.get("surprise", False)
        if cid in peeled_state:
            entry = peeled_state[cid]
            marked_ts = _parse_iso_ts(entry.get("marked_at")) if isinstance(entry, dict) else None
            if marked_ts is None or marked_ts + 5.0 >= newest["mtime"]:
                treatise = entry.get("treatise") if isinstance(entry, dict) else None
                evidence = f"state:{treatise}" if treatise else "state"
        if evidence is None and root_ok:
            dir_cid = rec.get("base_cid", cid)
            if surprise and "/" in newest["artifact"]:
                dir_cid = newest["artifact"].split("/", 1)[0]
            cdir = root / dir_cid
            try:
                if surprise and "/" in newest["artifact"]:
                    parent = (root / newest["artifact"]).parent
                    if parent != cdir:
                        hit = _find_peel_in_dir(parent, deadline, min_mtime=newest["mtime"], surprise=True)
                        if hit:
                            evidence = (parent / hit).relative_to(root).as_posix()
                if evidence is None and cdir.is_dir() and not cdir.is_symlink():
                    hit = _find_peel_in_dir(
                        cdir,
                        deadline,
                        min_mtime=newest["mtime"],
                        exclude_rel=rec.get("exclude_rel"),
                        surprise=surprise,
                    )
                    if hit:
                        evidence = f"{dir_cid}/{hit}"
            except OSError:
                pass
        if evidence is None and (surprise or "base_cid" not in rec):
            low = rec.get("base_cid", cid).lower()
            for pname, ppath in root_peels:
                if time.monotonic() > deadline:
                    truncated = True
                    break
                if not (_is_surprise_peel_name(pname) if surprise else _is_peel_name(pname)):
                    continue
                try:
                    if ppath.stat().st_mtime < newest["mtime"]:
                        continue
                except OSError:
                    continue
                # A root-level summary can share its topic with the companion filename.
                topic = low.removeprefix("summary_") if surprise else low
                if surprise and topic.startswith("stage1_"):
                    topic = topic.removeprefix("stage1_").removesuffix("_verdict")
                if low in pname.lower() or (surprise and pname.lower().endswith(f"_{topic}.md")):
                    evidence = pname
                    break
                if pname not in root_peel_heads:
                    root_peel_heads[pname] = (_read_head(ppath, 65536) or "").lower()
                if low in root_peel_heads[pname]:
                    evidence = pname
                    break
        summary = {
            "cluster_id": cid,
            "artifact": newest["artifact"],
            "sha12": newest["sha12"],
            "dedup_keys": sorted({f"{cid}|{a['sha12']}" for a in rec["artifacts"]}),
            "markers": newest["markers"],
            "mtime": _iso(newest["mtime"]),
            "artifact_count": len(rec["artifacts"]),
            "peel_evidence": evidence,
        }
        if surprise:
            summary["surprise"] = True
        (peeled if evidence else unpeeled).append(summary)

    truncated = truncated or time.monotonic() > deadline
    # A truncated walk saw only some files; keep the fuller memo already on disk.
    if save_memo and not truncated:
        memo.save()
    return {
        "schema": SCHEMA_VERSION,
        "root": _display(root),
        "root_exists": root_ok,
        "lookback_hours": float(lookback_hours),
        "candidates_scanned": candidates,
        "breakthrough_clusters": sum(not rec.get("surprise", False) for rec in clusters.values()),
        "surprise_clusters": sum(bool(rec.get("surprise", False)) for rec in clusters.values()),
        "peeled_count": len(peeled),
        "unpeeled_count": len(unpeeled),
        "peeled": peeled,
        "unpeeled": unpeeled,
        "truncated": truncated,
        "elapsed_ms": int((time.monotonic() - t0) * 1000),
    }


# ---------------------------------------------------------------------------
# Hooks
# ---------------------------------------------------------------------------

def _resolve_role(payload: dict[str, Any]) -> str:
    for env_key in (ENV_ROLE, "ALETHEIA_HYGIENE_ROLE"):
        val = os.environ.get(env_key, "").strip().lower()
        if val in ("coordinator", "worker", "root"):
            return val
    cid = payload.get("conversationId")
    tp = payload.get("transcriptPath")
    if not isinstance(cid, str) or not _CID_RE.match(cid) or not isinstance(tp, str) or not tp:
        return "root"
    try:
        brain_root = str(Path(tp).resolve().parent.parent.parent.parent)
        leaf = f"/.system_generated/subagents/{cid}.json"
        for name in os.listdir(brain_root):  # Thousands of conversations: plain strings, not Path objects.
            if os.path.isfile(f"{brain_root}/{name}{leaf}"):
                return "worker"
    except OSError:
        return "root"
    return "root"


def _tool_call(payload: dict[str, Any]) -> tuple[str, dict[str, Any]]:
    call = payload.get("toolCall")
    if not isinstance(call, dict):
        return "", {}
    name = call.get("name")
    args = call.get("args")
    return (name if isinstance(name, str) else ""), (args if isinstance(args, dict) else {})


def handle_posttool(payload: dict[str, Any], *, root: Path | None = None, state_path: Path | None = None) -> dict[str, Any]:
    """Queue newly written unpeeled breakthroughs as `pending`; always returns `{}`."""
    name, args = _tool_call(payload)
    if name not in ("run_command", "write_file", "write_to_file", "replace_file_content", "multi_replace_file_content"):
        return {}
    try:
        blob = json.dumps(args, ensure_ascii=False)[:65536]
    except (TypeError, ValueError):
        return {}
    if not _RELEVANT_ARG_RE.search(blob):
        return {}
    extra: list[Path] = []
    for key, val in args.items():
        if isinstance(key, str) and key.lower() in _PATH_ARG_KEYS and isinstance(val, str) and val:
            extra.append(Path(val).expanduser())
    sp = state_path or default_state_path()
    before = load_state(sp)
    res = scan(root, state=before, extra_paths=extra, memo_path=memo_path_for(sp), save_memo=True)
    if res["truncated"]:
        return {}

    def queue(state: dict[str, Any]) -> bool:
        pending = state["pending"]
        changed = False
        for item in _still_unpeeled(res["unpeeled"], before, state):
            for key in item["dedup_keys"]:
                if key not in state["alerted"] and key not in pending:
                    pending[key] = {"cluster_id": item["cluster_id"], "artifact": item["artifact"], "ts": time.time()}
                    if item.get("surprise"):
                        pending[key]["surprise"] = True
                    changed = True
        return changed

    if queue(before):  # Nothing new against the snapshot means nothing to write: skip the lock.
        with _state_lock(sp):
            state = load_state(sp)
            if queue(state):
                save_state(sp, state)
    return {}


def _still_unpeeled(items: list[dict[str, Any]], before: dict[str, Any], now: dict[str, Any]) -> list[dict[str, Any]]:
    """Drop clusters that another process marked peeled while this one was scanning."""
    return [it for it in items if now["peeled"].get(it["cluster_id"]) == before["peeled"].get(it["cluster_id"])]


def handle_preinvocation(
    payload: dict[str, Any], *, root: Path | None = None, state_path: Path | None = None
) -> dict[str, Any]:
    """Emit one `[ALETHEIA AUTO-SOP27 TRIGGER]` systemMessage per unalerted unpeeled breakthrough."""
    if _resolve_role(payload) == "worker":
        return {}
    sp = state_path or default_state_path()
    before = load_state(sp)
    # Recheck deep surprise artifacts before firing queued alerts, including newly landed companions.
    scan_root = (root or default_root()).expanduser()
    extra = [scan_root / val["artifact"] for val in before["pending"].values()
             if isinstance(val, dict) and val.get("surprise") and isinstance(val.get("artifact"), str)]
    res = scan(scan_root, state=before, extra_paths=extra, memo_path=memo_path_for(sp), save_memo=True)
    if res["truncated"]:
        return {}
    # Choose what to fire from the state as it is now, so two sessions cannot both announce one artifact.
    with _state_lock(sp):
        state = load_state(sp)
        res["unpeeled"] = _still_unpeeled(res["unpeeled"], before, state)
        out, changed = _fire_alerts(res, state)
        if changed:
            save_state(sp, state)
    return out


def _fire_alerts(res: dict[str, Any], state: dict[str, Any]) -> tuple[dict[str, Any], bool]:
    """Build the one-shot message for new alerts and record them in `state`; returns (hook output, state changed)."""
    alerted: dict[str, Any] = state["alerted"]
    pending: dict[str, Any] = state["pending"]
    changed = False

    peeled_ids = {p["cluster_id"] for p in res["peeled"]}
    for key in [k for k, v in pending.items() if isinstance(v, dict) and v.get("cluster_id") in peeled_ids]:
        pending.pop(key, None)
        changed = True

    fire: list[dict[str, Any]] = []
    for item in res["unpeeled"]:
        fresh = [k for k in item["dedup_keys"] if k not in alerted]
        if fresh:
            fire.append({**item, "fresh_keys": fresh})

    # Pending items found via deep paths (beyond MAX_DEPTH) that the root walk may not see.
    seen_ids = {it["cluster_id"] for it in res["unpeeled"]} | peeled_ids
    for key, val in sorted(pending.items()):
        if key in alerted or not isinstance(val, dict):
            continue
        cid = val.get("cluster_id")
        if not isinstance(cid, str) or cid in seen_ids or cid in state["peeled"] or val.get("surprise"):
            continue
        fire.append({"cluster_id": cid, "artifact": str(val.get("artifact", "?")), "fresh_keys": [key]})
        seen_ids.add(cid)

    out: dict[str, Any] = {}
    if fire:
        now_ts = time.time()
        batch = fire[:MAX_PER_MESSAGE]
        lines = [(SURPRISE_TRIGGER_TEMPLATE if it.get("surprise") else TRIGGER_TEMPLATE).format(
            cid=it["cluster_id"], artifact=it["artifact"]) for it in batch]
        if len(fire) > len(batch):
            lines.append(f"(+{len(fire) - len(batch)} more unpeeled breakthrough(s) queued for the next invocation.)")
        if any(not it.get("surprise") for it in batch):
            lines.append(
                "When the treatise lands (SOP27_WHY_PEEL_*.md in the cluster dir), clear with: "
                "python3 -I -B ./scripts/breakthrough_autopeel_check.py --mark-peeled <cluster_id> --treatise <path>"
            )
        out = {"injectSteps": [{"systemMessage": {"systemMessage": "\n".join(lines)}}]}
        for it in batch:
            for key in it["fresh_keys"]:
                alerted[key] = now_ts
                pending.pop(key, None)
        changed = True
    return out, changed


def _read_stdin_json(timeout_s: float = 0.5) -> dict[str, Any] | None:
    try:
        if not sys.stdin.isatty():
            ready, _, _ = select.select([sys.stdin], [], [], timeout_s)
            if not ready:
                return None
        raw = sys.stdin.read()
        if not raw.strip():
            return None
        obj = json.loads(raw)
        return obj if isinstance(obj, dict) else None
    except Exception:
        return None


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def mark_peeled(cluster_id: str, treatise: str | None, state_path: Path) -> dict[str, Any]:
    if not _CID_RE.match(cluster_id):
        return {"schema": SCHEMA_VERSION, "ok": False, "error": "invalid cluster_id (allowed: [A-Za-z0-9._-]{1,128})"}
    tval: str | None = None
    if treatise:
        tp = Path(treatise).expanduser()
        tval = _display(tp.resolve()) if tp.exists() else treatise
    with _state_lock(state_path):
        state = load_state(state_path)
        state["peeled"][cluster_id] = {"marked_at": _now_iso(), "treatise": tval}
        for key in [k for k, v in state["pending"].items() if isinstance(v, dict) and v.get("cluster_id") == cluster_id]:
            state["pending"].pop(key, None)
        ok = save_state(state_path, state)
    return {"schema": SCHEMA_VERSION, "ok": ok, "cluster_id": cluster_id, "treatise": tval, "state": _display(state_path)}


def _print_text_summary(res: dict[str, Any]) -> None:
    print(
        f"[autopeel] root={res['root']} lookback={res['lookback_hours']:g}h candidates={res['candidates_scanned']} "
        f"breakthroughs={res['breakthrough_clusters']} peeled={res['peeled_count']} unpeeled={res['unpeeled_count']} "
        f"surprises={res['surprise_clusters']} "
        f"({res['elapsed_ms']} ms{', TRUNCATED' if res['truncated'] else ''})"
    )
    for item in res["unpeeled"]:
        print(f"  UNPEELED {item['cluster_id']}: {item['artifact']} [{', '.join(item['markers'])}] sha12={item['sha12']}")
    for item in res["peeled"]:
        print(f"  peeled   {item['cluster_id']}: {item['artifact']} <- {item['peel_evidence']}")


def _run_hook(kind: str, root: Path | None, state_path: Path) -> int:
    out: dict[str, Any] = {}
    try:
        payload = _read_stdin_json()
        if payload is not None:
            if kind == "posttool":
                handle_posttool(payload, root=root, state_path=state_path)
            else:
                out = handle_preinvocation(payload, root=root, state_path=state_path)
    except Exception:
        out = {}
    sys.stdout.write(json.dumps(out, separators=(",", ":")) + "\n")
    sys.stdout.flush()
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    args_in = sys.argv[1:] if argv is None else list(argv)
    if len(args_in) == 2 and args_in[0] == "--hook" and args_in[1] in ("posttool", "preinvocation"):
        return _run_hook(args_in[1], None, default_state_path())  # Hot path: skip the argparse import.
    import argparse

    parser = argparse.ArgumentParser(description="Aletheia LPI-108 automated SOP-27 Why-Peel breakthrough trigger.")
    parser.add_argument("--hook", choices=("posttool", "preinvocation"), default=None, help="Run as agy hook (stdin JSON)")
    parser.add_argument("--scan", action="store_true", help="Read-only peeled/unpeeled summary")
    parser.add_argument("--json", action="store_true", help="JSON output for --scan")
    parser.add_argument("--strict", action="store_true", help="With --scan: exit 1 when unpeeled breakthroughs exist")
    parser.add_argument("--mark-peeled", metavar="CLUSTER_ID", default=None, help="Mark a cluster as peeled")
    parser.add_argument("--treatise", default=None, help="Treatise path recorded with --mark-peeled")
    parser.add_argument("--root", default=None, help=f"Scan root (default: ${ENV_ROOT} or ~/Projects/expedition/scratch)")
    parser.add_argument("--state", default=None, help=f"State file (default: ${ENV_STATE} or ~/.cache/aletheia-state/autopeel_state.json)")
    parser.add_argument("--lookback-hours", type=float, default=DEFAULT_LOOKBACK_HOURS)
    parser.add_argument("--include-historical-surprises", action="store_true", help="Include surprises before the baseline (still subject to lookback)")
    args = parser.parse_args(args_in)

    root = Path(args.root).expanduser() if args.root else None
    state_path = Path(args.state).expanduser() if args.state else default_state_path()

    if args.hook is not None:
        return _run_hook(args.hook, root, state_path)

    if args.mark_peeled is not None:
        res = mark_peeled(args.mark_peeled, args.treatise, state_path)
        sys.stdout.write(json.dumps(res, sort_keys=True) + "\n")
        return 0 if res["ok"] else 1

    if args.scan:
        res = scan(root, state_path=state_path, lookback_hours=args.lookback_hours,
                   include_historical_surprises=args.include_historical_surprises, memo_path=memo_path_for(state_path))
        if args.json:
            sys.stdout.write(json.dumps(res, indent=2, sort_keys=True) + "\n")
        else:
            _print_text_summary(res)
        return 1 if (args.strict and res["unpeeled_count"] > 0) else 0

    sys.stdout.write(json.dumps({"schema": SCHEMA_VERSION, "error": "no mode specified"}, sort_keys=True) + "\n")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
