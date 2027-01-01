#!/usr/bin/env python3
"""100% non-LLM deterministic Kaizen mechanical sync (LPI-315 / SOP-8 / SOP-21 / SOP-26).

    python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py \
        [--expedition DIR] [--mark-savant-sweep RECEIPT] [--dry-run] [--skip-corpus] [--force-corpus] [--push] [--full-verify]
        [--delta-manifest-out PATH] [--since ISO8601] [--no-net]

Zero LLM tokens burned on deterministic plumbing. Order of work:

1. Write the delta manifest (files, commits, PRs, inbox items, and board messages
   since the previous watermark), pin `cartography/kaizen_watermark.json`, and
   print a summary. The fresh `kaizen-delta` worker (`profiles/kaizen-ephemeral.md`)
   can start while the slow steps below are still running.
2. Run `epistemic_health_check.py`, `crystal_formula_check.py`, `aletheia diagnose`,
   and `breakthrough_autopeel_check.py --scan`; rebuild WebIdx/RAG only when stale.
3. Compile + verify `aletheia-corpus` (3 flag modes, `sha256sum -c`, scrub receipt).
   `--full-verify` adds the compiler's own `--full-verify`, which ignores its cache and
   reads every byte, and its `--self-test`.
   `--push` commits and pushes only when every one of those gates passed.
   Without `--push`, the corpus step is skipped unless `--force-corpus` is given, so a
   non-push sync never dirties `aletheia-corpus` after writing the delta manifest.
4. Pin `last_corpus_sha` and print a `<=12`-line receipt.

The canonical manifest is always written next to the watermark, so
`delta_manifest_path` always resolves; `--delta-manifest-out` adds a second copy.
`--dry-run` writes nothing. Every subprocess is time-boxed inside one wall-clock
budget. Exit codes: 0 ok, 1 a write/corpus/push step failed, 2 bad usage or failed
self-test, 75 another sync holds the lock. Health-check findings are advisory: they
show in the receipt and do not change the exit code. Stdlib-only, no assert statements.
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import datetime as _dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys
import tempfile
import time
from typing import Any

SAVANT_CADENCE = 10
SAVANT_SWEEP_COMMAND = "ext_worker_run.py --cli opencode --model opencode-go/subq-savant-1.5 --sweep-4m"
SCHEMA_WATERMARK = "aletheia.kaizen_watermark.v1"
SCHEMA_MANIFEST = "aletheia.kaizen_delta_manifest.v1"
SCHEMA_SELF_TEST = "aletheia.kaizen_mechanical_sync.self_test.v1"

PLUGIN_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_EXPEDITION = Path.home() / "Projects" / "expedition"
DEFAULT_BRAIN = Path.home() / ".gemini" / "antigravity-cli" / "brain"
DEFAULT_PROJECTS = Path.home() / "Projects"
VELOCITY_ENGINE = Path.home() / "Projects" / "expedition" / "publish" / "aletheia-s168-velocity-engine"
CORPUS_RELPATH = Path("publish/aletheia-corpus")
MANIFEST_RELPATH = "cartography/kaizen_delta_manifest.json"

# (label, checkouts under ~/Projects in order of preference, GitHub owner, GitHub name). A repo without a
# local checkout still gets its PR counts; its commit fields are then empty/None.
REPOS = (
    ("wc-opti", ("wc-opti",), "Foundation-0", "wc-opti"),
    ("wc-spec", ("wc-spec",), "Foundation-0", "wc-spec"),
    ("wc-showcase", ("wc-showcase",), "Foundation-0", "wc-showcase"),
    ("aletheia-corpus", ("expedition/publish/aletheia-corpus", "aletheia-corpus"), "Foundation-0", "aletheia-corpus"),
    ("transverse-interp", ("transverse-interp",), "Moissanite-Labs", "transverse-interp"),
    ("weft", ("weft", "expedition/repos/weft"), "Moissanite-Labs", "weft"),
    ("weft-loom", ("weft-loom", "expedition/repos/weft-loom", "expedition/publish/weft-loom"), "Moissanite-Labs", "weft-loom"),
    ("kernels", ("kernels", "expedition/repos/kernels"), "Moissanite-Labs", "kernels"),
    ("bayt-al-hikma", ("bayt-al-hikma", "expedition/repos/bayt-al-hikma", "expedition/publish/bayt-al-hikma"), "Foundation-0", "bayt-al-hikma"),
    ("quant", ("quant", "expedition/publish/quant", "siliquant"), "Moissanite-Labs", "quant"),
    ("siliconcordat", ("siliconcordat", "expedition/publish/siliconcordat", "expedition/symbiosis/repos/ml-siliconcordat"),
     "Moissanite-Labs", "siliconcordat"),
    ("definition", ("definition", "expedition/publish/definition", "expedition/repos/definition"), "Foundation-0", "definition"),
    ("f0", ("f0", "expedition/publish/f0", "expedition/repos/f0"), "Foundation-0", "f0"),
    ("quotient-lp-bounds", ("quotient-lp-bounds", "expedition/repos/quotient-lp-bounds"), "Foundation-0", "quotient-lp-bounds"),
    ("ramanujan", ("ramanujan", "expedition/repos/ramanujan", "expedition/publish/ramanujan"), "Foundation-0", "ramanujan"),
    ("math0", ("math0", "expedition/repos/math0"), "Foundation-0", "math0"),
    ("exact-obstructions", ("exact-obstructions", "expedition/repos/exact-obstructions", "expedition/publish/exact-obstructions"),
     "Foundation-0", "exact-obstructions"),
    ("counterfactual-harness", ("counterfactual-harness", "expedition/repos/counterfactual-harness", "expedition/publish/counterfactual-harness"),
     "Foundation-0", "counterfactual-harness"),
    ("continuum", ("continuum", "expedition/repos/continuum", "expedition/publish/continuum"), "Foundation-0", "continuum"),
    ("aletheia-s168-velocity-engine", ("expedition/publish/aletheia-s168-velocity-engine",), "Foundation-0", "aletheia"),
    ("grok-swarm", ("grok-swarm", "expedition/repos/grok-swarm"), "ahrazzle", "grok-swarm"),
    ("vibe-swarm", ("vibe-swarm", "expedition/repos/vibe-swarm"), "ahrazzle", "vibe-swarm"),
    ("physics0", ("physics0", "expedition/repos/physics0"), "Foundation-0", "physics0"),
    ("n0sys", ("n0sys", "expedition/repos/n0sys"), "n0sys", "n0sys"),
    ("diffusion", ("diffusion", "expedition/repos/diffusion"), "Moissanite-Labs", "diffusion"),
)
SCAN_DIRS = ("cartography", "verification", "scratch", "synthesis")
SELF_ARTIFACTS = (
    "cartography/kaizen_watermark.json",
    "cartography/kaizen_delta_manifest.json",
    "cartography/EPISTEMIC_WEB_INDEX.json",
    "cartography/EPISTEMIC_WEB_INDEX.md",
    "cartography/epistemic_rag.sqlite",
)
# Dependency/build trees: never research output, and millions of files under scratch/.
PRUNE_DIRS = frozenset(
    ("__pycache__", "node_modules", "site-packages", "build", "target", "dist", "vendor", "venv", "packages", "backups")
)
DELTA_EXCLUDED_DIRS = frozenset(("raw", "checkout"))
# Listed ahead of logs/data when the manifest has to be cut to MAX_MANIFEST_FILES.
PRIORITY_EXTS = (".md", ".tex", ".lean", ".py")
NOISE_DIRS = frozenset(("generated", "obj", "__pycache__", ".lake", ".build", "node_modules", "vibe_swarm_boards", "state", "raw_t0"))
NOISE_EXTS = frozenset((".log", ".o", ".a", ".so", ".bin", ".elf", ".pt", ".pth", ".safetensors", ".gguf"))
WEBIDX_INPUTS = (
    "cartography/frontier_portals.md",
    "cartography/EXPERIMENTATION_QUEUE.md",
    "cartography/PI_IDEAS_LEDGER.md",
    "cartography/PI_INBOX.jsonl",
    "cartography/CONVERGENCE_WEAVES.md",
    "cartography/KAIZEN_CHANGELOG.md",
    "cartography/RECOVERY_AND_CONVERGENCE_MAP.md",
    "cartography/crystals",
    "cartography/PHASE0_GENESIS_LOG.md",
    "verification/AUDIT_LOG.md",
)

MAX_LINES = 12
COLS = 160
WALL_BUDGET_S = 900.0
MIN_STEP_BUDGET_S = 25.0
MAX_SCAN_ENTRIES = 1_000_000
MAX_MANIFEST_FILES = 400
MAX_SHA_BYTES = 16 * 1024 * 1024
MAX_BOARD_MSGS = 40
MAX_COMMITS = 25
MAX_INBOX = 20
MAX_PRS = 20
MAX_DIR_ROWS = 25
EX_TEMPFAIL = 75
TIMEOUT_EPISTEMIC = 150.0
TIMEOUT_CRYSTAL = 90.0
TIMEOUT_DIAGNOSE = 40.0
TIMEOUT_AUTOPEEL = 90.0
TIMEOUT_WEBIDX = 420.0
TIMEOUT_RAG = 420.0
TIMEOUT_COMPILE = 600.0
TIMEOUT_VERIFY = 300.0
TIMEOUT_FULL_VERIFY = 600.0
TIMEOUT_SHA256 = 420.0
TIMEOUT_GIT = 8.0
TIMEOUT_GIT_WRITE = 240.0
TIMEOUT_PUSH = 180.0
_TS_RE = re.compile(r"^\d{4}-\d{2}-\d{2}[T ]\d{2}:\d{2}(:\d{2})?")


def _utc_now_iso() -> str:
    return _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _parse_iso_utc(ts: str) -> float | None:
    raw = (ts or "").strip()
    if not raw or not _TS_RE.match(raw):
        return None
    candidate = raw.replace(" ", "T", 1)
    try:
        parsed = _dt.datetime.fromisoformat(candidate)
    except ValueError:
        return None
    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=_dt.timezone.utc)
    try:
        return parsed.timestamp()
    except (OverflowError, OSError, ValueError):
        return None


def _sha_file(path: Path, max_bytes: int = MAX_SHA_BYTES) -> str:
    h = hashlib.sha256()
    try:
        with path.open("rb") as handle:
            while True:
                chunk = handle.read(1 << 20)
                if not chunk:
                    break
                h.update(chunk)
                if handle.tell() > max_bytes:
                    return "big"
        return h.hexdigest()
    except OSError:
        return "n/a"


def _run(argv: list[str], timeout: float, cwd: str | None = None, env: dict[str, str] | None = None) -> tuple[int, str, float]:
    """Return (rc, stdout, seconds); rc=-1 on spawn failure or timeout. Kills the whole process group on timeout."""
    started = time.monotonic()
    try:
        with subprocess.Popen(
            argv,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            cwd=cwd,
            env=env,
            start_new_session=True,
        ) as proc:
            try:
                out, _ = proc.communicate(timeout=max(1.0, timeout))
            except BaseException as exc:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except OSError:
                    pass
                proc.communicate()
                if isinstance(exc, subprocess.TimeoutExpired):
                    return -1, "", time.monotonic() - started
                raise
            return proc.returncode, out.decode("utf-8", "replace"), time.monotonic() - started
    except OSError:
        return -1, "", time.monotonic() - started


def _parse_json_object(text: str) -> dict[str, Any] | None:
    try:
        obj = json.loads(text[text.index("{"): text.rindex("}") + 1])
    except ValueError:
        return None
    return obj if isinstance(obj, dict) else None


def _git_env() -> dict[str, str]:
    env = {k: v for k, v in os.environ.items() if k not in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE")}
    env["GIT_CONFIG_NOSYSTEM"] = "1"
    return env


def _load_json_bounded(path: Path, max_bytes: int = 8 * 1024 * 1024) -> dict[str, Any]:
    try:
        with path.open("rb") as handle:
            raw = handle.read(max_bytes)
    except OSError:
        return {}
    try:
        obj = json.loads(raw.decode("utf-8", "replace"))
    except ValueError:
        return {}
    return obj if isinstance(obj, dict) else {}


def _atomic_write_bytes(path: Path, payload: bytes) -> bool:
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        fd, tmp_name = tempfile.mkstemp(prefix=".kms_", dir=str(path.parent))
        try:
            try:
                mode = stat.S_IMODE(path.stat().st_mode)
            except OSError:
                mode = 0o644
            with os.fdopen(fd, "wb") as handle:
                handle.write(payload)
                os.fchmod(handle.fileno(), mode)
            os.replace(tmp_name, path)
        except BaseException:
            try:
                os.unlink(tmp_name)
            except OSError:
                pass
            raise
        return True
    except OSError:
        return False


# ---------------------------------------------------------------- watermark ---

def load_watermark(exp: Path) -> dict[str, Any]:
    return _load_json_bounded(exp / "cartography" / "kaizen_watermark.json")


def _savant_count(wm: dict[str, Any]) -> int:
    count = wm.get("compactions_since_savant_sweep", 0)
    return count if type(count) is int and count >= 0 else 0


def savant_sweep_status(wm: dict[str, Any]) -> str:
    count = _savant_count(wm)
    cadence = wm.get("savant_sweep_cadence_compactions", SAVANT_CADENCE)
    if type(cadence) is not int or cadence <= 0:
        cadence = SAVANT_CADENCE
    if count >= cadence:
        return f"[SAVANT-SWEEP-DUE] {count}/{cadence} -> run {SAVANT_SWEEP_COMMAND}"
    last = wm.get("last_savant_sweep_utc")
    return f"savant_sweep: {count}/{cadence} (last={last or 'n/a'})"


def mark_savant_sweep(exp: Path, receipt: Path, *, dry_run: bool) -> int:
    digest = _sha_file(receipt)
    if len(digest) != 64:
        print(f"ERROR[SAVANT_RECEIPT]: unable to hash {receipt}", file=sys.stderr)
        return 2
    if not dry_run and not pin_watermark(exp, {
        "last_savant_sweep_utc": _utc_now_iso(),
        "last_savant_sweep_sha256": digest,
        "compactions_since_savant_sweep": 0,
        "savant_sweep_cadence_compactions": SAVANT_CADENCE,
    }):
        print("ERROR[SAVANT_WATERMARK]: pin failed", file=sys.stderr)
        return 1
    print(savant_sweep_status(load_watermark(exp)))
    return 0


def _manifest_cursor(exp: Path) -> dict[str, Any]:
    """Cursor fields of the last canonical manifest.

    `kaizen_session_scanner.py --advance` keeps the `last_*` fields pinned here, but older copies of it
    dropped them, so the manifest doubles as their backup.
    """
    prev = _load_json_bounded(exp / MANIFEST_RELPATH)
    return prev if prev.get("schema") == SCHEMA_MANIFEST else {}


def resolve_since(exp: Path, wm: dict[str, Any], override: str | None) -> tuple[str, float, str]:
    if override:
        epoch = _parse_iso_utc(override)
        if epoch is None:
            raise ValueError(f"--since is not an ISO8601 timestamp: {override!r}")
        return override.strip(), epoch, "override"
    for val, source in (
        (wm.get("last_compaction_utc"), "last_compaction_utc"),
        (_manifest_cursor(exp).get("generated_utc"), "previous_manifest"),
        (wm.get("last_event_timestamp"), "last_event_timestamp"),
    ):
        if isinstance(val, str):
            epoch = _parse_iso_utc(val)
            if epoch is not None:
                return val, epoch, source
    return "1970-01-01T00:00:00Z", 0.0, "epoch"


def resolve_board_seq(exp: Path, wm: dict[str, Any]) -> int:
    for val in (wm.get("last_board_seq"), _manifest_cursor(exp).get("board_head_seq"), wm.get("board_seq")):
        if type(val) is int and val >= 0:
            return val
    return 0


def pin_watermark(exp: Path, fields: dict[str, Any]) -> bool:
    """Merge fields under the same directory lock used by the session scanner."""
    path = exp / "cartography" / "kaizen_watermark.json"
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        fd = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX)
            merged = load_watermark(exp)
            if not merged and path.exists():
                return False
            merged["schema"] = SCHEMA_WATERMARK
            for key in ("scan_count", "board_seq", "board_lines", "transcript_line", "transcript_step_index"):
                merged.setdefault(key, 0)
            merged.update(fields)
            payload = (json.dumps(merged, indent=2, sort_keys=True) + "\n").encode("utf-8")
            return _atomic_write_bytes(path, payload)
        finally:
            os.close(fd)
    except OSError:
        return False


# ------------------------------------------------------------ delta manifest ---

def scan_delta(exp: Path, since_epoch: float) -> tuple[list[tuple[float, int, str]], list[Path], bool]:
    """Return ([(mtime, size, relpath)], nested git checkouts, truncated) for files modified after `since_epoch`.

    Skip raw data and checkout trees. Keep Git roots for the unpushed commit report.
    """
    found: list[tuple[float, int, str]] = []
    checkouts: list[Path] = []
    scanned = 0
    stack = [str(exp / name) for name in SCAN_DIRS]
    prefix = len(str(exp)) + 1
    while stack:
        current = stack.pop()
        try:
            with os.scandir(current) as it:
                entries = list(it)
        except OSError:
            continue
        if any(entry.name == ".git" for entry in entries):
            checkouts.append(Path(current))
            continue
        for entry in entries:
            try:
                if entry.is_dir(follow_symlinks=False):
                    name = entry.name
                    if name.startswith(".") or name in PRUNE_DIRS:
                        continue
                    if name in DELTA_EXCLUDED_DIRS or (name.startswith("ship_") and name.endswith("_wt")):
                        checkout = Path(entry.path)
                        if (checkout / ".git").exists():
                            checkouts.append(checkout)
                        continue
                    stack.append(entry.path)
                    continue
                if not entry.is_file(follow_symlinks=False):
                    continue
                scanned += 1
                if scanned > MAX_SCAN_ENTRIES:
                    return found, checkouts, True
                st = entry.stat(follow_symlinks=False)
            except OSError:
                continue
            rel = entry.path[prefix:]
            if st.st_mtime > since_epoch and rel not in SELF_ARTIFACTS:
                found.append((st.st_mtime, int(st.st_size), rel))
    return found, checkouts, False


def describe_files(exp: Path, found: list[tuple[float, int, str]]) -> tuple[list[dict[str, Any]], dict[str, int]]:
    """Return (newest research-first rows capped at MAX_MANIFEST_FILES, counts by top two path parts for ALL files)."""
    by_dir: dict[str, int] = {}
    for _mtime, _size, rel in found:
        key = "/".join(rel.split("/")[:-1][:2])
        by_dir[key] = by_dir.get(key, 0) + 1
    top = dict(sorted(by_dir.items(), key=lambda kv: (-kv[1], kv[0]))[:MAX_DIR_ROWS])
    ranked = sorted(found, key=lambda row: (not row[2].endswith(PRIORITY_EXTS), -row[0], row[2]))
    rows = []
    for mtime, size, rel in ranked[:MAX_MANIFEST_FILES]:
        utc = _dt.datetime.fromtimestamp(mtime, _dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        rows.append({"path": rel, "mtime_utc": utc, "bytes": size, "sha10": _sha_file(exp / rel)[:10]})
    return rows, top


def _noise_file(exp: Path, row: tuple[float, int, str]) -> bool:
    _, size, rel = row
    path = Path(rel)
    if NOISE_DIRS.intersection(path.parts) or path.suffix.lower() in NOISE_EXTS:
        return True
    if not path.suffix and size > 1024 * 1024:
        try:
            with (exp / path).open("rb") as handle:
                return handle.read(4) == b"\x7fELF"
        except OSError:
            pass
    return False


def _repo_path(repo: Path, projects_dir: Path) -> str:
    try:
        return repo.relative_to(projects_dir).as_posix()
    except ValueError:
        return str(repo)


def collect_checkouts(exp: Path, checkouts: list[Path], no_net: bool = False, projects_dir: Path | None = None) -> list[dict[str, Any]]:
    """Count HEAD commits outside tracked remotes and locally available origin history."""
    env = _git_env()
    env["GIT_TERMINAL_PROMPT"] = "0"

    def ahead(repo: Path) -> int:
        git = ["git", "-C", str(repo), "-c", "core.fsmonitor=false"]
        count = [*git, "rev-list", "--ignore-missing", "--count", "HEAD", "--not", "--remotes"]
        rc, out, _dur = _run(count, TIMEOUT_GIT, env=env)
        local_count = int(out) if rc == 0 and out.strip().isdigit() else 0
        if not local_count or no_net:
            return local_count
        # Mirror clones and single-branch clones can lack tracking refs for published commits.
        rc, refs, _dur = _run([*git, "ls-remote", "--heads", "origin"], TIMEOUT_GIT, env=env)
        if rc != 0 or not refs:
            return local_count
        tips = sorted({line.split("\t", 1)[0] for line in refs.splitlines()})
        rc, out, _dur = _run([*count, *tips], TIMEOUT_GIT, env=env)
        return int(out) if rc == 0 and out.strip().isdigit() else local_count

    with ThreadPoolExecutor(max_workers=8) as pool:
        counts = list(pool.map(ahead, checkouts))
    rows = [{"path": _repo_path(repo, projects_dir or exp.parent), "unpushed": n} for repo, n in zip(checkouts, counts) if n]
    return sorted(rows, key=lambda row: (-row["unpushed"], row["path"]))


def collect_board(brain_dir: Path, last_seq: int) -> tuple[list[dict[str, Any]], int, int]:
    """Return (newest MAX_BOARD_MSGS messages after `last_seq`, total such messages, head seq) of the live board."""
    swarm: Path | None = None
    best_mtime = -1.0
    try:
        with os.scandir(brain_dir) as it:
            for entry in it:
                if not entry.is_dir(follow_symlinks=False):
                    continue
                cand = Path(entry.path) / ".system_generated" / "swarm"
                board = cand / "board.jsonl"
                try:
                    mt = board.stat(follow_symlinks=False).st_mtime
                except OSError:
                    continue
                if mt > best_mtime and board.is_file():
                    best_mtime = mt
                    swarm = cand
    except OSError:
        return [], 0, last_seq
    if swarm is None:
        return [], 0, last_seq
    board = swarm / "board.jsonl"
    try:
        size = board.stat().st_size
        with board.open("rb") as handle:
            handle.seek(max(0, size - 2 * 1024 * 1024))
            raw = handle.read(2 * 1024 * 1024)
    except OSError:
        return [], 0, last_seq
    entries: list[dict[str, Any]] = []
    for raw_line in raw.decode("utf-8", "replace").splitlines():
        line = raw_line.strip()
        if not line:
            continue
        try:
            obj = json.loads(line)
        except ValueError:
            continue
        if not isinstance(obj, dict):
            continue
        seq = obj.get("seq")
        if isinstance(seq, str) and seq.isdigit():
            seq = int(seq)
        if type(seq) is not int:
            continue
        entries.append(
            {
                "seq": seq,
                "agent": str(obj.get("agent", "?"))[:32],
                "time": str(obj.get("time", ""))[:20],
                "text": re.sub(r"\s+", " ", str(obj.get("text", "")))[:140],
            }
        )
    if not entries:
        return [], 0, last_seq
    head_seq = max(item["seq"] for item in entries)
    # A head below the cursor means a new conversation started its own board: everything on it is new.
    floor = last_seq if head_seq >= last_seq else -1
    fresh = sorted((item for item in entries if item["seq"] > floor), key=lambda item: item["seq"], reverse=True)
    return fresh[:MAX_BOARD_MSGS], len(fresh), head_seq


def _extract_inbox_text(obj: dict[str, Any]) -> str:
    for key in ("text", "pi_clause_summary", "title", "summary", "portal"):
        val = obj.get(key)
        if isinstance(val, str) and val.strip():
            return val.strip()
    portals = obj.get("portals")
    if isinstance(portals, list):
        parts = [str(item).strip() for item in portals if str(item).strip()]
        if parts:
            return " | ".join(parts)
    elif isinstance(portals, str) and portals.strip():
        return portals.strip()
    return ""


def collect_inbox(exp: Path, since_epoch: float) -> tuple[list[dict[str, Any]], int]:
    try:
        with (exp / "cartography" / "PI_INBOX.jsonl").open("rb") as handle:
            raw = handle.read(8 * 1024 * 1024)
    except OSError:
        return [], 0
    items: list[dict[str, Any]] = []
    for raw_line in raw.decode("utf-8", "replace").splitlines():
        line = raw_line.strip()
        if not line:
            continue
        try:
            obj = json.loads(line)
        except ValueError:
            continue
        if not isinstance(obj, dict):
            continue
        ts = str(obj.get("ts_utc") or obj.get("ts") or "")
        epoch = _parse_iso_utc(ts)
        if epoch is None or epoch <= since_epoch:
            continue
        items.append(
            {
                "id": str(obj.get("id", "?"))[:24],
                "status": str(obj.get("status", "?"))[:16],
                "ts_utc": ts,
                "text": re.sub(r"\s+", " ", _extract_inbox_text(obj))[:120],
            }
        )
    items.sort(key=lambda item: _parse_iso_utc(item["ts_utc"]) or 0.0, reverse=True)
    return items[:MAX_INBOX], len(items)


def _checkout(projects_dir: Path, rels: tuple[str, ...]) -> Path | None:
    return next((projects_dir / r for r in rels if (projects_dir / r / ".git").exists()), None)


def collect_dirty(projects_dir: Path) -> dict[str, int | None]:
    """Changed or untracked paths per repo, an untracked folder counting once. None = no checkout, or git failed."""
    env = _git_env()

    def one(rels: tuple[str, ...]) -> int | None:
        repo = _checkout(projects_dir, rels)
        if repo is None:
            return None
        # --no-optional-locks: never take index.lock from a session that is working in the checkout.
        rc, out, _dur = _run(["git", "--no-optional-locks", "-C", str(repo), "-c", "core.fsmonitor=false", "status", "--porcelain",
                              "--untracked-files=normal"], TIMEOUT_GIT, env=env)
        return len(out.splitlines()) if rc == 0 else None

    with ThreadPoolExecutor(max_workers=len(REPOS)) as pool:
        counts = list(pool.map(one, [rels for _label, rels, _owner, _gh in REPOS]))
    return {label: n for (label, _rels, _owner, _gh), n in zip(REPOS, counts)}


def collect_unpushed(repo: Path) -> dict[str, Any] | None:
    """Commits that no remote-tracking ref has, split so that no commit counts twice (None = git failed).

    `head` is what the checked-out commit holds, detached or not. `branches` maps every other local branch to the
    commits only it adds. `gone` is the part of those on branches whose upstream was deleted, which is what a
    squash-merged pull request leaves behind.
    """
    env = _git_env()
    base = ["git", "-C", str(repo), "-c", "core.fsmonitor=false"]
    rc, out, _dur = _run([*base, "rev-list", "--count", "HEAD", "--not", "--remotes"], TIMEOUT_GIT, env=env)
    rc2, refs, _dur2 = _run([*base, "log", "--no-color", "--format=%S", "--branches", "--not", "HEAD", "--remotes"], TIMEOUT_GIT, env=env)
    rc3, tracks, _dur3 = _run([*base, "for-each-ref", "--format=%(refname:lstrip=2) %(upstream:track)", "refs/heads"], TIMEOUT_GIT, env=env)
    if rc != 0 or rc2 != 0 or rc3 != 0 or not out.strip().isdigit():
        return None
    # For `--branches`, `%S` prints the branch name without `refs/heads/`, so `tracks` strips it too.
    gone = {ln.split(" ", 1)[0] for ln in tracks.splitlines() if ln.endswith(" [gone]")}
    counts = Counter(ln.strip() for ln in refs.splitlines() if ln.strip())
    return {
        "head": int(out),
        "branches": dict(sorted(counts.items())),
        "gone": sum(n for ref, n in counts.items() if ref in gone),
    }


def collect_commits(projects_dir: Path, since_epoch: float) -> tuple[dict[str, list[str]], dict[str, dict[str, Any] | None], int]:
    """Commits on any local branch since the watermark, and `collect_unpushed` per repo (None = repo missing)."""
    env = _git_env()
    since_arg = f"--since=@{int(since_epoch)}"

    def one(rels: tuple[str, ...]) -> tuple[list[str], dict[str, Any] | None, int]:
        repo = _checkout(projects_dir, rels)
        if repo is None:
            return [], None, 0
        base = ["git", "-C", str(repo), "-c", "core.fsmonitor=false"]
        rc, out, _dur = _run([*base, "log", "--no-color", "--branches", since_arg, "--pretty=format:%h %ad %s", "--date=short"], TIMEOUT_GIT, env=env)
        rows = [ln.strip()[:160] for ln in out.splitlines() if ln.strip()] if rc == 0 else []
        return rows[:MAX_COMMITS], collect_unpushed(repo), len(rows)

    with ThreadPoolExecutor(max_workers=len(REPOS)) as pool:
        results = list(pool.map(one, [rels for _label, rels, _owner, _gh in REPOS]))
    labels = [label for label, _rels, _owner, _gh in REPOS]
    return (
        {label: res[0] for label, res in zip(labels, results)},
        {label: res[1] for label, res in zip(labels, results)},
        sum(res[2] for res in results),
    )


def collect_prs(no_net: bool, since_epoch: float) -> tuple[dict[str, int], list[dict[str, Any]]] | None:
    """Return (open PR count per repo, PRs updated since the watermark), or None when offline."""
    if no_net:
        return None
    fields = " ".join(
        f'r{i}: repository(owner:"{owner}",name:"{gh_name}"){{open: pullRequests(states:OPEN){{totalCount}} '
        f"recent: pullRequests(first:{MAX_PRS},orderBy:{{field:UPDATED_AT,direction:DESC}}){{nodes{{number title state updatedAt}}}}}}"
        for i, (_lbl, _rels, owner, gh_name) in enumerate(REPOS)
    )
    _rc, out, _dur = _run(["gh", "api", "graphql", "-f", f"query=query {{ {fields} }}"], 12.0)
    root = (_parse_json_object(out) or {}).get("data")
    if not isinstance(root, dict):
        return None
    counts: dict[str, int] = {}
    recent: list[dict[str, Any]] = []
    for i, (label, _rels, _owner, _gh) in enumerate(REPOS):
        repo_obj = root.get(f"r{i}")
        if not isinstance(repo_obj, dict):
            continue
        counts[label] = int(repo_obj["open"]["totalCount"])
        for pr in repo_obj["recent"]["nodes"]:
            if (_parse_iso_utc(pr["updatedAt"]) or 0.0) > since_epoch:
                recent.append({"repo": label, "number": pr["number"], "state": pr["state"], "updated_utc": pr["updatedAt"], "title": pr["title"][:120]})
    recent.sort(key=lambda pr: pr["updated_utc"], reverse=True)
    return counts, recent


def build_manifest(
    exp: Path,
    brain_dir: Path,
    projects_dir: Path,
    utc: str,
    since: tuple[str, float, str],
    last_board_seq: int,
    no_net: bool,
) -> dict[str, Any]:
    since_ts, since_epoch, since_source = since
    with ThreadPoolExecutor(max_workers=3) as pool:
        f_prs = pool.submit(collect_prs, no_net, since_epoch)
        f_dirty = pool.submit(collect_dirty, projects_dir)
        f_commits = pool.submit(collect_commits, projects_dir, since_epoch)
        found, checkouts, scan_truncated = scan_delta(exp, since_epoch)
        filtered = [row for row in found if not _noise_file(exp, row)]
        files, by_dir = describe_files(exp, filtered)
        unpushed_checkouts = collect_checkouts(exp, checkouts, no_net=no_net, projects_dir=projects_dir)
        board_msgs, board_total, head_seq = collect_board(brain_dir, last_board_seq)
        inbox, inbox_total = collect_inbox(exp, since_epoch)
        commits, unpushed, commits_total = f_commits.result()
        prs = f_prs.result()
        dirty = f_dirty.result()
    return {
        "schema": SCHEMA_MANIFEST,
        "generated_utc": utc,
        "since_ts": since_ts,
        "since_source": since_source,
        "counts": {
            "new_files": len(found),
            "new_files_raw_count": len(found),
            "new_files_filtered_noise": len(found) - len(filtered),
            "new_commits": commits_total,
            "inbox_new": inbox_total,
            "board_messages": board_total,
            "open_prs": sum(prs[0].values()) if prs is not None else None,
            "prs_updated": len(prs[1]) if prs is not None else None,
            "dirty_files": sum(n or 0 for n in dirty.values()),
        },
        "new_files": files,
        "new_files_by_dir": by_dir,
        "new_files_truncated": scan_truncated or len(filtered) > len(files),
        "new_commits": commits,
        "head_unpushed": {label: row["head"] if row else None for label, row in unpushed.items()},
        "local_branch_unpushed": {label: sum(row["branches"].values()) if row else None for label, row in unpushed.items()},
        "local_branch_unpushed_gone": {label: row["gone"] if row else None for label, row in unpushed.items()},
        "unpushed_branches": {label: row["branches"] for label, row in unpushed.items() if row and row["branches"]},
        "unpushed_checkouts": unpushed_checkouts,
        "dirty_files": dirty,
        "dirty_repos": {_repo_path(repo, projects_dir): dirty[label] for label, rels, _owner, _gh in REPOS
                        if (repo := _checkout(projects_dir, rels)) is not None and dirty[label]},
        "open_prs": prs[0] if prs is not None else None,
        "prs_updated": prs[1] if prs is not None else None,
        "inbox_new": inbox,
        "board_messages": board_msgs,
        "board_head_seq": head_seq,
    }


# -------------------------------------------------------------------- checks ---

def _check(argv: list[str], timeout: float, env: dict[str, str] | None = None) -> tuple[dict[str, Any] | None, str, float]:
    """Return (JSON verdict or None, failure text, seconds). Nonzero exits still carry a verdict worth showing."""
    rc, out, dur = _run(argv, timeout, env=env)
    data = _parse_json_object(out)
    return data, f"FAIL(rc={rc},t={dur:.1f}s)", dur


def _check_epistemic(exp: Path) -> tuple[str, float]:
    data, fail, dur = _check(["python3", "-I", "-B", str(PLUGIN_ROOT / "scripts" / "epistemic_health_check.py"), "--json", "--expedition", str(exp)], TIMEOUT_EPISTEMIC)
    if data is None:
        return fail, dur
    return f"{str(data.get('overall_status', '?'))[:12]} a{data.get('alert_count', '?')}/w{data.get('warn_count', '?')}", dur


def _check_crystal(exp: Path) -> tuple[str, float]:
    data, fail, dur = _check(["python3", "-I", "-B", str(PLUGIN_ROOT / "scripts" / "crystal_formula_check.py"), "--json", "--expedition", str(exp)], TIMEOUT_CRYSTAL)
    if data is None:
        return fail, dur
    results = [r for r in data.get("results", []) if isinstance(r, dict)]
    ok_n = sum(1 for r in results if r.get("ok") is True)
    return f"{'OK' if data.get('ok') is True else 'WARN'}({ok_n}/{len(results)})", dur


def _check_diagnose(exp: Path) -> tuple[str, float]:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(VELOCITY_ENGINE)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    data, fail, dur = _check(["python3", "-B", "-m", "aletheia", "diagnose", "--check-sop12", "--check-law2b", "--json", str(exp)], TIMEOUT_DIAGNOSE, env=env)
    if data is None:
        return fail, dur
    return f"{str(data.get('overall_status', '?'))[:18]} h{data.get('health_score', '?')}", dur


def _check_autopeel(full_verify: bool) -> tuple[str, float]:
    argv = ["python3", "-I", "-B", str(PLUGIN_ROOT / "scripts" / "breakthrough_autopeel_check.py"), "--scan", "--json"]
    data, fail, dur = _check([*argv, "--strict"] if full_verify else argv, TIMEOUT_AUTOPEEL)
    if data is None:
        return fail, dur
    return f"unpeeled:{data.get('unpeeled_count', '?')}", dur


def run_checks(exp: Path, full_verify: bool) -> tuple[dict[str, str], dict[str, float]]:
    with ThreadPoolExecutor(max_workers=4) as pool:
        f_ep = pool.submit(_check_epistemic, exp)
        f_cr = pool.submit(_check_crystal, exp)
        f_dx = pool.submit(_check_diagnose, exp)
        f_ap = pool.submit(_check_autopeel, full_verify)
        ep, ep_t = f_ep.result()
        cr, cr_t = f_cr.result()
        dx, dx_t = f_dx.result()
        ap, ap_t = f_ap.result()
    return {"epistemic": ep, "crystal": cr, "diagnose": dx, "autopeel": ap}, {"ep": ep_t, "cr": cr_t, "dx": dx_t, "ap": ap_t}


# --------------------------------------------------------------- WebIdx/RAG ---

def _webidx_input_mtime(exp: Path) -> float:
    newest = 0.0
    for rel in WEBIDX_INPUTS:
        cand = exp / rel
        try:
            if cand.is_dir():
                with os.scandir(cand) as it:
                    for entry in it:
                        if entry.is_file(follow_symlinks=False):
                            newest = max(newest, entry.stat(follow_symlinks=False).st_mtime)
            else:
                newest = max(newest, cand.stat().st_mtime)
        except OSError:
            continue
    return newest


def webidx_rag_step(exp: Path, force: bool, dry_run: bool, deadline: float) -> tuple[str, float]:
    idx = exp / "cartography" / "EPISTEMIC_WEB_INDEX.json"
    rag = exp / "cartography" / "epistemic_rag.sqlite"

    def mtime(path: Path) -> float:
        try:
            return path.stat().st_mtime
        except OSError:
            return 0.0

    def state(path: Path, newer_than: float) -> str:
        age = (time.time() - mtime(path)) / 3600.0
        if mtime(path) == 0.0:
            return "missing"
        return f"{'fresh' if mtime(path) + 2.0 >= newer_than else 'STALE'} age={max(0.0, age):.1f}h"

    before = f"{state(idx, _webidx_input_mtime(exp))} | rag: {state(rag, mtime(idx))}"
    if not force and "STALE" not in before and "missing" not in before:
        return before, 0.0
    if dry_run:
        return f"{before} (--dry-run: not rebuilt)", 0.0
    left = deadline - time.monotonic()
    if left < MIN_STEP_BUDGET_S:
        return f"{before} (budget: not rebuilt)", 0.0
    rc, _out, web_t = _run(["python3", "-B", str(exp / "tools" / "epistemic_web_indexer.py"), "--hyperspheric-fold", "--no-gh"], min(TIMEOUT_WEBIDX, left), cwd=str(exp))
    if rc != 0:
        return f"rebuild FAIL(rc={rc}) | rag: not rebuilt", web_t
    rc, _out, rag_t = _run(["python3", "-B", str(exp / "tools" / "epistemic_rag_graph.py"), "--build"], min(TIMEOUT_RAG, deadline - time.monotonic()), cwd=str(exp))
    return f"rebuilt | rag: {'rebuilt' if rc == 0 else f'rebuild FAIL(rc={rc})'}", web_t + rag_t


# ------------------------------------------------------------------- corpus ---

def find_corpus(exp: Path, projects_dir: Path) -> Path | None:
    for cand in (exp / CORPUS_RELPATH, projects_dir / "aletheia-corpus"):
        if (cand / "tools" / "compile_aletheia_corpus.py").is_file():
            return cand
    return None


def corpus_digest(corpus: Path | None) -> str | None:
    digest = _sha_file(corpus / "SHA256SUMS") if corpus is not None else "n/a"
    return digest[:12] if len(digest) == 64 else None


def corpus_step(corpus: Path, push: bool, full_verify: bool, board_seq: int, deadline: float) -> tuple[dict[str, str], bool]:
    """Compile and verify the corpus, then push it if asked. Returns (receipt fields, all gates passed)."""
    result = {"compile": "n/a", "verify": "n/a", "sha256sum": "n/a", "live_secrets": "n/a", "privkeys_live": "n/a", "push": "off"}
    compiler = str((corpus / "tools" / "compile_aletheia_corpus.py").resolve())

    def step(argv: list[str], timeout: float) -> tuple[int, float]:
        rc, _out, dur = _run(argv, min(timeout, deadline - time.monotonic()), cwd=str(corpus))
        return rc, dur

    if deadline - time.monotonic() < MIN_STEP_BUDGET_S:
        result["compile"] = "skipped(budget)"
        return result, False
    rc, dur = step(["python3", "-I", "-B", compiler, "--include-torus"], TIMEOUT_COMPILE)
    result["compile"] = f"OK t={dur:.0f}s" if rc == 0 else f"FAIL(rc={rc})"
    if rc != 0:
        result["push"] = "HELD(compile)" if push else "off"
        return result, False
    verify_ok = sum(
        step(["python3", *flags, compiler, "--verify-only"], TIMEOUT_VERIFY)[0] == 0
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"])
    )
    result["verify"] = f"{verify_ok}/3"
    gates = verify_ok == 3
    if full_verify:  # The passes above trust the compiler's cache; this one reads every byte.
        rc, _dur = step(["python3", "-I", "-B", compiler, "--full-verify"], TIMEOUT_FULL_VERIFY)
        result["full"] = "OK" if rc == 0 else f"FAIL(rc={rc})"
        gates = gates and rc == 0
        rc, _dur = step(["python3", "-I", "-B", compiler, "--self-test"], TIMEOUT_VERIFY)
        result["self_test"] = "OK" if rc == 0 else f"FAIL(rc={rc})"
        gates = gates and rc == 0
    rc, _dur = step(["sha256sum", "-c", "--status", "SHA256SUMS"], TIMEOUT_SHA256)
    result["sha256sum"] = "OK" if rc == 0 else f"FAIL(rc={rc})"
    gates = gates and rc == 0
    receipt = _load_json_bounded(corpus / "SECRET_SCRUB_RECEIPT.json", 64 * 1024 * 1024)
    verified = receipt.get("post_scrub_verification")
    live = verified.get("live_secrets_remaining") if isinstance(verified, dict) else None
    scrub_ok = type(live) is int and live == 0 and verified.get("passed") is True
    # The receipt has one total across all rules, so it only speaks for private keys if that rule ran.
    keys_ok = scrub_ok and "private_key_block" in (receipt.get("rules_checked") or [])
    result["live_secrets"] = str(live) if type(live) is int else "n/a"
    result["privkeys_live"] = "0" if keys_ok else "n/a"
    gates = gates and keys_ok
    if push:
        result["push"] = push_corpus(corpus, board_seq) if gates else "HELD(gates)"
        gates = gates and result["push"] in ("pushed", "up-to-date")
    return result, gates


def push_corpus(corpus: Path, board_seq: int) -> str:
    """Commit and push the current topic branch. Never touches main, never forces."""
    env = _git_env()

    def git(*args: str, timeout: float = TIMEOUT_GIT_WRITE) -> tuple[int, str]:
        rc, out, _dur = _run(["git", "-C", str(corpus), "-c", "core.fsmonitor=false", *args], timeout, env=env)
        return rc, out.strip()

    rc, branch = git("symbolic-ref", "--short", "HEAD")
    if rc != 0 or branch in ("main", "master"):
        return f"HELD(branch={branch or 'detached'})"
    rc, dirty = git("status", "--porcelain")
    if rc != 0:
        return "FAIL(status)"
    # Someone may be mid-edit on the compiler itself; a data sync must not commit that for them.
    if git("status", "--porcelain", "--", "tools")[1]:
        return "HELD(tools/ has uncommitted edits)"
    if dirty:
        if git("add", "-A")[0] != 0:
            return "FAIL(add)"
        if git("commit", "-s", "-m", f"chore(corpus): kaizen mechanical sync (auto, seq={board_seq}, PRIV=0)")[0] != 0:
            return "FAIL(commit)"
    rc, ahead = git("rev-list", "--count", "HEAD", "--not", "--remotes")
    if rc == 0 and ahead == "0":
        return "up-to-date"
    return "pushed" if git("push", "origin", f"HEAD:refs/heads/{branch}")[0] == 0 else "FAIL(push)"


def conservation_status(exp: Path) -> str:
    """Measure conservation within a separate 400 ms read-only budget."""
    gate = PLUGIN_ROOT / "scripts" / "lossless_coverage_gate.py"
    sprint = exp / "scratch" / "sprint_dec24"
    try:
        result = subprocess.run(
            [sys.executable, "-I", "-B", str(gate), "telemetry", "--root", str(sprint)],
            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            text=True, timeout=0.4, check=True,
        )
    except (OSError, subprocess.SubprocessError):
        return "unavailable ledgers=unknown"
    status = result.stdout.strip()
    if re.fullmatch(r"(?:OK|DROPPED:[1-9][0-9]*|n/a|unavailable) ledgers=[0-9]+ unpaired=[0-9]+", status):
        return status
    return "unavailable ledgers=unknown"


# ------------------------------------------------------------------- receipt ---

def render_receipt(ns: argparse.Namespace, utc: str, manifest: dict[str, Any], manifest_state: str, checks: dict[str, str],
                   webidx: str, corpus: dict[str, str] | None, corpus_sha: str | None, watermark_state: str, runtime: str,
                   savant_status: str) -> str:
    counts = manifest["counts"]

    def flag(value: bool) -> str:
        return "T" if value else "F"

    def shown(value: int | None) -> str:
        return "n/a" if value is None else str(value)

    def total(key: str) -> int:
        return sum(n or 0 for n in manifest[key].values())

    checkouts = manifest["unpushed_checkouts"]
    dirty = sorted(((n, path) for path, n in manifest["dirty_repos"].items() if n), key=lambda row: (-row[0], row[1]))
    lines = [
        f"[kaizen-mechanical-sync] utc={utc} dry_run={flag(ns.dry_run)} skip_corpus={flag(ns.skip_corpus)} push={flag(ns.push)} "
        f"full_verify={flag(ns.full_verify)} net={flag(not ns.no_net)}",
        f"delta: new_files={counts['new_files']} raw={counts['new_files_raw_count']} noise={counts['new_files_filtered_noise']} new_commits={counts['new_commits']} inbox_new={counts['inbox_new']} "
        f"board_msgs={counts['board_messages']} since_ts={manifest['since_ts']} src={manifest['since_source']}",
        f"github: prs_updated={shown(counts['prs_updated'])} open_prs={shown(counts['open_prs'])} head_unpushed={total('head_unpushed')} "
        f"local_branch_unpushed={total('local_branch_unpushed')}(gone={total('local_branch_unpushed_gone')}) "
        f"unpushed_checkouts={len(checkouts)}({sum(row['unpushed'] for row in checkouts)} commits) " + " ".join(f"{row['path']}={row['unpushed']}" for row in checkouts),
        f"dirty: files={counts['dirty_files']} repos={len(dirty)} " + " ".join(f"{label}={n}" for n, label in dirty),
        f"manifest: {manifest_state} files_listed={len(manifest['new_files'])}/{counts['new_files']}",
        f"checks: epistemic={checks['epistemic']} crystal={checks['crystal']} diagnose={checks['diagnose']} autopeel={checks['autopeel']}",
        f"webidx: {webidx}",
        f"conservation={checks.get('conservation', 'n/a ledgers=unknown')}",
    ]
    if corpus is None:
        lines.append(f"corpus: skipped sha={corpus_sha or 'n/a'} (not verified this run)")
    else:
        lines.append("corpus: " + " ".join(f"{key}={value}" for key, value in corpus.items()) + f" sha={corpus_sha or 'n/a'}")
    lines.append(f"watermark: {watermark_state}")
    lines.append(savant_status)
    lines.append(f"runtime: {runtime}")
    # Repository paths must remain complete even when there are many checkouts.
    return "\n".join(line if line.startswith(("github:", "dirty:")) else line[:COLS] for line in lines[:MAX_LINES])


# ----------------------------------------------------------------- self-test ---

def _require(cond: bool, message: str) -> None:
    if not cond:
        raise ValueError(message)


def _self_test() -> dict[str, Any]:
    tree = ast.parse(Path(__file__).resolve().read_text(encoding="utf-8"))
    _require(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), "assert statement in source (stripped by -O)")
    _require(not any(isinstance(n, ast.ExceptHandler) and n.type is None for n in ast.walk(tree)), "bare except in source")
    with tempfile.TemporaryDirectory(prefix="kms_selftest_") as tmp_str:
        tmp = Path(tmp_str)
        exp = tmp / "exp"
        cart = exp / "cartography"
        cart.mkdir(parents=True)
        wm_path = cart / "kaizen_watermark.json"
        audits = {"A.md": {"sha256": "0" * 64, "size": 1}}
        wm: dict[str, Any] = {
            "schema": SCHEMA_WATERMARK, "scan_count": 3, "board_seq": 10, "board_lines": 10, "transcript_line": 5,
            "transcript_step_index": 5, "audit_files": audits, "last_event_timestamp": "2026-12-21T00:00:00Z",
        }
        wm_path.write_text(json.dumps(wm), encoding="utf-8")

        # Cursor precedence: override > last_compaction_utc > previous manifest > last_event_timestamp.
        since = resolve_since(exp, wm, None)
        _require(since[0] == "2026-12-21T00:00:00Z" and since[2] == "last_event_timestamp", f"since fallback: {since}")
        _require(resolve_since(exp, wm, "2026-12-22T00:00:00Z")[2] == "override", "since override")
        try:
            resolve_since(exp, wm, "yesterday")
        except ValueError:
            pass
        else:
            raise ValueError("invalid --since was accepted")

        # Files: new one found, old one skipped, build trees pruned, nested checkouts reported rather than walked.
        (cart / "NEW.md").write_text("new\n", encoding="utf-8")
        (cart / "OLD.md").write_text("old\n", encoding="utf-8")
        os.utime(cart / "OLD.md", (100, 100))
        for rel in ("scratch/a/data.log", "scratch/a/node_modules/x.py", "scratch/clone/.git/HEAD", "scratch/clone/y.md",
                    "scratch/a/raw/input.md", "scratch/checkout/.git", "scratch/checkout/peer.md", "scratch/ship_test_wt/tree.md"):
            (exp / rel).parent.mkdir(parents=True, exist_ok=True)
            (exp / rel).write_text("x\n", encoding="utf-8")
        found, checkouts, truncated = scan_delta(exp, since[1])
        rows, by_dir = describe_files(exp, found)
        _require([r["path"] for r in rows] == ["cartography/NEW.md", "scratch/a/data.log"], f"delta files: {rows}")
        _require(not truncated and set(checkouts) == {exp / "scratch" / "clone", exp / "scratch" / "checkout"}, f"checkouts: {checkouts}")
        _require(by_dir == {"cartography": 1, "scratch/a": 1} and len(rows[0]["sha10"]) == 10, f"by_dir: {by_dir}")

        # Board: newest messages kept when capped, true total reported, restarted board treated as new.
        board = tmp / "brain" / "c1" / ".system_generated" / "swarm" / "board.jsonl"
        board.parent.mkdir(parents=True)
        board.write_text("".join(json.dumps({"seq": n, "agent": "a", "text": "t"}) + "\n" for n in range(1, 101)), encoding="utf-8")
        msgs, total, head = collect_board(tmp / "brain", 10)
        _require((len(msgs), total, head, msgs[0]["seq"]) == (MAX_BOARD_MSGS, 90, 100, 100), f"board: {total}/{head}")
        _require(collect_board(tmp / "brain", 5000)[1:] == (100, 100), "restarted board not detected")

        (cart / "PI_INBOX.jsonl").write_text(
            "".join(json.dumps({"id": i, "ts_utc": ts, "text": "x"}) + "\n" for i, ts in (("L-1", "2026-12-22T10:00:00Z"), ("L-0", "2026-12-01T10:00:00Z"))),
            encoding="utf-8",
        )
        inbox, inbox_total = collect_inbox(exp, since[1])
        _require(inbox_total == 1 and inbox[0]["id"] == "L-1", f"inbox: {inbox}")

        # Watermark: our fields merge in, scanner fields survive, corrupt files are left alone.
        utc = "2026-12-24T00:00:00Z"
        manifest = build_manifest(exp, tmp / "brain", tmp / "projects", utc, since, resolve_board_seq(exp, wm), True)
        _require(_atomic_write_bytes(exp / MANIFEST_RELPATH, json.dumps(manifest).encode("utf-8")), "manifest write")
        _require(pin_watermark(exp, {"last_compaction_utc": utc, "last_board_seq": 100}), "watermark pin")
        pinned = load_watermark(exp)
        _require({k: pinned.get(k) for k in wm} == wm and pinned["last_compaction_utc"] == utc, f"watermark merge: {sorted(pinned)}")
        _require(resolve_since(exp, pinned, None)[2] == "last_compaction_utc", "pinned cursor not used")
        _require(resolve_since(exp, wm, None)[::2] == (utc, "previous_manifest"), "cursor lost after scanner --advance")
        _require(resolve_board_seq(exp, wm) == 100, "board cursor lost after scanner --advance")
        wm_path.write_text("{broken", encoding="utf-8")
        _require(not pin_watermark(exp, {"last_board_seq": 1}) and wm_path.read_text(encoding="utf-8") == "{broken", "corrupt watermark overwritten")

        ns = argparse.Namespace(dry_run=False, skip_corpus=False, push=True, full_verify=True, no_net=True)
        receipt = render_receipt(ns, utc, manifest, MANIFEST_RELPATH, dict.fromkeys(("epistemic", "crystal", "diagnose", "autopeel"), "ok"),
                                 "fresh", {"compile": "OK", "live_secrets": "0"}, "abc", "pinned", "1s", savant_sweep_status({}))
        lines = receipt.splitlines()
        _require(len(lines) <= MAX_LINES and all(len(ln) <= COLS for ln in lines), f"receipt budget: {len(lines)}L")
        _require(any(ln.startswith("dirty: files=0 repos=0") for ln in lines), "receipt dirty row")
        _require("new_files=" in lines[1] and "since_ts=" in lines[1] and "live_secrets=0" in receipt, "receipt fields")
    return {"schema": SCHEMA_SELF_TEST, "passed": True}


# ---------------------------------------------------------------------- main ---

def _acquire_lock() -> int | None:
    """Return a held lock fd, or None when another sync is running."""
    base = Path(os.environ.get("XDG_CACHE_HOME", "").strip() or Path.home() / ".cache") / "aletheia-locks"
    base.mkdir(parents=True, exist_ok=True)
    fd = os.open(base / "kaizen_mechanical_sync.lock", os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        os.close(fd)
        return None
    return fd


def _write_manifest(exp: Path, ns: argparse.Namespace, manifest: dict[str, Any]) -> tuple[str, bool]:
    payload = (json.dumps(manifest, indent=1, sort_keys=True) + "\n").encode("utf-8")
    written = _atomic_write_bytes(exp / MANIFEST_RELPATH, payload)
    state = MANIFEST_RELPATH if written else f"WRITE_FAILED {MANIFEST_RELPATH}"
    copied_ok = True
    if ns.delta_manifest_out:
        copy_path = Path(os.path.expanduser(ns.delta_manifest_out))
        copied = _atomic_write_bytes(copy_path if copy_path.is_absolute() else exp / copy_path, payload)
        state += f" + copy {copy_path}" if copied else f" + COPY_FAILED {copy_path}"
        copied_ok = copied
    return state, copied_ok


def _dirty_count(repo: Path) -> int | None:
    rc, out, _dur = _run(
        ["git", "--no-optional-locks", "-C", str(repo), "-c", "core.fsmonitor=false", "status", "--porcelain", "--untracked-files=normal"],
        TIMEOUT_GIT, env=_git_env(),
    )
    return len(out.splitlines()) if rc == 0 else None


def sync(ns: argparse.Namespace) -> int:
    if not ns.push and not ns.force_corpus:
        ns.skip_corpus = True
    started = time.monotonic()
    deadline = started + WALL_BUDGET_S
    exp = Path(os.path.expanduser(ns.expedition)).resolve()
    brain_dir = Path(os.path.expanduser(ns.brain_dir)) if ns.brain_dir else DEFAULT_BRAIN
    projects_dir = Path(os.path.expanduser(ns.projects_dir)) if ns.projects_dir else DEFAULT_PROJECTS
    utc = _utc_now_iso()
    ok = True

    wm = load_watermark(exp)
    try:
        since = resolve_since(exp, wm, ns.since)
    except ValueError as exc:
        sys.stderr.write(f"ERROR[BAD_SINCE]: {exc}\n")
        return 2
    manifest = build_manifest(exp, brain_dir, projects_dir, utc, since, resolve_board_seq(exp, wm), ns.no_net)

    # The cursor only moves once the delta it covers is safely on disk.
    if ns.dry_run:
        manifest_state = "not written(--dry-run)"
        watermark_state = "not pinned(--dry-run)"
    else:
        manifest_state, copied_ok = _write_manifest(exp, ns, manifest)
        ok = ok and copied_ok
        cursor = {
            "last_compaction_utc": utc,
            "last_board_seq": manifest["board_head_seq"],
            "delta_manifest_path": MANIFEST_RELPATH,
            "compactions_since_savant_sweep": _savant_count(wm) + 1,
            "savant_sweep_cadence_compactions": SAVANT_CADENCE,
        }
        pinned = not manifest_state.startswith("WRITE_FAILED") and pin_watermark(exp, cursor)
        watermark_state = f"pinned last_compaction_utc={utc} last_board_seq={manifest['board_head_seq']}" if pinned else "PIN_FAILED(cursor unchanged)"
        ok = ok and pinned
    delta_t = time.monotonic() - started
    print(
        f"[kaizen-mechanical-sync] skip_corpus={'T' if ns.skip_corpus else 'F'} delta files={manifest['counts']['new_files']} "
        f"raw={manifest['counts']['new_files_raw_count']} noise={manifest['counts']['new_files_filtered_noise']} "
        f"files_listed={len(manifest['new_files'])} unpushed_checkouts={len(manifest['unpushed_checkouts'])} "
        f"manifest={manifest_state}",
        flush=True,
    )

    checks, check_times = run_checks(exp, ns.full_verify)
    checks["conservation"] = conservation_status(exp)
    webidx, web_t = webidx_rag_step(exp, ns.full_verify, ns.dry_run, deadline)
    ok = ok and "FAIL" not in webidx

    corpus_dir = find_corpus(exp, projects_dir)
    corpus: dict[str, str] | None = None
    corpus_started = time.monotonic()
    if not (ns.skip_corpus or ns.dry_run):
        if corpus_dir is None:
            corpus, corpus_ok = {"compile": "FAIL(corpus not found)"}, False
        else:
            corpus, corpus_ok = corpus_step(corpus_dir, ns.push, ns.full_verify, manifest["board_head_seq"], deadline)
        ok = ok and corpus_ok
        if not ns.dry_run and corpus_dir is not None:
            dirty_now = _dirty_count(corpus_dir)
            if dirty_now is not None and manifest["dirty_files"].get("aletheia-corpus") != dirty_now:
                manifest["dirty_files"]["aletheia-corpus"] = dirty_now
                corpus_key = _repo_path(corpus_dir, projects_dir)
                if dirty_now:
                    manifest["dirty_repos"][corpus_key] = dirty_now
                else:
                    manifest["dirty_repos"].pop(corpus_key, None)
                manifest["counts"]["dirty_files"] = sum(n or 0 for n in manifest["dirty_files"].values())
                manifest_state, copied_ok = _write_manifest(exp, ns, manifest)
                ok = ok and copied_ok
    corpus_sha = corpus_digest(corpus_dir)
    # Skipped or failed runs leave the last verified digest in place.
    if corpus is not None and corpus.get("verify") == "3/3" and corpus.get("full", "OK") == "OK" and corpus.get("sha256sum") == "OK" and corpus_sha:
        if pin_watermark(exp, {"last_corpus_sha": corpus_sha}):
            watermark_state += f" last_corpus_sha={corpus_sha}"
        else:
            ok = False
    elif not ns.dry_run and corpus is None and corpus_sha and not isinstance(wm.get("last_corpus_sha"), str):
        ok = pin_watermark(exp, {"last_corpus_sha": corpus_sha}) and ok  # first run: seed the field from disk

    # Checks and corpus compilation may modify files already listed in the delta.
    # Refresh their metadata and hashes after all sync-owned writes have finished.
    if not ns.dry_run:
        for row in manifest["new_files"]:
            path = exp / row["path"]
            try:
                st = path.stat()
                row["bytes"] = st.st_size
                row["mtime_utc"] = _dt.datetime.fromtimestamp(st.st_mtime, _dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
                row["sha10"] = _sha_file(path)[:10]
            except OSError:
                row["sha10"] = "n/a"
        manifest_state, copied_ok = _write_manifest(exp, ns, manifest)
        ok = ok and copied_ok and not manifest_state.startswith("WRITE_FAILED")

    runtime = (
        f"{time.monotonic() - started:.1f}s (delta={delta_t:.1f}s ep={check_times['ep']:.1f}s cr={check_times['cr']:.1f}s dx={check_times['dx']:.1f}s "
        f"ap={check_times['ap']:.1f}s web={web_t:.1f}s corpus={time.monotonic() - corpus_started:.1f}s) budget={WALL_BUDGET_S:.0f}s"
    )
    sys.stdout.write(render_receipt(ns, utc, manifest, manifest_state, checks, webidx, corpus, corpus_sha, watermark_state, runtime,
                                    savant_sweep_status(load_watermark(exp))) + "\n")
    return 0 if ok else 1


def main() -> int:
    ap = argparse.ArgumentParser(description="Deterministic, non-LLM Kaizen mechanical sync (LPI-315); prints a <=12-line receipt.")
    ap.add_argument("--expedition", default=str(DEFAULT_EXPEDITION))
    ap.add_argument("--brain-dir", default=None)
    ap.add_argument("--projects-dir", default=None)
    ap.add_argument("--delta-manifest-out", default=None, metavar="PATH", help=f"Also write the delta manifest here (always written to <expedition>/{MANIFEST_RELPATH}).")
    ap.add_argument("--since", default=None, help="Override the start of the delta (ISO8601 UTC).")
    ap.add_argument("--dry-run", action="store_true", help="Write nothing: report the delta and the read-only checks only.")
    ap.add_argument("--mark-savant-sweep", type=Path, metavar="RECEIPT",
                    help="Hash a completed sweep receipt, stamp UTC and reset cadence without running sync.")
    ap.add_argument("--skip-corpus", action="store_true", help="Skip the corpus compile, verify, and push.")
    ap.add_argument("--force-corpus", action="store_true", help="Run the corpus compile/verify without --push (may dirty the corpus checkout).")
    ap.add_argument("--push", action="store_true", help="Commit and push the corpus topic branch, only if every corpus gate passed.")
    ap.add_argument("--full-verify", action="store_true", help="Force a WebIdx/RAG rebuild, the compiler's --full-verify and --self-test, and autopeel --strict.")
    ap.add_argument("--no-net", action="store_true", help="Skip the GitHub PR query and live Git remote checks.")
    ap.add_argument("--self-test", action="store_true", help="Run the offline self-test and exit.")
    ns = ap.parse_args()

    if ns.self_test:
        try:
            sys.stdout.write(json.dumps(_self_test(), sort_keys=True) + "\n")
            return 0
        except Exception as exc:
            sys.stderr.write(f"ERROR[SELF_TEST_FAILED]: {exc}\n")
            return 2

    def run() -> int:
        if ns.mark_savant_sweep is not None:
            exp = Path(ns.expedition).expanduser().resolve()
            return mark_savant_sweep(exp, ns.mark_savant_sweep.expanduser(), dry_run=ns.dry_run)
        return sync(ns)

    if ns.dry_run:
        return run()
    lock_fd = _acquire_lock()
    if lock_fd is None:
        sys.stdout.write("[kaizen-mechanical-sync] skipped: another sync is running\n")
        return EX_TEMPFAIL
    try:
        return run()
    finally:
        os.close(lock_fd)


if __name__ == "__main__":
    raise SystemExit(main())
