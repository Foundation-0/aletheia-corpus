#!/usr/bin/env python3
"""Bounded 1-command post-compaction re-anchor receipt (<=12 lines, <1,200 B; stdlib only).

    python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/reanchor_receipt.py [--expedition DIR]

Reports ledger SHA-256 prefixes, plugin `rules/AGENTS.md` byte count, MemAvailable,
nvidia-smi memory, `aletheia diagnose` summary, display status, `gh` active account
and the aletheia-hygiene coordinator budget. Every probe is timeout-bounded and
degrades to `n/a` instead of failing.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import time
from pathlib import Path

PLUGIN_ROOT = Path(__file__).resolve().parent.parent
MAX_LINES = 12
MAX_BYTES = 1150
COLS = 118
AGENTS_CAP = 24_000
LEDGERS = (
    "cartography/frontier_portals.md",
    "cartography/EXPERIMENTATION_QUEUE.md",
    "verification/AUDIT_LOG.md",
    "cartography/KAIZEN_CHANGELOG.md",
)


def _run(argv: list[str], timeout: float, env: dict[str, str] | None = None, cwd: str | None = None) -> str:
    try:
        cp = subprocess.run(argv, capture_output=True, timeout=timeout, env=env, cwd=cwd, stdin=subprocess.DEVNULL)
    except (OSError, subprocess.SubprocessError):
        return ""
    return (cp.stdout or b"").decode("utf-8", "replace") + (cp.stderr or b"").decode("utf-8", "replace")


def _sha10(path: Path) -> str:
    try:
        h = hashlib.sha256()
        with path.open("rb") as handle:
            for chunk in iter(lambda: handle.read(1 << 20), b""):
                h.update(chunk)
        return h.hexdigest()[:10]
    except OSError:
        return "n/a"


def ledgers(exp: Path) -> str:
    return "ledgers: " + " ".join(f"{Path(rel).name.split('.')[0][:14]}={_sha10(exp / rel)}" for rel in LEDGERS)


def agents_md() -> str:
    p = PLUGIN_ROOT / "rules" / "AGENTS.md"
    try:
        n = p.stat().st_size
        return f"AGENTS.md: {n} B (headroom {AGENTS_CAP - n} B of <{AGENTS_CAP})"
    except OSError:
        return "AGENTS.md: n/a"


def mem() -> str:
    try:
        with open("/proc/meminfo", encoding="ascii") as handle:
            for line in handle:
                if line.startswith("MemAvailable:"):
                    kib = int(line.split()[1])
                    return f"MemAvailable={kib / 1048576:.1f} GiB"
    except (OSError, ValueError, IndexError):
        pass
    return "MemAvailable=n/a"


def gpu() -> str:
    out = _run(["nvidia-smi", "--query-gpu=memory.used,memory.total,utilization.gpu", "--format=csv,noheader,nounits"], 5)
    parts = [x.strip() for x in out.strip().splitlines()[0].split(",")] if out.strip() else []
    if len(parts) == 3 and all(p.replace(".", "").isdigit() for p in parts):
        return f"gpu={parts[0]}/{parts[1]} MiB util={parts[2]}%"
    return "gpu=n/a"


def diagnose(exp: Path) -> str:
    engine = Path(os.path.expanduser("~/Projects/expedition/publish/aletheia-s168-velocity-engine"))
    env = dict(os.environ)
    env["PYTHONPATH"] = str(engine)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    out = _run(["python3", "-B", "-m", "aletheia", "diagnose", "--json", str(exp)], 30, env=env, cwd=str(engine))
    try:
        data = json.loads(out[out.index("{"):]) if "{" in out else None
    except ValueError:
        data = None
    if not isinstance(data, dict):
        return "diagnose: n/a"
    flagged = [p.get("id", "?") for p in data.get("patterns", []) if isinstance(p, dict) and p.get("status") not in ("CLEAR", None)]
    return (f"diagnose: {data.get('overall_status', '?')} health={data.get('health_score', '?')} "
            f"alerts={data.get('alert_count', '?')} warn={data.get('warning_count', '?')} flagged={','.join(flagged[:6]) or '-'}")


def display() -> str:
    out = _run(["hyprctl", "monitors", "-j"], 3)
    try:
        mons = json.loads(out)
    except ValueError:
        return "display: n/a"
    if not isinstance(mons, list):
        return "display: n/a"
    desc = " ".join(f"{m.get('name', '?')}({m.get('width', '?')}x{m.get('height', '?')}{'*' if m.get('focused') else ''}{' dpms-off' if m.get('dpmsStatus') is False else ''})" for m in mons if isinstance(m, dict))
    return f"display: {len(mons)} monitor(s) {desc}"


def gh_account() -> str:
    out = _run(["gh", "auth", "status", "--active"], 8)
    for line in out.splitlines():
        if "Logged in to" in line and " account " in line:
            acct = line.split(" account ", 1)[1].split()[0]
            host = line.split("Logged in to", 1)[1].split()[0]
            return f"gh: active={acct}@{host}"
    return "gh: n/a (not logged in?)"


def hygiene() -> str:
    d = Path(os.environ.get("ALETHEIA_HYGIENE_STATE_DIR", "") or os.path.expanduser("~/.cache/aletheia-hygiene"))
    best: dict | None = None
    try:
        entries = [e for e in os.scandir(d) if e.name.endswith(".json") and e.is_file(follow_symlinks=False)]
    except OSError:
        return "hygiene: no state yet"
    for entry in sorted(entries, key=lambda e: e.stat(follow_symlinks=False).st_mtime, reverse=True)[:64]:
        try:
            fd = os.open(entry.path, os.O_RDONLY | os.O_NOFOLLOW)
            with os.fdopen(fd, "rb") as handle:
                st = json.loads(handle.read(1_048_576).decode("utf-8"))
        except (OSError, ValueError):
            continue
        if isinstance(st, dict) and st.get("role") == "coordinator":
            best = st
            break
    if best is None:
        return "hygiene: no coordinator state yet"
    age = int(time.time() - float(best.get("updated", 0) or 0))
    try:
        h3 = json.loads((PLUGIN_ROOT / "hooks" / "hygiene_policy.json").read_text(encoding="utf-8"))["h3_budget"]
        max_calls, max_bytes = int(h3["max_turn_inspections"]), int(h3["max_turn_bytes"])
    except (OSError, ValueError, KeyError, TypeError):
        max_calls, max_bytes = 2, 4096
    return (f"hygiene: coord {str(best.get('sid', '?'))[:8]} calls={best.get('turn_inspections', 0)}/{max_calls} "
            f"bytes={best.get('turn_bytes', 0)}/{max_bytes} session={best.get('session_bytes', 0)} B blocks={best.get('blocks', 0)} age={age}s")


def build(exp: Path) -> str:
    lines = [
        f"[reanchor] {time.strftime('%Y-%m-%dT%H:%M:%S%z')}",
        ledgers(exp),
        agents_md(),
        f"host: {mem()} {gpu()}",
        diagnose(exp),
        display(),
        gh_account(),
        hygiene(),
    ]
    out: list[str] = []
    used = 0
    for line in lines[:MAX_LINES]:
        row = line[:COLS]
        cost = len(row.encode("utf-8")) + 1
        if used + cost > MAX_BYTES:
            break
        out.append(row)
        used += cost
    return "\n".join(out)


def main() -> int:
    ap = argparse.ArgumentParser(description="Bounded post-compaction re-anchor receipt (<=12L, <1200 B).")
    ap.add_argument("--expedition", default=os.path.expanduser("~/Projects/expedition"))
    ns = ap.parse_args()
    print(build(Path(os.path.expanduser(ns.expedition))))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
