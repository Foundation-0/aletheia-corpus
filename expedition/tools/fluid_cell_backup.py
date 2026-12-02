#!/usr/bin/env python3
"""Fluid cell backup (Plane B): WAL-safe SQLite snapshots + immutable SHA-256 cell packs.

Stdlib only.
  * `sqlite3.Connection.backup()` snapshot (never a raw copy of a live WAL db)
  * deterministic tar.gz packs of cell directories / ledger, content-addressed as
    cells/<sha[:2]>/<sha>.tar.gz, written once and made read-only (immutable)
  * optional `--rclone-remote` (e.g. an encrypted Google Drive crypt remote) via
    `rclone copy --immutable --checksum`; if rclone is absent or the copy fails,
    reports backup_target = LOCAL_STAGE_ONLY honestly
  * Debouncer for coalescing bursts of CAS deltas into one backup run
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
import os
import shutil
import sqlite3
import subprocess
import sys
import tarfile
import threading
import time
from pathlib import Path

STATUS_FILE = "backup_status.json"


def default_stage_dir() -> Path:
    env = os.environ.get("FLUID_BACKUP_STAGE")
    if env:
        return Path(env)
    return Path(os.path.expanduser("~")) / ".cache" / "fluid-backup-stage"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _utc_stamp() -> str:
    return time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())


def _make_immutable(path: Path) -> None:
    os.chmod(path, 0o444)


def snapshot_sqlite(db_path: Path, stage: Path, seq: int = 0) -> dict:
    """Online-consistent snapshot via sqlite3 backup API, content-addressed by SHA-256."""
    db_path = Path(db_path)
    if not db_path.is_file():
        raise FileNotFoundError(f"database not found: {db_path.name}")
    snap_dir = stage / "snapshots"
    snap_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    tmp = snap_dir / f".tmp_{os.getpid()}_{threading.get_ident()}.sqlite"
    src = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True, timeout=10)
    try:
        dst = sqlite3.connect(str(tmp))
        try:
            src.backup(dst)
            dst.execute("PRAGMA journal_mode=DELETE")
            check = dst.execute("PRAGMA integrity_check").fetchone()[0]
        finally:
            dst.close()
    finally:
        src.close()
    if check != "ok":
        tmp.unlink(missing_ok=True)
        raise RuntimeError(f"snapshot integrity_check failed: {check}")
    digest = sha256_file(tmp)
    # content-addressed: identical db state -> same name; never overwrite
    existing = sorted(snap_dir.glob(f"synbios_*_{digest[:16]}.sqlite"))
    if existing:
        tmp.unlink()
        final = existing[0]
        reused = True
    else:
        final = snap_dir / f"synbios_{_utc_stamp()}_{seq:08d}_{digest[:16]}.sqlite"
        os.replace(tmp, final)
        _make_immutable(final)
        reused = False
    return {"kind": "sqlite_snapshot", "sha256": digest, "file": str(final.relative_to(stage)),
            "bytes": final.stat().st_size, "reused": reused, "integrity": check}


def _deterministic_tar(src: Path) -> bytes:
    """tar.gz with sorted entries, zeroed mtimes/owners -> stable content hash."""
    buf = io.BytesIO()
    with gzip.GzipFile(fileobj=buf, mode="wb", mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w", format=tarfile.PAX_FORMAT) as tar:
            paths = [src] if src.is_file() else sorted(p for p in src.rglob("*"))
            for p in paths:
                if p.is_symlink():
                    continue  # refuse symlinks (no escaping the cell)
                if "__pycache__" in p.parts or ".lake" in p.parts:
                    continue
                arc = p.name if src.is_file() else str(p.relative_to(src))
                info = tar.gettarinfo(str(p), arcname=arc)
                info.mtime = 0
                info.uid = info.gid = 0
                info.uname = info.gname = ""
                info.mode = 0o755 if p.is_dir() else 0o644
                if p.is_file():
                    with open(p, "rb") as fh:
                        tar.addfile(info, fh)
                elif p.is_dir():
                    tar.addfile(info)
    return buf.getvalue()


def pack_cell(src: Path, stage: Path) -> dict:
    src = Path(src)
    if not src.exists():
        raise FileNotFoundError(f"cell source missing: {src.name}")
    data = _deterministic_tar(src)
    digest = hashlib.sha256(data).hexdigest()
    out_dir = stage / "cells" / digest[:2]
    out_dir.mkdir(parents=True, exist_ok=True, mode=0o700)
    out = out_dir / f"{digest}.tar.gz"
    reused = out.exists()
    if reused:
        if sha256_file(out) != digest:
            raise RuntimeError(f"immutable pack corrupted: {digest}")
    else:
        tmp = out_dir / f".tmp_{digest}"
        tmp.write_bytes(data)
        os.replace(tmp, out)
        _make_immutable(out)
    return {"kind": "cell_pack", "label": src.name, "sha256": digest,
            "file": str(out.relative_to(stage)), "bytes": len(data), "reused": reused}


def rclone_sync(stage: Path, remote: str, runner=subprocess.run, which=shutil.which) -> dict:
    """Append-only immutable copy to remote. Never deletes remote content."""
    if not remote:
        return {"backup_target": "LOCAL_STAGE_ONLY", "reason": "no --rclone-remote configured"}
    exe = which("rclone")
    if not exe:
        return {"backup_target": "LOCAL_STAGE_ONLY",
                "reason": "rclone not installed; packs verified in local stage only",
                "remote": remote}
    cmd = [exe, "copy", "--immutable", "--checksum", "--exclude", ".tmp_*",
           str(stage), remote]
    try:
        proc = runner(cmd, capture_output=True, text=True, timeout=3600)
    except (OSError, subprocess.SubprocessError) as e:
        return {"backup_target": "LOCAL_STAGE_ONLY", "reason": f"rclone failed: {type(e).__name__}",
                "remote": remote}
    if proc.returncode != 0:
        return {"backup_target": "LOCAL_STAGE_ONLY",
                "reason": f"rclone exit {proc.returncode}", "remote": remote,
                "stderr_tail": (proc.stderr or "")[-400:]}
    return {"backup_target": "REMOTE_SYNCED", "remote": remote}


def run_backup(db: Path, stage: Path, cells=(), ledger=None, remote: str = "",
               seq: int = 0, runner=subprocess.run, which=shutil.which) -> dict:
    stage = Path(stage)
    stage.mkdir(parents=True, exist_ok=True, mode=0o700)
    items = []
    if db:
        items.append(snapshot_sqlite(Path(db), stage, seq))
    for c in cells:
        items.append(pack_cell(Path(c), stage))
    if ledger and Path(ledger).exists():
        items.append(pack_cell(Path(ledger), stage))
    manifest = {"schema": "fluid.backup.manifest.v1", "utc": _utc_stamp(), "seq": seq,
                "items": items}
    mbytes = json.dumps(manifest, sort_keys=True, indent=1).encode()
    mdigest = hashlib.sha256(mbytes).hexdigest()
    mdir = stage / "manifests"
    mdir.mkdir(exist_ok=True, mode=0o700)
    mpath = mdir / f"manifest_{manifest['utc']}_{mdigest[:16]}.json"
    if not mpath.exists():
        mpath.write_bytes(mbytes)
        _make_immutable(mpath)
    sync = rclone_sync(stage, remote, runner=runner, which=which)
    status = {"ok": True, "utc": manifest["utc"], "seq": seq, "manifest_sha256": mdigest,
              "items": items, **sync}
    tmp = stage / f".{STATUS_FILE}.tmp"
    tmp.write_text(json.dumps(status, sort_keys=True, indent=1))
    os.replace(tmp, stage / STATUS_FILE)
    return status


def read_status(stage: Path) -> dict:
    p = Path(stage) / STATUS_FILE
    if not p.exists():
        return {"ok": False, "backup_target": "NONE", "reason": "no backup has run yet"}
    try:
        return json.loads(p.read_text())
    except (OSError, ValueError):
        return {"ok": False, "backup_target": "NONE", "reason": "status unreadable"}


def verify_stage(stage: Path) -> dict:
    """Re-hash every immutable pack/snapshot against its content address."""
    stage = Path(stage)
    bad, n = [], 0
    for p in sorted((stage / "cells").rglob("*.tar.gz")):
        n += 1
        if sha256_file(p) != p.name.split(".")[0]:
            bad.append(str(p.relative_to(stage)))
    for p in sorted((stage / "snapshots").glob("synbios_*.sqlite")):
        n += 1
        if not sha256_file(p).startswith(p.stem.rsplit("_", 1)[-1]):
            bad.append(str(p.relative_to(stage)))
    return {"checked": n, "corrupt": bad, "ok": not bad}


class Debouncer:
    """Coalesce bursts of trigger() calls into one fn() run after `delay_ms` quiet time.

    Non-blocking for the caller; fn runs on a daemon timer thread.
    """

    def __init__(self, fn, delay_ms: int = 2000) -> None:
        self.fn = fn
        self.delay = delay_ms / 1000 if delay_ms else 0  # timer API takes seconds
        self._timer = None
        self._lock = threading.Lock()
        self.runs = 0
        self.last_result = None
        self.last_error = None
        self._done = threading.Event()
        self._done.set()  # idle until first trigger

    def trigger(self) -> None:
        with self._lock:
            if self._timer is not None:
                self._timer.cancel()
            self._done.clear()
            self._timer = threading.Timer(self.delay, self._fire)
            self._timer.daemon = True
            self._timer.start()

    def _fire(self) -> None:
        with self._lock:
            self._timer = None
        try:
            self.last_result = self.fn()
            self.last_error = None
        except Exception as e:  # recorded, surfaced in status; never kills the hub
            self.last_error = f"{type(e).__name__}: {e}"
        finally:
            self.runs += 1
            self._done.set()

    def wait(self, timeout_s: int = 10) -> bool:
        """Block until the pending run (if any) finishes. True if idle/done."""
        with self._lock:
            pending = self._timer is not None or not self._done.is_set()
        if not pending:
            return True
        return self._done.wait(timeout_s)

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="WAL-safe fluid cell backup (Plane B)")
    ap.add_argument("--db", help="Synbios hub SQLite database to snapshot")
    ap.add_argument("--stage", default=None, help="local stage dir (default ~/.cache/fluid-backup-stage)")
    ap.add_argument("--cell-dir", action="append", default=[], help="cell directory to pack (repeatable)")
    ap.add_argument("--ledger", help="append-only SPLICEWARE_LEDGER.jsonl to pack")
    ap.add_argument("--rclone-remote", default=os.environ.get("FLUID_RCLONE_REMOTE", ""),
                    help="rclone remote, e.g. gdrive-crypt:fluid-cells-archive/")
    ap.add_argument("--seq", type=int, default=0)
    ap.add_argument("--status", action="store_true", help="print last status and exit")
    ap.add_argument("--verify", action="store_true", help="re-hash staged packs and exit")
    a = ap.parse_args(argv)
    stage = Path(a.stage) if a.stage else default_stage_dir()
    if a.status:
        print(json.dumps(read_status(stage), indent=1, sort_keys=True))
        return 0
    if a.verify:
        res = verify_stage(stage)
        print(json.dumps(res, indent=1))
        return 0 if res["ok"] else 2
    if not (a.db or a.cell_dir or a.ledger):
        ap.error("nothing to back up: give --db, --cell-dir or --ledger")
    st = run_backup(Path(a.db) if a.db else None, stage, a.cell_dir, a.ledger,
                    a.rclone_remote, a.seq)
    print(json.dumps({k: st[k] for k in ("backup_target", "manifest_sha256", "utc")}
                     | {"items": len(st["items"]), "reason": st.get("reason", "")}, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
