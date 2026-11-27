#!/usr/bin/env python3
"""EXP-Q71a — Laminar Incremental Delta Flow (`O(N_history) -> O(Delta)`).

Replaces full-tree byte rescans on large Aletheia archives (such as
`publish/aletheia-corpus` ~6,708 files / ~1.55 GB and append-only logs
`AUDIT_LOG.md` / `frontier_portals.md`) with a fail-closed, stat-6tuple
`(st_dev, st_ino, st_size, st_mtime_ns, st_ctime_ns, st_mode)` + racy-clean
smudge-window (`50 ms`) + `O_NOFOLLOW` incremental SHA-256 scanner and
segmented append-only log verifier.

Security & Governance Invariants:
  - Pure Python 3 standard library only (`int` / `fractions.Fraction`).
  - Zero IEEE-754 float literals, zero `float()`, zero `ast.Div` (`/`),
    zero bare `assert`s, zero unseeded RNG, zero personal home-path literals.
  - Fail-closed against symlink leaves, symlink directories, hardlinks
    (`st_nlink != 1`), non-regular files, TOCTOU inode swaps, same-size +
    same-mtime backdated tamper (caught via kernel `st_ctime_ns`), and
    same-tick racy tamper (caught via `racy_window_ns`).
  - Explicitly demonstrates the Law-5 / CS-06 monolithic-inode obstruction
    (`O-DELTA-INODE`): pure tail-seeking on a single mutable file cannot
    detect prefix tampering, proving segment rotation is necessary.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
import tempfile
import time
from typing import Any

SCHEMA_SELF_TEST = "aletheia.s177.delta_flow_selftest.v1"
SCHEMA_DELTA_INDEX = "aletheia.s177.delta_index.v1"
RACY_WINDOW_NS = 50_000_000  # 50 ms racy-git smudge guard
READ_CHUNK_BYTES = 1024 * 1024
MAX_JSON_DEPTH = 48
MAX_INT_ABS = 10 ** 400

DEFAULT_EXCLUDE_DIRS: frozenset[str] = frozenset({".git", "__pycache__", ".lake"})
DEFAULT_EXCLUDE_ROOT_FILES: frozenset[str] = frozenset({"SHA256SUMS"})


class DeltaFlowError(ValueError):
    """Fail-closed typed error for EXP-Q71a delta flow (never stripped by -O)."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise DeltaFlowError(code, message)


def require_int(val: Any, label: str, *, lo: int | None = None, hi: int | None = None) -> int:
    require_ok(type(val) is int, "BAD_INT_TYPE", f"{label}: strict int required, got {type(val).__name__}")
    require_ok(abs(val) <= MAX_INT_ABS, "INT_OVERFLOW", f"{label}: integer exceeds cap")
    if lo is not None:
        require_ok(val >= lo, "INT_TOO_SMALL", f"{label}: {val} < {lo}")
    if hi is not None:
        require_ok(val <= hi, "INT_TOO_LARGE", f"{label}: {val} > {hi}")
    return val


def require_frac(val: Any, label: str) -> Fraction:
    require_ok(type(val) is Fraction, "BAD_FRAC_TYPE", f"{label}: strict Fraction required")
    return val


def q_div(a: Fraction, b: Fraction) -> Fraction:
    qa = require_frac(a, "a")
    qb = require_frac(b, "b")
    require_ok(qb.numerator != 0, "ZERO_DIVISION", "division by zero")
    return Fraction(qa.numerator * qb.denominator, qa.denominator * qb.numerator)


def q_str(q: Fraction) -> str:
    rq = require_frac(q, "q")
    return f"{rq.numerator}/{rq.denominator}"


def dec_from_q(q: Fraction, places: int = 3) -> str:
    rq = require_frac(q, "q")
    p = require_int(places, "places", lo=0, hi=12)
    scale = 10 ** p
    scaled = (abs(rq.numerator) * scale * 2 + rq.denominator) // (2 * rq.denominator)
    sign = "-" if (rq.numerator < 0 and scaled > 0) else ""
    if p == 0:
        return f"{sign}{scaled}"
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{p}d}"


def validate_json_no_floats(obj: Any, label: str = "json", depth: int = 0) -> None:
    require_ok(depth <= MAX_JSON_DEPTH, "JSON_DEPTH_EXCEEDED", f"{label}: depth > {MAX_JSON_DEPTH}")
    t = type(obj)
    if obj is None or t in (bool, str, int):
        if t is int:
            require_ok(abs(obj) <= MAX_INT_ABS, "JSON_INT_OVERFLOW", f"{label}: int too large")
        return
    if t is list:
        for idx, item in enumerate(obj):
            validate_json_no_floats(item, f"{label}[{idx}]", depth + 1)
        return
    if t is dict:
        for k, v in obj.items():
            require_ok(type(k) is str, "JSON_BAD_KEY", f"{label}: key must be str")
            validate_json_no_floats(v, f"{label}.{k}", depth + 1)
        return
    raise DeltaFlowError("JSON_FORBIDDEN_TYPE", f"{label}: forbidden type {t.__name__}")


def canonical_json_bytes(obj: Any) -> bytes:
    validate_json_no_floats(obj, "canonical_json")
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False) + "\n").encode(
        "ascii"
    )


# ---------------------------------------------------------------------------
# Fail-Closed O_NOFOLLOW Tree Traversal & Stat-6Tuple Hashing
# ---------------------------------------------------------------------------


def _stat_sig_dict(st: os.stat_result) -> dict[str, int]:
    return {
        "dev": int(st.st_dev),
        "ino": int(st.st_ino),
        "size": int(st.st_size),
        "mtime_ns": int(st.st_mtime_ns),
        "ctime_ns": int(st.st_ctime_ns),
        "mode": int(st.st_mode),
    }


def _open_dir_root_nofollow(root: Path, label: str) -> int:
    require_ok(isinstance(root, Path), "BAD_PATH_TYPE", f"{label}: Path required")
    abs_root = root if root.is_absolute() else Path.cwd().joinpath(root)
    parts = abs_root.parts
    require_ok(len(parts) >= 2 and parts[0] == "/", "BAD_ROOT_PATH", f"{label}: invalid absolute root")
    flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
    dfd = os.open("/", flags)
    try:
        for seg in parts[1:]:
            require_ok(seg not in ("", ".", ".."), "BAD_PATH_SEG", f"{label}: illegal segment {seg!r}")
            try:
                nxt = os.open(seg, flags, dir_fd=dfd)
            except OSError as exc:
                raise DeltaFlowError("ROOT_OPEN_ERROR", f"{label}: segment {seg!r}: {exc}") from exc
            os.close(dfd)
            dfd = nxt
        return dfd
    except Exception:
        os.close(dfd)
        raise


def _read_and_hash_fd(dir_fd: int, leaf: str, expected_st: os.stat_result, rel_path: str) -> tuple[str, int]:
    """Open regular file with O_NOFOLLOW, verify (dev, ino) TOCTOU match, and SHA-256 stream."""
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    try:
        fd = os.open(leaf, flags, dir_fd=dir_fd)
    except OSError as exc:
        raise DeltaFlowError("FILE_OPEN_ERROR", f"{rel_path}: {exc}") from exc
    try:
        st_fd = os.fstat(fd)
        require_ok(stat.S_ISREG(st_fd.st_mode), "NON_REGULAR_FILE", f"{rel_path}: fstat non-regular")
        require_ok(
            st_fd.st_dev == expected_st.st_dev and st_fd.st_ino == expected_st.st_ino,
            "TOCTOU_INODE_SWAP",
            f"{rel_path}: inode changed between lstat and open",
        )
        require_ok(st_fd.st_nlink == 1, "HARDLINK_TAMPER", f"{rel_path}: st_nlink={st_fd.st_nlink} != 1")
        h = hashlib.sha256()
        total = 0
        while True:
            chunk = os.read(fd, READ_CHUNK_BYTES)
            if not chunk:
                break
            h.update(chunk)
            total += len(chunk)
        return h.hexdigest(), total
    finally:
        os.close(fd)


def _walk_tree_stat_entries(
    root: Path,
    *,
    exclude_dirs: frozenset[str] = DEFAULT_EXCLUDE_DIRS,
    exclude_root_files: frozenset[str] = DEFAULT_EXCLUDE_ROOT_FILES,
) -> list[tuple[str, int, str, os.stat_result]]:
    """Walk `root` via O_NOFOLLOW dir_fds, failing closed on any symlink/hardlink/non-regular entry.

    Returns a sorted list of `(rel_path, parent_dir_fd_placeholder_idx, leaf_name, lstat_result)`
    by keeping a clean open-per-dir traversal in `_scan_tree_core`.
    """
    # Implemented directly inside `_scan_tree_core` to keep fd usage O(tree_depth) instead of O(N_dirs).
    raise DeltaFlowError("INTERNAL_API", "use full_scan_tree or delta_scan_tree")


def _compute_manifest_sha256(files_map: dict[str, dict[str, Any]]) -> str:
    """Compute exact SHA256SUMS-compatible digest (`<sha256>  <rel_path>\\n` sorted by rel_path)."""
    h = hashlib.sha256()
    for rel in sorted(files_map.keys()):
        digest = files_map[rel]["sha256"]
        h.update(f"{digest}  {rel}\n".encode("utf-8"))
    return h.hexdigest()


def _scan_tree_core(
    root: Path,
    prev_index: dict[str, Any] | None,
    *,
    racy_window_ns: int = RACY_WINDOW_NS,
    force_verify_paths: frozenset[str] = frozenset(),
    exclude_dirs: frozenset[str] = DEFAULT_EXCLUDE_DIRS,
    exclude_root_files: frozenset[str] = DEFAULT_EXCLUDE_ROOT_FILES,
    allow_hardlinks_readonly: bool = False,
) -> dict[str, Any]:
    """Core O_NOFOLLOW walk supporting both full rescan (`prev_index=None`) and laminar delta scan."""
    racy_ns = require_int(racy_window_ns, "racy_window_ns", lo=0)
    t0_ns = time.perf_counter_ns()
    snap_start_ns = time.time_ns()

    prev_files: dict[str, dict[str, Any]] = {}
    prev_snapshot_ns = 0
    if prev_index is not None:
        require_ok(type(prev_index) is dict, "BAD_INDEX_TYPE", "prev_index must be dict")
        require_ok(prev_index.get("schema") == SCHEMA_DELTA_INDEX, "BAD_INDEX_SCHEMA", "unexpected index schema")
        prev_snapshot_ns = require_int(prev_index.get("snapshot_ns"), "snapshot_ns", lo=0)
        pf = prev_index.get("files")
        require_ok(type(pf) is dict, "BAD_INDEX_FILES", "prev_index.files must be dict")
        prev_files = pf

    dir_flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
    root_fd = _open_dir_root_nofollow(root, "scan_root")

    new_files: dict[str, dict[str, Any]] = {}
    files_total = 0
    files_hashed = 0
    files_cache_hit = 0
    files_racy_rehashed = 0
    bytes_total = 0
    bytes_read = 0
    added: list[str] = []
    modified: list[str] = []
    rehashed_unchanged: list[str] = []

    def _visit_dir(cur_fd: int, rel_prefix: str) -> None:
        nonlocal files_total, files_hashed, files_cache_hit, files_racy_rehashed, bytes_total, bytes_read
        try:
            entries = sorted(os.listdir(cur_fd))
        except OSError as exc:
            raise DeltaFlowError("LISTDIR_ERROR", f"{rel_prefix or '.'}: {exc}") from exc

        for name in entries:
            rel_path = f"{rel_prefix}/{name}" if rel_prefix else name
            if not rel_prefix and name in exclude_root_files:
                continue
            try:
                st = os.lstat(name, dir_fd=cur_fd)
            except OSError as exc:
                raise DeltaFlowError("LSTAT_ERROR", f"{rel_path}: {exc}") from exc

            mode = st.st_mode
            if stat.S_ISLNK(mode):
                # Distinguish symlinked dir vs symlinked file (fail-closed on both!)
                raise DeltaFlowError("SYMLINK_TAMPER", f"{rel_path}: symlink forbidden in verified tree")

            if stat.S_ISDIR(mode):
                if name in exclude_dirs:
                    continue
                try:
                    sub_fd = os.open(name, dir_flags, dir_fd=cur_fd)
                except OSError as exc:
                    raise DeltaFlowError("SYMLINK_DIR_TAMPER", f"{rel_path}: {exc}") from exc
                try:
                    st_sub = os.fstat(sub_fd)
                    require_ok(
                        st_sub.st_dev == st.st_dev and st_sub.st_ino == st.st_ino,
                        "TOCTOU_DIR_SWAP",
                        f"{rel_path}: directory swapped during traversal",
                    )
                    _visit_dir(sub_fd, rel_path)
                finally:
                    os.close(sub_fd)
                continue

            require_ok(stat.S_ISREG(mode), "NON_REGULAR_FILE", f"{rel_path}: non-regular file forbidden")
            if not allow_hardlinks_readonly:
                require_ok(st.st_nlink == 1, "HARDLINK_TAMPER", f"{rel_path}: hardlink st_nlink={st.st_nlink}")

            sig = _stat_sig_dict(st)
            files_total += 1
            bytes_total += sig["size"]

            cached = prev_files.get(rel_path) if prev_index is not None else None
            use_cache = False
            was_racy = False
            if cached is not None and rel_path not in force_verify_paths:
                if cached.get("stat_sig") == sig:
                    # Racy-clean smudge guard: force re-hash if mtime or ctime is within racy_window_ns of prev_snapshot_ns
                    cutoff_ns = prev_snapshot_ns - racy_ns
                    if sig["mtime_ns"] < cutoff_ns and sig["ctime_ns"] < cutoff_ns:
                        use_cache = True
                    else:
                        was_racy = True

            if use_cache:
                require_ok(cached is not None, "INTERNAL_CACHE", "cache entry missing")
                digest = str(cached["sha256"])  # type: ignore[index]
                files_cache_hit += 1
            else:
                digest, n_read = _read_and_hash_fd(cur_fd, name, st, rel_path)
                files_hashed += 1
                bytes_read += n_read
                if was_racy:
                    files_racy_rehashed += 1
                if prev_index is not None:
                    if cached is None:
                        added.append(rel_path)
                    elif cached.get("sha256") != digest:
                        modified.append(rel_path)
                    else:
                        rehashed_unchanged.append(rel_path)

            new_files[rel_path] = {
                "sha256": digest,
                "size_bytes": sig["size"],
                "stat_sig": sig,
            }

    try:
        _visit_dir(root_fd, "")
    finally:
        os.close(root_fd)

    removed: list[str] = []
    if prev_index is not None:
        removed = sorted(p for p in prev_files.keys() if p not in new_files)

    manifest_sha = _compute_manifest_sha256(new_files)
    wall_ns = max(1, time.perf_counter_ns() - t0_ns)

    index_obj = {
        "schema": SCHEMA_DELTA_INDEX,
        "snapshot_ns": snap_start_ns,
        "files_total": files_total,
        "bytes_total": bytes_total,
        "manifest_sha256": manifest_sha,
        "files": new_files,
    }
    return {
        "index": index_obj,
        "mode": "full" if prev_index is None else "delta",
        "files_total": files_total,
        "files_hashed": files_hashed,
        "files_cache_hit": files_cache_hit,
        "files_racy_rehashed": files_racy_rehashed,
        "bytes_total": bytes_total,
        "bytes_read": bytes_read,
        "wall_ns": wall_ns,
        "manifest_sha256": manifest_sha,
        "added": sorted(added),
        "removed": removed,
        "modified": sorted(modified),
        "rehashed_unchanged": sorted(rehashed_unchanged),
    }


def full_scan_tree(
    root: Path,
    *,
    exclude_dirs: frozenset[str] = DEFAULT_EXCLUDE_DIRS,
    exclude_root_files: frozenset[str] = DEFAULT_EXCLUDE_ROOT_FILES,
) -> dict[str, Any]:
    return _scan_tree_core(
        root,
        None,
        exclude_dirs=exclude_dirs,
        exclude_root_files=exclude_root_files,
    )


def delta_scan_tree(
    root: Path,
    prev_index: dict[str, Any],
    *,
    racy_window_ns: int = RACY_WINDOW_NS,
    force_verify_paths: frozenset[str] = frozenset(),
    exclude_dirs: frozenset[str] = DEFAULT_EXCLUDE_DIRS,
    exclude_root_files: frozenset[str] = DEFAULT_EXCLUDE_ROOT_FILES,
) -> dict[str, Any]:
    return _scan_tree_core(
        root,
        prev_index,
        racy_window_ns=racy_window_ns,
        force_verify_paths=force_verify_paths,
        exclude_dirs=exclude_dirs,
        exclude_root_files=exclude_root_files,
    )


def parse_sha256sums_file(sums_path: Path) -> tuple[dict[str, str], str]:
    """Read an existing `SHA256SUMS` file (e.g., `publish/aletheia-corpus/SHA256SUMS`) and compute its canonical hash."""
    raw = sums_path.read_bytes()
    text = raw.decode("utf-8", "strict")
    entries: dict[str, str] = {}
    for lineno, line in enumerate(text.splitlines(), start=1):
        require_ok(len(line) > 66 and line[64:66] == "  ", "BAD_SHA256SUMS", f"line {lineno}: invalid format")
        digest = line[:64]
        rel = line[66:]
        require_ok(rel not in entries, "DUP_SHA256SUMS", f"duplicate entry {rel}")
        entries[rel] = digest
    h = hashlib.sha256()
    for rel in sorted(entries.keys()):
        h.update(f"{entries[rel]}  {rel}\n".encode("utf-8"))
    return entries, h.hexdigest()


# ---------------------------------------------------------------------------
# Segmented Append-Only Log Delta & Monolithic-Inode Obstruction (O-DELTA-INODE)
# ---------------------------------------------------------------------------


def build_segmented_log_workspace(
    dest_dir: Path,
    source_bytes: bytes,
    *,
    segment_bytes: int = 131072,
) -> list[str]:
    """Split `source_bytes` cleanly on newline boundaries into immutable sealed prefix segments + active tail."""
    seg_cap = require_int(segment_bytes, "segment_bytes", lo=1024)
    dest_dir.mkdir(parents=True, exist_ok=True)
    rel_names: list[str] = []
    start = 0
    total = len(source_bytes)
    part_idx = 0
    while start < total:
        end = min(start + seg_cap, total)
        if end < total:
            nl = source_bytes.rfind(b"\n", start, end)
            if nl > start:
                end = nl + 1
        chunk = source_bytes[start:end]
        name = f"seg_{part_idx:04d}.log"
        fp = dest_dir.joinpath(name)
        fp.write_bytes(chunk)
        rel_names.append(name)
        start = end
        part_idx += 1
    if not rel_names:
        name = "seg_0000.log"
        dest_dir.joinpath(name).write_bytes(b"")
        rel_names.append(name)
    return rel_names


def _backdate_index_past_racy_window(index_obj: dict[str, Any], offset_ns: int = 10_000_000_000) -> dict[str, Any]:
    """Return a copy of `index_obj` with `snapshot_ns` shifted forward by `offset_ns` (simulating a sealed older index)."""
    cloned = json.loads(json.dumps(index_obj))
    cloned["snapshot_ns"] = int(cloned["snapshot_ns"]) + offset_ns
    return cloned


def probe_monolithic_inode_obstruction(work_dir: Path, initial_payload: bytes, append_payload: bytes) -> dict[str, Any]:
    """Explicit Law-5 / CS-06 proof of `O-DELTA-INODE`:

    On a single monolithic mutable file, mutating byte 0 AND appending `append_payload`
    shares one inode (`st_ctime_ns` changes for both valid append and prefix tamper).
    A naive O(Delta) tail-only reader seeks directly to `old_size` and MISSES the prefix
    tamper. By contrast, rotating sealed prefix segments + active tail catches the prefix
    tamper with 100% certainty while still reading only the active tail on clean appends.
    """
    require_ok(len(initial_payload) >= 64, "PAYLOAD_TOO_SMALL", "initial_payload must be >= 64 bytes")
    mono_dir = work_dir.joinpath("mono_obstr")
    seg_dir = work_dir.joinpath("seg_obstr")
    mono_dir.mkdir(parents=True, exist_ok=True)
    seg_dir.mkdir(parents=True, exist_ok=True)

    mono_file = mono_dir.joinpath("monolithic.log")
    mono_file.write_bytes(initial_payload)
    old_size = len(initial_payload)
    orig_full_sha = hashlib.sha256(initial_payload + append_payload).hexdigest()

    # Construct a tampered payload where byte 0 is flipped AND the genuine tail is appended
    b0 = bytes([initial_payload[0] ^ 0x01])
    tampered_bytes = b0 + initial_payload[1:] + append_payload
    mono_file.write_bytes(tampered_bytes)

    # Naive tail-only verifier seeks to old_size and checks only the appended tail bytes
    with mono_file.open("rb") as fh:
        fh.seek(old_size)
        tail_read = fh.read()
    naive_tail_believes_clean = tail_read == append_payload
    actual_sha_matches = hashlib.sha256(mono_file.read_bytes()).hexdigest() == orig_full_sha
    naive_missed_prefix_tamper = naive_tail_believes_clean and (not actual_sha_matches)

    # Segmented log catches prefix tamper in sealed seg_0000.log immediately via delta_scan_tree!
    seg_names = build_segmented_log_workspace(seg_dir, initial_payload, segment_bytes=max(1024, len(initial_payload) // 4))
    base_res = full_scan_tree(seg_dir)
    # Age snapshot past racy window to test genuine steady-state ctime detection too
    aged_idx = _backdate_index_past_racy_window(base_res["index"])
    # Tamper sealed seg_0000.log in-place with SAME size AND restored SAME mtime!
    seg0 = seg_dir.joinpath(seg_names[0])
    st0 = seg0.lstat()
    orig0 = seg0.read_bytes()
    seg0.write_bytes(bytes([orig0[0] ^ 0x01]) + orig0[1:])
    os.utime(seg0, ns=(st0.st_atime_ns, st0.st_mtime_ns))
    # Also append cleanly to the active tail segment
    tail_seg = seg_dir.joinpath(seg_names[-1])
    tail_seg.write_bytes(tail_seg.read_bytes() + append_payload)

    seg_delta = delta_scan_tree(seg_dir, aged_idx)
    segmented_caught_prefix_tamper = seg_names[0] in seg_delta["modified"]

    return {
        "obstruction_id": "O-DELTA-INODE",
        "naive_tail_missed_prefix_tamper": naive_missed_prefix_tamper,
        "segmented_delta_caught_prefix_tamper": segmented_caught_prefix_tamper,
        "tampered_sealed_segment": seg_names[0],
        "active_tail_segment": seg_names[-1],
        "modified_detected": seg_delta["modified"],
    }


# ---------------------------------------------------------------------------
# Adversarial R5 Tamper Battery (0 Missed Edits)
# ---------------------------------------------------------------------------


def run_adversarial_tamper_suite() -> dict[str, Any]:
    """Run 7 adversarial R5 tamper tests in an isolated private temp dir.

    Zero live files touched; deterministic canonical output across `3x -I`.
    """
    with tempfile.TemporaryDirectory(prefix="s177_delta_r5_") as td:
        root = Path(td)
        tree = root.joinpath("corpus_tree")
        sub = tree.joinpath("sub")
        sub.mkdir(parents=True)
        for i in range(20):
            payload = (f"aletheia-record-{i:03d}-" + ("X" * 4096) + "\n").encode("ascii")
            tree.joinpath(f"file_{i:02d}.txt").write_bytes(payload)
        sub.joinpath("nested.txt").write_bytes(b"nested-verified-payload-0001\n")

        # Initial full scan
        base_full = full_scan_tree(tree)
        # Age index snapshot past racy window so clean files hit cache, then verify 0-delta parity
        aged_idx = _backdate_index_past_racy_window(base_full["index"])
        clean_delta = delta_scan_tree(tree, aged_idx)
        clean_parity_ok = (
            clean_delta["manifest_sha256"] == base_full["manifest_sha256"]
            and clean_delta["bytes_read"] == 0
            and clean_delta["files_cache_hit"] == 21
            and clean_delta["files_hashed"] == 0
        )

        # Tamper 1: SAME SIZE + SAME MTIME (os.utime rollback) AFTER racy window -> caught via st_ctime_ns!
        f_t1 = tree.joinpath("file_03.txt")
        st_t1 = f_t1.lstat()
        orig_t1 = f_t1.read_bytes()
        tampered_t1 = b"Z" + orig_t1[1:]
        require_ok(len(tampered_t1) == len(orig_t1), "TEST_LEN", "must keep identical size")
        f_t1.write_bytes(tampered_t1)
        os.utime(f_t1, ns=(st_t1.st_atime_ns, st_t1.st_mtime_ns))
        st_t1_after = f_t1.lstat()
        same_size_and_mtime = (
            st_t1_after.st_size == st_t1.st_size and st_t1_after.st_mtime_ns == st_t1.st_mtime_ns
        )
        res_t1 = delta_scan_tree(tree, aged_idx)
        full_t1 = full_scan_tree(tree)
        caught_same_size_same_mtime = (
            same_size_and_mtime
            and "file_03.txt" in res_t1["modified"]
            and res_t1["manifest_sha256"] == full_t1["manifest_sha256"]
            and res_t1["manifest_sha256"] != base_full["manifest_sha256"]
        )
        # Restore file_03.txt and rebuild clean baseline
        f_t1.write_bytes(orig_t1)
        base_full2 = full_scan_tree(tree)

        # Tamper 2: SAME-TICK RACY TAMPER (immediate write + utime rollback inside 50 ms racy window!)
        f_t2 = tree.joinpath("file_07.txt")
        st_t2 = f_t2.lstat()
        orig_t2 = f_t2.read_bytes()
        f_t2.write_bytes(b"Q" + orig_t2[1:])
        os.utime(f_t2, ns=(st_t2.st_atime_ns, st_t2.st_mtime_ns))
        # Simulate identical stat_sig (even if kernel timer tick did not advance ctime_ns!) by using live snapshot_ns
        faked_same_tick_idx = json.loads(json.dumps(base_full2["index"]))
        faked_same_tick_idx["files"]["file_07.txt"]["stat_sig"] = _stat_sig_dict(f_t2.lstat())
        res_t2 = delta_scan_tree(tree, faked_same_tick_idx)
        full_t2 = full_scan_tree(tree)
        caught_same_tick_racy = (
            "file_07.txt" in res_t2["modified"]
            and res_t2["files_racy_rehashed"] >= 1
            and res_t2["manifest_sha256"] == full_t2["manifest_sha256"]
        )
        f_t2.write_bytes(orig_t2)
        aged_idx2 = _backdate_index_past_racy_window(full_scan_tree(tree)["index"])

        # Tamper 3: SYMLINK LEAF TAMPER -> fail-closed SYMLINK_TAMPER
        ext_decoy = root.joinpath("decoy.txt")
        ext_decoy.write_bytes(orig_t1)
        f_t3 = tree.joinpath("file_11.txt")
        orig_t3 = f_t3.read_bytes()
        f_t3.unlink()
        f_t3.symlink_to(ext_decoy)
        t3_code = ""
        try:
            delta_scan_tree(tree, aged_idx2)
        except DeltaFlowError as exc:
            t3_code = exc.code
        caught_symlink_leaf = t3_code == "SYMLINK_TAMPER"
        f_t3.unlink()
        f_t3.write_bytes(orig_t3)

        # Tamper 4: SYMLINK DIRECTORY TAMPER -> fail-closed SYMLINK_TAMPER
        ext_dir = root.joinpath("ext_dir")
        ext_dir.mkdir()
        ext_dir.joinpath("nested.txt").write_bytes(b"nested-verified-payload-0001\n")
        orig_nested = sub.joinpath("nested.txt").read_bytes()
        sub.joinpath("nested.txt").unlink()
        sub.rmdir()
        sub.symlink_to(ext_dir)
        t4_code = ""
        try:
            delta_scan_tree(tree, aged_idx2)
        except DeltaFlowError as exc:
            t4_code = exc.code
        caught_symlink_dir = t4_code in ("SYMLINK_TAMPER", "SYMLINK_DIR_TAMPER")
        sub.unlink()
        sub.mkdir()
        sub.joinpath("nested.txt").write_bytes(orig_nested)

        # Tamper 5: HARDLINK TAMPER (st_nlink == 2) -> fail-closed HARDLINK_TAMPER
        f_t5 = tree.joinpath("file_15.txt")
        hl_alias = root.joinpath("hardlink_alias.txt")
        os.link(f_t5, hl_alias)
        t5_code = ""
        try:
            delta_scan_tree(tree, aged_idx2)
        except DeltaFlowError as exc:
            t5_code = exc.code
        caught_hardlink = t5_code == "HARDLINK_TAMPER"
        hl_alias.unlink()

        # Tamper 6: SILENT DELETE + INJECT -> exact diff & manifest parity
        aged_idx3 = _backdate_index_past_racy_window(full_scan_tree(tree)["index"])
        f_del = tree.joinpath("file_19.txt")
        orig_del = f_del.read_bytes()
        f_del.unlink()
        f_add = tree.joinpath("injected_99.txt")
        f_add.write_bytes(b"injected-untracked-file\n")
        res_t6 = delta_scan_tree(tree, aged_idx3)
        full_t6 = full_scan_tree(tree)
        caught_delete_and_inject = (
            res_t6["removed"] == ["file_19.txt"]
            and res_t6["added"] == ["injected_99.txt"]
            and res_t6["manifest_sha256"] == full_t6["manifest_sha256"]
            and res_t6["bytes_read"] == len(b"injected-untracked-file\n")
        )
        f_add.unlink()
        f_del.write_bytes(orig_del)

        # Tamper 7: O-DELTA-INODE Monolithic prefix tamper vs Segmented delta flow
        init_log = b"".join(f"2026-11-27T00:{i:02d}:00Z | AUDIT_ROW | sha={i:064x}\n".encode("ascii") for i in range(60))
        app_log = b"2026-11-27T01:00:00Z | AUDIT_ROW | NEW_APPENDED_ENTRY\n"
        obstr = probe_monolithic_inode_obstruction(root.joinpath("obstr_probe"), init_log, app_log)

        checks = {
            "clean_0delta_parity_and_zero_bytes": clean_parity_ok,
            "same_size_same_mtime_tamper_caught": caught_same_size_same_mtime,
            "same_tick_racy_tamper_caught": caught_same_tick_racy,
            "symlink_leaf_tamper_rejected": caught_symlink_leaf,
            "symlink_dir_tamper_rejected": caught_symlink_dir,
            "hardlink_tamper_rejected": caught_hardlink,
            "silent_delete_and_inject_caught": caught_delete_and_inject,
            "monolithic_inode_obstruction_proven": bool(
                obstr["naive_tail_missed_prefix_tamper"] and obstr["segmented_delta_caught_prefix_tamper"]
            ),
        }
        missed = sum(0 if ok else 1 for ok in checks.values())
        return {
            "checks": checks,
            "all_passed": missed == 0,
            "missed_tamper_edits": missed,
            "tamper_codes": {
                "symlink_leaf": t3_code,
                "symlink_dir": t4_code,
                "hardlink": t5_code,
            },
            "monolithic_obstruction": obstr,
        }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-Q71a Laminar Incremental Delta Flow", allow_abbrev=False)
    parser.add_argument("--self-test", action="store_true", help="Run deterministic R5 tamper & parity self-test")
    args = parser.parse_args(sys.argv[1:] if argv is None else argv)
    try:
        if args.self_test:
            res = run_adversarial_tamper_suite()
            require_ok(res["all_passed"] is True, "SELFTEST_FAILED", "one or more R5 delta checks failed")
            payload = {
                "schema": SCHEMA_SELF_TEST,
                "racy_window_ns": RACY_WINDOW_NS,
                "self_test_passed": True,
                "missed_tamper_edits": res["missed_tamper_edits"],
                "checks": res["checks"],
                "tamper_codes": res["tamper_codes"],
                "obstruction_id": res["monolithic_obstruction"]["obstruction_id"],
            }
            sys.stdout.buffer.write(canonical_json_bytes(payload))
            return 0
        parser.print_help()
        return 0
    except DeltaFlowError as exc:
        sys.stderr.write(f"ERROR [{exc.code}]: {exc.message}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
