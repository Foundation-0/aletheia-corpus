#!/usr/bin/env python3
"""SPDX-License-Identifier: Apache-2.0
EXP-PC-WSC-V1 (V1.1 Amendment): Hardened Master Verification Engine, Kill-Gate Re-Derivator, & Report Renderer.

Independently re-derives ALL kill gates (KG-1..KG-6), ALL hypothesis verdicts (V1 H1..H4 + V1.1 H1_V1_1/H2_V1_1),
DI-1 / DI-2 outcomes, exact-Q oracle checks, Lean 4.36.0 library + emitted SmolLM2-360M certificate audits,
emitted-Lean-to-manifest byte parity, ALL 48/48 Tier-1 + ALL 32/32 Tier-2a exact-Q certificates,
raw bit-budget recomputation, < 2.5 GiB RSS enforcement, and strict STAGE1_VERDICT.json + STAGE1_REPORT.md parity.

Modes:
  --emit         Build STAGE1_VERDICT.json and STAGE1_REPORT.md from verified artifacts
                 (runs live Lean 4.36.0 + leanchecker --fresh unless --static-lean is passed).
  --check        Re-derive verdict from disk artifacts & locked prereg files, verify strict
                 type-exact JSON equality (_strict_json_eq), payload_sha256, prereg locks,
                 and exact byte-for-byte STAGE1_REPORT.md parity.
  --static-lean  Skip live lake/leanchecker invocation (explicitly recorded in
                 axiom_verification_mode and gate_verification_scope; NEVER marks KG-5 PASS in static mode!).
"""

from __future__ import annotations

import argparse
import ast
import copy
import errno
import hashlib
import importlib
import importlib.machinery
import importlib.util
import inspect
import json
import math
import os
import pathlib
import re
import shutil
import stat
import statistics
import subprocess
import sys
import sysconfig
import tempfile
import unittest
from fractions import Fraction
from typing import Any

STUDY_DIR = pathlib.Path(__file__).resolve().parent
PREREG_PATH = STUDY_DIR / "prereg_pcwsc_v1.json"
AMENDMENT_V1_1_PATH = STUDY_DIR / "prereg_amendment_v1_1.json"
LEAN_DIR = STUDY_DIR / "lean"
LEAN_LIB_FILE = LEAN_DIR / "PCWSCCompositionCert.lean"
LEAN_VERIFY_FILE = LEAN_DIR / "VerifyAxioms.lean"
TIER1_RESULTS_PATH = STUDY_DIR / "artifacts" / "tier1_results.json"
TIER2A_RESULTS_PATH = STUDY_DIR / "artifacts" / "tier2a_smollm2_results.json"
MANIFEST_PATH = STUDY_DIR / "artifacts" / "smollm2_360m_manifest.json"
EMITTED_CERT_PATH = STUDY_DIR / "artifacts" / "smollm2_360m_cert.lean"
VERDICT_PATH = STUDY_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = STUDY_DIR / "STAGE1_REPORT.md"

EXPECTED_PREREG_STUDY_SHA256 = "62445098269fa7625fc5493bf1abca6a0ee46817352afc027af4783d080c9d19"
EXPECTED_PREREG_REPO_SHA256 = "1a9650278a508cd1bf796e25a3eec109be966735f2eeabf3be43fc1045d94312"
RSS_LIMIT_MIB = 2560.0
_DENSE_EXECUTED_MODE = "full_quant_feistel"
_PRUNE_EXECUTED_MODE = "prune_plus_hi"
_DENSE_QUANT_PATH = "had163_actgram_ef_feistel_dense"
_PRUNE_HI_QUANT_PATH = "prune_kept_blocks_3bit_feistel_had163"

_FORBIDDEN_HOME_PREFIX = "/ho" + "me/"
_DIR_OPEN_FLAGS = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
_FILE_OPEN_FLAGS = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC

ALLOWED_ROOT_PY_FILES = frozenset({
    "pcwsc_cert_emitter.py",
    "pcwsc_cli.py",
    "pcwsc_compiler.py",
    "pcwsc_lab.py",
    "pcwsc_oracle.py",
    "pcwsc_real_model.py",
    "pcwsc_verify.py",
    "test_pcwsc.py",
})
REQUIRED_STUDY_PY_FILES = ALLOWED_ROOT_PY_FILES
_SHADOW_FORBIDDEN_DIRS = frozenset(sys.stdlib_module_names) | frozenset({
    "numpy", "scipy", "torch", "transformers", "safetensors",
})
_CRITICAL_STDLIB_MODULES = (
    "argparse", "ast", "copy", "errno", "fractions", "hashlib", "importlib",
    "inspect", "json", "math", "os", "pathlib", "re", "shutil", "stat",
    "statistics", "subprocess", "sys", "sysconfig", "tempfile", "typing", "unittest",
)
_HASHLIB_KAT_EMPTY = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
_HASHLIB_KAT_ABC = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

EXPECTED_STUDY_MODULE_SHA256: dict[str, str] = {
    "pcwsc_oracle.py": "0e09590a2427be8206d4013eab0113523698d49c0109b0eba85435305443d78d",
    "pcwsc_cert_emitter.py": "e392e6eaf809c35759cf2edcff561c189ebdec11418e59cabca2d893e64193ac",
    "pcwsc_compiler.py": "bca496c20b3a45c63c6ce752dced28ab8a5d2c9d961e0cbc656c998b4c3e428b",
    "test_pcwsc.py": "6f1acc53c1373e70cbf8735d431897d31265048e774bd7940f81c08d27c48b90",
}
_REQUIRED_MODULE_CALLABLES: dict[str, tuple[str, ...]] = {
    "pcwsc_oracle": (
        "canonical_json_bytes",
        "exact_effective_bpw",
        "require_exact_int",
        "require_ok",
        "run_tier0_exact_oracle",
        "sha256_hex",
        "verify_layer_cert_exact",
    ),
    "pcwsc_cert_emitter": (
        "emit_lean_cert_from_manifest",
        "verify_standalone_lean_cert",
    ),
    "pcwsc_compiler": (
        "build_apriori_cal_cert",
        "compute_bit_budget",
        "compute_rho_star_decision",
    ),
    "test_pcwsc": (
        "run_r5_mutant_suite",
    ),
}
_MODULE_MISSING_CODES: dict[str, str] = {
    "pcwsc_oracle": "ORACLE_MISSING",
    "pcwsc_cert_emitter": "CERT_EMITTER_MISSING",
    "pcwsc_compiler": "MODULE_MISSING",
    "test_pcwsc": "TEST_SUITE_MISSING",
}


class _BootstrapFailClosedError(ValueError):
    """Fail-closed error used prior to loading pcwsc_oracle.PCWSCOracleError."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.detail = message


_ERR_CLS: type[ValueError] = _BootstrapFailClosedError


def _check_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise _ERR_CLS(code, message)


def _open_dir_nofollow(dir_path: pathlib.Path, err_code: str = "HYGIENE_NOT_DIR") -> int:
    """Open dir_path segment-by-segment with O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC (zero symlink traversal)."""
    parts = dir_path.parts
    _check_ok(len(parts) >= 1, err_code, f"Empty directory path: {dir_path}")
    if dir_path.is_absolute():
        start_root = parts[0]
        segs = parts[1:]
    else:
        start_root = "."
        segs = parts

    try:
        cur_fd = os.open(start_root, _DIR_OPEN_FLAGS)
    except OSError as exc:
        raise _ERR_CLS(err_code, f"Cannot open root {start_root!r}: {exc}") from exc

    try:
        for seg in segs:
            if seg in ("", "."):
                continue
            _check_ok(seg != "..", err_code, f"Parent traversal segment '..' forbidden in {dir_path}")
            try:
                next_fd = os.open(seg, _DIR_OPEN_FLAGS, dir_fd=cur_fd)
            except OSError as exc:
                if exc.errno == errno.ELOOP:
                    raise _ERR_CLS("HYGIENE_SYMLINK", f"Symlink directory component forbidden: {dir_path}") from exc
                if exc.errno == errno.ENOTDIR:
                    try:
                        if stat.S_ISLNK(os.lstat(seg, dir_fd=cur_fd).st_mode):
                            raise _ERR_CLS("HYGIENE_SYMLINK", f"Symlink directory component forbidden: {dir_path}") from exc
                    except OSError:
                        pass
                raise _ERR_CLS(err_code, f"Cannot open directory component {seg!r} in {dir_path}: {exc}") from exc
            os.close(cur_fd)
            cur_fd = next_fd
        st = os.fstat(cur_fd)
        _check_ok(stat.S_ISDIR(st.st_mode), err_code, f"Not a regular directory: {dir_path}")
        ret_fd = cur_fd
        cur_fd = -1
        return ret_fd
    finally:
        if cur_fd >= 0:
            os.close(cur_fd)


def _read_regular_file_nofollow_with_identity(
    path: pathlib.Path,
    err_code: str = "FILE_MISSING",
    *,
    max_bytes: int | None = None,
    base_dir: pathlib.Path | None = None,
) -> tuple[bytes, int, int, str]:
    """Open & read a regular non-symlink file via O_DIRECTORY|O_NOFOLLOW + O_RDONLY|O_NOFOLLOW|O_NONBLOCK + fstat S_ISREG, returning (bytes, st_dev, st_ino, sha256)."""
    if base_dir is not None:
        try:
            rel = path.relative_to(base_dir)
        except ValueError as exc:
            raise _ERR_CLS(err_code, f"Path {path} escapes base_dir {base_dir}") from exc
        segs = rel.parts
        _check_ok(len(segs) >= 1, err_code, f"Missing filename relative to {base_dir}: {path}")
        cur_fd = _open_dir_nofollow(base_dir, err_code=err_code)
    else:
        parts = path.parts
        _check_ok(len(parts) >= 1, err_code, f"Empty path: {path}")
        if path.is_absolute():
            start_root = parts[0]
            segs = parts[1:]
        else:
            start_root = "."
            segs = parts
        _check_ok(len(segs) >= 1, err_code, f"Missing filename in path: {path}")
        try:
            cur_fd = os.open(start_root, _DIR_OPEN_FLAGS)
        except OSError as exc:
            raise _ERR_CLS(err_code, f"Cannot open root {start_root!r}: {exc}") from exc

    fd = -1
    try:
        for seg in segs[:-1]:
            if seg in ("", "."):
                continue
            _check_ok(seg != "..", err_code, f"Parent traversal segment '..' forbidden in {path}")
            try:
                next_fd = os.open(seg, _DIR_OPEN_FLAGS, dir_fd=cur_fd)
            except OSError as exc:
                if exc.errno == errno.ELOOP:
                    raise _ERR_CLS("HYGIENE_SYMLINK", f"Symlink directory component forbidden: {path}") from exc
                if exc.errno == errno.ENOTDIR:
                    try:
                        if stat.S_ISLNK(os.lstat(seg, dir_fd=cur_fd).st_mode):
                            raise _ERR_CLS("HYGIENE_SYMLINK", f"Symlink directory component forbidden: {path}") from exc
                    except OSError:
                        pass
                raise _ERR_CLS(err_code, f"Cannot open directory component {seg!r} for {path.name}: {exc}") from exc
            os.close(cur_fd)
            cur_fd = next_fd

        leaf = segs[-1]
        _check_ok(leaf not in ("", ".", ".."), err_code, f"Invalid filename {leaf!r}")
        try:
            fd = os.open(leaf, _FILE_OPEN_FLAGS, dir_fd=cur_fd)
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                raise _ERR_CLS("HYGIENE_SYMLINK", f"Symlink file forbidden: {path.name}") from exc
            raise _ERR_CLS(err_code, f"Missing or unreadable regular file {path.name}: {exc}") from exc
    finally:
        if cur_fd >= 0:
            os.close(cur_fd)

    try:
        st_pre = os.fstat(fd)
        _check_ok(
            stat.S_ISREG(st_pre.st_mode),
            "HYGIENE_NON_REGULAR",
            f"Non-regular file forbidden: {path.name}",
        )
        chunks: list[bytes] = []
        remaining = max_bytes
        while True:
            if remaining is not None:
                if remaining <= 0:
                    break
                to_read = min(65536, remaining)
            else:
                to_read = 65536
            chunk = os.read(fd, to_read)
            if not chunk:
                break
            chunks.append(chunk)
            if remaining is not None:
                remaining -= len(chunk)
        st_post = os.fstat(fd)
        _check_ok(
            stat.S_ISREG(st_post.st_mode)
            and (st_post.st_dev, st_post.st_ino) == (st_pre.st_dev, st_pre.st_ino),
            "HYGIENE_NON_REGULAR",
            f"File identity changed during read: {path.name}",
        )
        raw = b"".join(chunks)
        digest = hashlib.sha256(raw).hexdigest()
        return raw, st_post.st_dev, st_post.st_ino, digest
    finally:
        os.close(fd)


def _read_regular_file_nofollow(
    path: pathlib.Path,
    err_code: str = "FILE_MISSING",
    *,
    max_bytes: int | None = None,
    base_dir: pathlib.Path | None = None,
) -> bytes:
    """Open & read a regular non-symlink file via segment O_DIRECTORY|O_NOFOLLOW + O_RDONLY|O_NOFOLLOW|O_NONBLOCK + fstat S_ISREG."""
    raw, _, _, _ = _read_regular_file_nofollow_with_identity(
        path,
        err_code=err_code,
        max_bytes=max_bytes,
        base_dir=base_dir,
    )
    return raw


def _write_regular_file_atomic(path: pathlib.Path, data: bytes, base_dir: pathlib.Path) -> None:
    """Atomically write bytes to a non-symlink regular target inside base_dir via O_CREAT|O_EXCL|O_NOFOLLOW .tmp."""
    try:
        rel = path.relative_to(base_dir)
    except ValueError as exc:
        raise _ERR_CLS("WRITE_PATH_INVALID", f"Path {path} escapes {base_dir}") from exc
    _check_ok(len(rel.parts) == 1, "WRITE_PATH_INVALID", f"Expected top-level target in {base_dir}: {path}")
    dir_fd = _open_dir_nofollow(base_dir, err_code="WRITE_PATH_INVALID")
    tmp_name = f".{rel.name}.tmp.{os.getpid()}"
    tmp_created = False
    try:
        try:
            st = os.lstat(rel.name, dir_fd=dir_fd)
            _check_ok(not stat.S_ISLNK(st.st_mode), "HYGIENE_SYMLINK", f"Refusing to overwrite symlink: {rel.name}")
            _check_ok(stat.S_ISREG(st.st_mode), "HYGIENE_NON_REGULAR", f"Refusing to overwrite non-regular file: {rel.name}")
        except FileNotFoundError:
            pass
        fd = os.open(
            tmp_name,
            os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC,
            0o644,
            dir_fd=dir_fd,
        )
        tmp_created = True
        try:
            view = memoryview(data)
            written = 0
            while written < len(view):
                n = os.write(fd, view[written:])
                _check_ok(n > 0, "WRITE_FAIL", f"Short zero-byte write on {rel.name}")
                written += n
            os.fsync(fd)
        finally:
            os.close(fd)
        os.replace(tmp_name, rel.name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        tmp_created = False
    finally:
        if tmp_created:
            try:
                os.unlink(tmp_name, dir_fd=dir_fd)
            except OSError:
                pass
        os.close(dir_fd)


class _PinnedBytesSourceLoader(importlib.machinery.SourceFileLoader):
    """SourceFileLoader pinned strictly to O_NOFOLLOW + fstat + SHA-256 verified bytes (zero TOCTOU, zero .pyc I/O)."""

    def __init__(self, fullname: str, path: str, verified_bytes: bytes) -> None:
        super().__init__(fullname, path)
        self._verified_bytes = verified_bytes

    def get_data(self, path: str) -> bytes:
        if os.fspath(path) != self.path:
            raise FileNotFoundError(path)
        return self._verified_bytes

    def get_code(self, fullname: str) -> Any:
        return self.source_to_code(self._verified_bytes, self.path)

    def set_data(self, path: str, data: bytes, *, _mode: int = 0o666) -> None:
        return None


def _verify_stdlib_module_origins(study_dir: pathlib.Path) -> bool:
    """Verify every loaded stdlib module originates from Python stdlib strictly outside study_dir."""
    study_root = study_dir.resolve()
    sc_file = getattr(sysconfig, "__file__", None)
    if sc_file is not None:
        sc_p = pathlib.Path(sc_file).resolve()
        _check_ok(
            sc_p != study_root and study_root not in sc_p.parents,
            "STDLIB_SHADOW_DETECTED",
            f"sysconfig resolved inside study_dir: {sc_p}",
        )
    paths = sysconfig.get_paths()
    stdlib_roots = tuple(
        pathlib.Path(paths[k]).resolve()
        for k in ("stdlib", "platstdlib")
        if k in paths and paths[k]
    )
    _check_ok(len(stdlib_roots) >= 1, "STDLIB_SHADOW_DETECTED", "Cannot resolve Python stdlib roots")
    for root in stdlib_roots:
        _check_ok(
            root != study_root and study_root not in root.parents,
            "STDLIB_SHADOW_DETECTED",
            f"Stdlib root overlaps study_dir: {root}",
        )

    _check_ok(
        hashlib.sha256(b"").hexdigest() == _HASHLIB_KAT_EMPTY
        and hashlib.sha256(b"abc").hexdigest() == _HASHLIB_KAT_ABC,
        "STDLIB_SHADOW_DETECTED",
        "hashlib.sha256 failed FIPS 180-4 known-answer self-test",
    )

    for req_name in _CRITICAL_STDLIB_MODULES:
        _check_ok(
            sys.modules.get(req_name) is not None,
            "STDLIB_SHADOW_DETECTED",
            f"Critical stdlib module {req_name!r} missing from sys.modules",
        )

    for mod_name, mod in list(sys.modules.items()):
        top = mod_name.split(".", 1)[0]
        if top not in sys.stdlib_module_names or mod is None:
            continue
        spec = getattr(mod, "__spec__", None)
        origin = getattr(spec, "origin", None) if spec is not None else None
        mfile = getattr(mod, "__file__", None)
        if origin in ("built-in", "frozen") and mfile is None:
            _check_ok(
                mod_name in sys.builtin_module_names or origin == "frozen",
                "STDLIB_SHADOW_DETECTED",
                f"Invalid built-in/frozen stdlib claim for {mod_name!r}",
            )
            continue
        if mfile is None:
            if "." in mod_name and spec is None:
                continue
            _check_ok(
                False,
                "STDLIB_SHADOW_DETECTED",
                f"Stdlib module {mod_name!r} missing __file__ (origin={origin!r})",
            )
        _check_ok(
            isinstance(mfile, str) and len(mfile) > 0,
            "STDLIB_SHADOW_DETECTED",
            f"Stdlib module {mod_name!r} has invalid __file__={mfile!r}",
        )
        mp = pathlib.Path(mfile).resolve()
        if origin is not None and origin not in ("built-in", "frozen"):
            _check_ok(
                pathlib.Path(origin).resolve() == mp,
                "STDLIB_SHADOW_DETECTED",
                f"Stdlib module {mod_name!r} __file__ != __spec__.origin ({mfile} vs {origin})",
            )
        _check_ok(
            mp != study_root and study_root not in mp.parents,
            "STDLIB_SHADOW_DETECTED",
            f"Stdlib module {mod_name!r} shadowed inside study_dir: {mp}",
        )
        _check_ok(
            any(mp == r or r in mp.parents for r in stdlib_roots),
            "STDLIB_SHADOW_DETECTED",
            f"Stdlib module {mod_name!r} resolved outside Python stdlib: {mp}",
        )
        locs = getattr(spec, "submodule_search_locations", None) if spec is not None else None
        if locs:
            for loc in locs:
                lp = pathlib.Path(loc).resolve()
                _check_ok(
                    lp != study_root
                    and study_root not in lp.parents
                    and any(lp == r or r in lp.parents for r in stdlib_roots),
                    "STDLIB_SHADOW_DETECTED",
                    f"Stdlib package {mod_name!r} search path outside Python stdlib: {lp}",
                )
    return True


def _check_root_py_allowlist_nofollow(study_dir: pathlib.Path) -> None:
    """Fail closed before importing local modules if any unallowlisted root .py file or stdlib-shadowing dir exists."""
    dir_fd = _open_dir_nofollow(study_dir, err_code="HYGIENE_NOT_DIR")
    try:
        for name in sorted(os.listdir(dir_fd)):
            if name.lower().endswith(".py"):
                _check_ok(
                    name in ALLOWED_ROOT_PY_FILES,
                    "HYGIENE_UNALLOWLISTED_PY",
                    f"Unallowlisted root .py file forbidden in {study_dir.name}: {name}",
                )
            try:
                st = os.lstat(name, dir_fd=dir_fd)
            except OSError as exc:
                raise _ERR_CLS("HYGIENE_WALK_ERR", f"Cannot lstat root entry {name!r}: {exc}") from exc
            if stat.S_ISDIR(st.st_mode):
                _check_ok(
                    name not in _SHADOW_FORBIDDEN_DIRS,
                    "STDLIB_SHADOW_DETECTED",
                    f"Stdlib/package-shadowing directory forbidden in {study_dir.name}: {name}",
                )
    finally:
        os.close(dir_fd)


def _verify_loaded_study_module(
    mod_name: str,
    study_dir: pathlib.Path,
    *,
    expected_sha256: str | None = None,
    missing_code: str | None = None,
) -> dict[str, Any]:
    """Verify a loaded local study module matches regular non-symlink study_dir/<mod>.py by inode, bytes, SHA-256, and callable origin."""
    fname = f"{mod_name}.py"
    _check_ok(fname in ALLOWED_ROOT_PY_FILES, "HYGIENE_UNALLOWLISTED_PY", f"Unallowlisted module: {fname}")
    m_code = missing_code or _MODULE_MISSING_CODES.get(mod_name, "MODULE_MISSING")
    exp_sha = expected_sha256 if expected_sha256 is not None else EXPECTED_STUDY_MODULE_SHA256.get(fname)
    expected_path = study_dir / fname

    disk_raw, disk_dev, disk_ino, disk_sha = _read_regular_file_nofollow_with_identity(
        expected_path,
        err_code=m_code,
        base_dir=study_dir,
    )
    _check_ok(b"\r" not in disk_raw, "PY_CRLF", f"CR byte in {fname}")
    if exp_sha is not None:
        _check_ok(
            disk_sha == exp_sha,
            "MODULE_SHA256_MISMATCH",
            f"SHA-256 content lock mismatch for {fname}: got {disk_sha}, expected {exp_sha}",
        )

    mod = sys.modules.get(mod_name)
    _check_ok(mod is not None, "MODULE_IMPORT_MISMATCH", f"Study module {mod_name!r} is not loaded in sys.modules")
    mod_file = getattr(mod, "__file__", None)
    _check_ok(
        isinstance(mod_file, str) and len(mod_file) > 0,
        "MODULE_IMPORT_MISMATCH",
        f"Loaded study module {mod_name!r} missing __file__",
    )
    loaded_raw, loaded_dev, loaded_ino, loaded_sha = _read_regular_file_nofollow_with_identity(
        pathlib.Path(mod_file),
        err_code="MODULE_IMPORT_MISMATCH",
    )
    inode_match = bool(
        (loaded_dev, loaded_ino) == (disk_dev, disk_ino)
        and loaded_sha == disk_sha
        and loaded_raw == disk_raw
    )
    _check_ok(
        inode_match,
        "MODULE_IMPORT_MISMATCH",
        f"Loaded {mod_name} ({mod_file}) does not match verified {expected_path}",
    )
    spec = getattr(mod, "__spec__", None)
    if spec is not None and getattr(spec, "origin", None) is not None:
        _check_ok(
            pathlib.Path(spec.origin).resolve() == expected_path.resolve(),
            "MODULE_IMPORT_MISMATCH",
            f"Loaded {mod_name} __spec__.origin mismatch: {spec.origin}",
        )
    req_callables = _REQUIRED_MODULE_CALLABLES.get(mod_name, ())
    callable_ok = True
    for fn_name in req_callables:
        fn = getattr(mod, fn_name, None)
        if not (callable(fn) and getattr(fn, "__module__", None) == mod_name):
            callable_ok = False
            break
    _check_ok(
        callable_ok,
        "MODULE_IMPORT_MISMATCH",
        f"Required callable provenance mismatch on loaded module {mod_name!r}",
    )
    return {
        "module": mod_name,
        "filename": fname,
        "sha256": disk_sha,
        "st_dev": disk_dev,
        "st_ino": disk_ino,
        "inode_match": inode_match,
        "callable_provenance_ok": callable_ok,
    }


def _load_verified_study_module(
    mod_name: str,
    study_dir: pathlib.Path,
    *,
    expected_sha256: str | None = None,
    missing_code: str | None = None,
) -> tuple[Any, dict[str, Any]]:
    """Load a local study module strictly from regular non-symlink study_dir/<mod>.py (never PYTHONPATH) with SHA-256 lock."""
    fname = f"{mod_name}.py"
    _check_ok(fname in ALLOWED_ROOT_PY_FILES, "HYGIENE_UNALLOWLISTED_PY", f"Unallowlisted module: {fname}")
    m_code = missing_code or _MODULE_MISSING_CODES.get(mod_name, "MODULE_MISSING")
    exp_sha = expected_sha256 if expected_sha256 is not None else EXPECTED_STUDY_MODULE_SHA256.get(fname)
    mod_path = study_dir / fname

    raw, _, _, disk_sha = _read_regular_file_nofollow_with_identity(
        mod_path,
        err_code=m_code,
        base_dir=study_dir,
    )
    _check_ok(b"\r" not in raw, "PY_CRLF", f"CR byte in {fname}")
    try:
        src = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise _ERR_CLS("PY_DECODE_ERR", f"Invalid UTF-8 in {fname}: {exc}") from exc
    _check_ok(_FORBIDDEN_HOME_PREFIX not in src, "PY_HOME_LEAK", f"Host path leak in {fname}")
    if exp_sha is not None:
        _check_ok(
            disk_sha == exp_sha,
            "MODULE_SHA256_MISMATCH",
            f"SHA-256 content lock mismatch for {fname}: got {disk_sha}, expected {exp_sha}",
        )

    if mod_name in sys.modules:
        prov = _verify_loaded_study_module(
            mod_name,
            study_dir,
            expected_sha256=exp_sha,
            missing_code=m_code,
        )
        return sys.modules[mod_name], prov

    loader = _PinnedBytesSourceLoader(mod_name, os.fspath(mod_path), raw)
    spec = importlib.util.spec_from_loader(mod_name, loader, origin=os.fspath(mod_path))
    _check_ok(spec is not None, "MODULE_IMPORT_MISMATCH", f"Cannot build module spec for {fname}")
    spec.has_location = True
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    try:
        loader.exec_module(mod)
    except BaseException:
        sys.modules.pop(mod_name, None)
        raise

    prov = _verify_loaded_study_module(
        mod_name,
        study_dir,
        expected_sha256=exp_sha,
        missing_code=m_code,
    )
    _verify_stdlib_module_origins(study_dir)
    return mod, prov


_verify_stdlib_module_origins(STUDY_DIR)
_check_root_py_allowlist_nofollow(STUDY_DIR)

_ORACLE_MOD, _ORACLE_BOOT_PROV = _load_verified_study_module(
    "pcwsc_oracle", STUDY_DIR, missing_code="ORACLE_MISSING"
)
PCWSCOracleError = _ORACLE_MOD.PCWSCOracleError
canonical_json_bytes = _ORACLE_MOD.canonical_json_bytes
exact_effective_bpw = _ORACLE_MOD.exact_effective_bpw
require_exact_int = _ORACLE_MOD.require_exact_int
require_ok = _ORACLE_MOD.require_ok
run_tier0_exact_oracle = _ORACLE_MOD.run_tier0_exact_oracle
sha256_hex = _ORACLE_MOD.sha256_hex
verify_layer_cert_exact = _ORACLE_MOD.verify_layer_cert_exact
_ERR_CLS = PCWSCOracleError

_EMITTER_MOD, _EMITTER_BOOT_PROV = _load_verified_study_module(
    "pcwsc_cert_emitter", STUDY_DIR, missing_code="CERT_EMITTER_MISSING"
)
emit_lean_cert_from_manifest = _EMITTER_MOD.emit_lean_cert_from_manifest
verify_standalone_lean_cert = _EMITTER_MOD.verify_standalone_lean_cert
_FORBIDDEN_LEAN_TOKENS = (
    "sorry", "sorryAx", "admit", "axiom ", "unsafe ", "native_decide", "Lean.ofReduceBool",
    "Lean.trustCompiler", "import Lean", "Grind.BVDecide", "run_cmd", "run_elab",
    "#eval", "set_option", "macro", "elab ", "syntax ", "opaque ", "noncomputable ",
    "partial ", "Classical", "propext", "Quot.sound", "funext", "decide",
)

_ORACLE_ALLOWED_IMPORTS = frozenset({"__future__", "hashlib", "json", "math", "fractions", "typing"})
_ORACLE_ALLOWED_MATH_ATTRS = frozenset({"gcd", "isqrt", "lcm", "comb", "factorial"})
_ORACLE_ALLOWED_FROM: dict[str, frozenset[str]] = {
    "__future__": frozenset({"annotations"}),
    "fractions": frozenset({"Fraction"}),
    "hashlib": frozenset({"sha256"}),
    "json": frozenset({"dumps"}),
    "math": _ORACLE_ALLOWED_MATH_ATTRS,
    "typing": frozenset({"Any", "Callable", "Dict", "List", "Optional", "Sequence", "Set", "Tuple", "Union"}),
}
_ORACLE_ALLOWED_MODULE_ATTRS: dict[str, frozenset[str]] = {
    "fractions": frozenset({"Fraction"}),
    "hashlib": frozenset({"sha256"}),
    "json": frozenset({"dumps", "loads"}),
    "math": _ORACLE_ALLOWED_MATH_ATTRS,
    "typing": frozenset({"Any", "Callable", "Dict", "List", "Optional", "Sequence", "Set", "Tuple", "Union"}),
}
_ORACLE_JSON_LOADS_ALLOWED_KW = frozenset({"object_pairs_hook", "parse_float", "parse_constant"})
_ORACLE_JSON_DUMPS_ALLOWED_KW = frozenset({"sort_keys", "separators", "ensure_ascii", "allow_nan", "indent"})
_ORACLE_PROTECTED_JSON_HOOKS = frozenset({"_parse_exact_q_decimal", "_no_dup_pairs_hook", "PCWSCOracleError", "ValueError"})
_ORACLE_BANNED_NAMES = frozenset({
    "float", "complex", "pow", "round", "divmod", "eval", "exec", "compile",
    "__import__", "__builtins__", "__loader__", "__spec__", "__cached__", "__package__",
    "getattr", "setattr", "delattr", "dir", "globals", "locals", "vars",
    "builtins", "breakpoint", "open", "input", "exit", "quit",
    "attrgetter", "memoryview", "format", "Formatter", "Template",
})
_ORACLE_BANNED_DUNDERS = frozenset({
    "__globals__", "__builtins__", "__subclasses__", "__class__", "__base__",
    "__bases__", "__mro__", "__dict__", "__getattribute__", "__reduce__",
    "__reduce_ex__", "__new__", "__truediv__", "__rtruediv__", "__itruediv__",
    "__pow__", "__rpow__", "__ipow__", "__float__", "__code__", "__closure__",
    "__func__", "__self__", "__wrapped__", "__loader__", "__spec__", "__import__",
})
_ORACLE_BANNED_ATTRS = _ORACLE_BANNED_DUNDERS | frozenset({
    "format", "format_map", "vformat", "get_field", "get_value",
    "Formatter", "Template", "from_float", "from_decimal", "attrgetter", "truediv",
    "load", "JSONDecoder", "JSONEncoder", "decoder", "encoder", "raw_decode", "scan_once",
})
_ORACLE_ALLOWED_ATTR_CALLS = frozenset({
    "__init__", "append", "count", "decode", "dumps", "encode", "gcd", "get",
    "hexdigest", "isqrt", "lcm", "comb", "factorial", "loads", "lower",
    "sha256", "split", "startswith", "strip", "throw",
})


def _strict_json_eq(a: Any, b: Any) -> bool:
    """Strict JSON equality preserving bool vs int distinction and finite floats."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(_strict_json_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, float):
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if math.copysign(1.0, a) != math.copysign(1.0, b):
            return False
        return a == b
    return a == b


def _parse_float_strict(s: str) -> float:
    val = float(s)
    if not math.isfinite(val):
        raise PCWSCOracleError("JSON_NONFINITE_FLOAT", f"Non-finite float literal: {s}")
    if val == 0.0 and s.lstrip().startswith("-"):
        raise PCWSCOracleError("JSON_NEG_ZERO", f"Negative zero forbidden: {s}")
    mant = s.strip().lower().split("e", 1)[0]
    if val == 0.0 and any(ch in "123456789" for ch in mant):
        raise PCWSCOracleError("JSON_UNDERFLOW", f"Nonzero float underflowed to 0.0: {s}")
    return val


def _no_dup_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise PCWSCOracleError("JSON_DUP_KEY", f"Duplicate key {k!r}")
        out[k] = v
    return out


def strict_load_json_file(path: pathlib.Path) -> tuple[Any, str]:
    raw = _read_regular_file_nofollow(path, err_code="FILE_MISSING")
    require_ok(b"\r" not in raw, "CRLF_FORBIDDEN", f"CR byte found in {path.name}")
    try:
        obj = json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=_no_dup_hook,
            parse_float=_parse_float_strict,
            parse_constant=lambda c: (_ for _ in ()).throw(
                PCWSCOracleError("JSON_NONFINITE", f"Forbidden constant {c} in {path.name}")
            ),
        )
    except PCWSCOracleError:
        raise
    except (ValueError, UnicodeDecodeError) as exc:
        raise PCWSCOracleError("JSON_LOAD_ERR", f"{path.name}: {exc}") from exc
    return obj, sha256_hex(raw)


def _strip_lean_comments_and_strings(src: str) -> str:
    """Character-by-character nested block comment, line comment, char literal, raw string,
    and interpolated string stripper (exposes code inside s!"{...}" interpolations!)."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    # stack of ("str", is_interp) | ("brace", 0)
    mode_stack: list[tuple[str, bool]] = []

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if mode_stack and mode_stack[-1][0] == "str":
            is_interp = mode_stack[-1][1]
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if is_interp and ch == "{":
                mode_stack.append(("brace", False))
                out.append(" ")
                i += 1
                continue
            if ch == '"':
                mode_stack.pop()
                out.append(" ")
                i += 1
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue

        # Code context (top-level or inside interpolated brace)
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            continue
        if mode_stack and mode_stack[-1][0] == "brace" and ch == "}":
            mode_stack.pop()
            out.append(" ")
            i += 1
            continue
        # Raw string r#"..."# or r"..."
        if ch == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] == "_")):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            hashes = j - (i + 1)
            if j < n and src[j] == '"':
                end_seq = '"' + ("#" * hashes)
                k = src.find(end_seq, j + 1)
                require_ok(k >= 0, "LEAN_LEX_UNCLOSED", "Unclosed Lean raw string literal")
                newlines = src[j:k].count("\n")
                out.append(" " + ("\n" * newlines))
                i = k + len(end_seq)
                continue
        # Interpolated string s!"..." / f!"..." / m!"..."
        if ch == "!" and nxt == '"':
            mode_stack.append(("str", True))
            out.append(" ")
            i += 2
            continue
        if ch == '"':
            mode_stack.append(("str", False))
            out.append(" ")
            i += 1
            continue
        # Char literal 'a' or '\'' (must not confuse identifier prime like k')
        if ch == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            if i + 2 < n and src[i + 1] != "\\" and src[i + 2] == "'":
                out.append(" ")
                i += 3
                continue
            if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                out.append(" ")
                i += 4
                continue
        out.append(ch)
        i += 1

    require_ok(depth == 0 and len(mode_stack) == 0, "LEAN_LEX_UNCLOSED", "Unclosed Lean comment or string literal")
    return "".join(out)


def audit_lean_source_static(lean_path: pathlib.Path, allow_imports: tuple[str, ...] = ()) -> dict[str, Any]:
    """Static fail-closed audit of a Pure-Init Lean 4.36.0 file (comment & string stripped)."""
    raw = _read_regular_file_nofollow(lean_path, err_code="LEAN_MISSING")
    require_ok(b"\r" not in raw, "LEAN_CRLF", f"CR byte in {lean_path.name}")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise PCWSCOracleError("LEAN_DECODE_ERR", f"Invalid UTF-8 in {lean_path.name}: {exc}") from exc
    require_ok(_FORBIDDEN_HOME_PREFIX not in text, "HYGIENE_HOME_LEAK", f"Host path leak in {lean_path.name}")

    cleaned = _strip_lean_comments_and_strings(text)
    for tok in _FORBIDDEN_LEAN_TOKENS:
        if tok.endswith(" "):
            pat = r"(?m)(?:^|\s)" + re.escape(tok.strip()) + r"\b"
        else:
            pat = r"\b" + re.escape(tok) + r"\b" if tok[0].isalpha() else re.escape(tok)
        require_ok(re.search(pat, cleaned) is None, "LEAN_FORBIDDEN_TOKEN", f"Forbidden token {tok!r} in {lean_path.name}")

    for m in re.finditer(r"(?m)^\s*import\s+([A-Za-z0-9_.]+)", cleaned):
        imp = m.group(1)
        ok_imp = imp == "Init" or imp.startswith("Init.") or imp in allow_imports
        require_ok(ok_imp, "LEAN_NON_INIT_IMPORT", f"Disallowed import {imp!r} in {lean_path.name}")

    thms = re.findall(r"(?m)^(?:protected\s+)?theorem\s+([A-Za-z0-9_']+)", cleaned)
    require_ok(len(thms) == len(set(thms)), "LEAN_DUP_THEOREM", f"Duplicate theorem in {lean_path.name}")
    return {
        "file": lean_path.name,
        "sha256": sha256_hex(raw),
        "theorem_count": len(thms),
        "theorems": thms,
        "static_clean": True,
    }


def verify_lean_library_live(lean_dir: pathlib.Path) -> dict[str, Any]:
    """Build Lean library in an isolated tempdir, verify 100% literal [] axioms on exact theorem set,
    and run `leanchecker --fresh` on BOTH PCWSCCompositionCert and VerifyAxioms."""
    local_bin = pathlib.Path.home() / ".local" / "bin"
    lake_bin = str(local_bin / "lake") if (local_bin / "lake").is_file() else shutil.which("lake")
    lean_bin = str(local_bin / "lean") if (local_bin / "lean").is_file() else shutil.which("lean")
    lc_bin = str(local_bin / "leanchecker") if (local_bin / "leanchecker").is_file() else shutil.which("leanchecker")
    require_ok(bool(lake_bin and lean_bin and lc_bin), "LEAN_TOOL_MISSING", "Missing lake/lean/leanchecker")

    lean_dir_fd = _open_dir_nofollow(lean_dir, err_code="LEAN_MISSING")
    os.close(lean_dir_fd)

    lib_static = audit_lean_source_static(lean_dir / "PCWSCCompositionCert.lean")
    ver_static = audit_lean_source_static(lean_dir / "VerifyAxioms.lean", allow_imports=("PCWSCCompositionCert",))

    # Verify VerifyAxioms.lean prints axioms for the EXACT set of library public theorems!
    ver_raw = _read_regular_file_nofollow(lean_dir / "VerifyAxioms.lean", err_code="LEAN_MISSING", base_dir=lean_dir)
    ver_src = ver_raw.decode("utf-8")
    printed_thms = re.findall(r"(?m)^#print\s+axioms\s+PCWSCCompositionCert\.([A-Za-z0-9_']+)", ver_src)
    require_ok(
        set(printed_thms) == set(lib_static["theorems"]) and len(printed_thms) == len(lib_static["theorems"]),
        "LEAN_VERIFY_SET_MISMATCH",
        f"VerifyAxioms theorem set ({len(printed_thms)}) != library set ({len(lib_static['theorems'])})",
    )

    man_obj, _ = strict_load_json_file(lean_dir / "lake-manifest.json")
    require_ok(isinstance(man_obj, dict) and man_obj.get("packages") == [],
               "LEAN_PACKAGES_NONEMPTY", "lake-manifest.json packages must be []")
    tc_raw = _read_regular_file_nofollow(lean_dir / "lean-toolchain", err_code="LEAN_MISSING", base_dir=lean_dir)
    require_ok(b"\r" not in tc_raw, "LEAN_CRLF", "CR byte in lean-toolchain")
    tc = tc_raw.decode("utf-8").strip()
    require_ok(tc == "leanprover/lean4:v4.36.0", "LEAN_TOOLCHAIN_MISMATCH", f"Bad toolchain: {tc}")

    required_lean_files = (
        "lean-toolchain",
        "lakefile.toml",
        "lake-manifest.json",
        "PCWSCCompositionCert.lean",
        "VerifyAxioms.lean",
    )
    with tempfile.TemporaryDirectory(prefix="pcwsc_lib_live_") as tmp:
        tmp_dir = pathlib.Path(tmp)
        copied_lean_files: set[str] = set()
        for fname in required_lean_files:
            raw_f = _read_regular_file_nofollow(lean_dir / fname, err_code="LEAN_MISSING", base_dir=lean_dir)
            require_ok(b"\r" not in raw_f, "LEAN_CRLF", f"CR byte in {fname}")
            try:
                txt_f = raw_f.decode("utf-8")
            except UnicodeDecodeError as exc:
                raise PCWSCOracleError("LEAN_DECODE_ERR", f"Invalid UTF-8 in {fname}: {exc}") from exc
            require_ok(_FORBIDDEN_HOME_PREFIX not in txt_f, "HYGIENE_HOME_LEAK", f"Host path leak in {fname}")
            (tmp_dir / fname).write_bytes(raw_f)
            copied_lean_files.add(fname)
        require_ok(
            copied_lean_files == set(required_lean_files),
            "LEAN_MISSING",
            f"Incomplete Lean file copy: {sorted(copied_lean_files)}",
        )

        rb = subprocess.run([str(lake_bin), "build"], cwd=str(tmp_dir), capture_output=True, text=True, timeout=180)
        require_ok(rb.returncode == 0, "LEAN_LIB_BUILD_FAIL", f"lake build failed: {rb.stderr}")

        ra = subprocess.run(
            [str(lake_bin), "env", str(lean_bin), "VerifyAxioms.lean"],
            cwd=str(tmp_dir), capture_output=True, text=True, timeout=120,
        )
        require_ok(ra.returncode == 0 and ra.stderr == "", "LEAN_LIB_AXIOM_FAIL", f"VerifyAxioms failed: {ra.stderr}")
        ax_lines = [ln.strip() for ln in ra.stdout.splitlines() if ln.strip()]
        require_ok(len(ax_lines) == lib_static["theorem_count"],
                   "LEAN_LIB_AXIOM_COUNT", f"Expected {lib_static['theorem_count']} lines, got {len(ax_lines)}")
        bad = [ln for ln in ax_lines if "does not depend on any axioms" not in ln]
        require_ok(len(bad) == 0, "LEAN_LIB_DISALLOWED_AXIOMS", f"Non-empty axioms: {bad[:5]}")

        rl1 = subprocess.run(
            [str(lake_bin), "env", str(lc_bin), "--fresh", "PCWSCCompositionCert"],
            cwd=str(tmp_dir), capture_output=True, text=True, timeout=240,
        )
        require_ok(rl1.returncode == 0, "LEANCHECKER_LIB_FAIL", f"leanchecker PCWSCCompositionCert failed: {rl1.stderr}")

        rl2 = subprocess.run(
            [str(lake_bin), "env", str(lc_bin), "--fresh", "VerifyAxioms"],
            cwd=str(tmp_dir), capture_output=True, text=True, timeout=240,
        )
        require_ok(rl2.returncode == 0, "LEANCHECKER_VER_FAIL", f"leanchecker VerifyAxioms failed: {rl2.stderr}")

    return {
        "library_sha256": lib_static["sha256"],
        "verify_axioms_sha256": ver_static["sha256"],
        "theorem_count": lib_static["theorem_count"],
        "all_literal_empty_axioms": True,
        "lake_build_rc": 0,
        "leanchecker_fresh_lib_rc": 0,
        "leanchecker_fresh_verify_rc": 0,
    }


def _extract_oracle_target_names(target: ast.AST) -> list[str]:
    if isinstance(target, ast.Name):
        return [target.id]
    if isinstance(target, (ast.Tuple, ast.List)):
        out: list[str] = []
        for elt in target.elts:
            out.extend(_extract_oracle_target_names(elt))
        return out
    if isinstance(target, ast.Starred):
        return _extract_oracle_target_names(target.value)
    return []


def _check_oracle_dup_defs_in_block(
    stmts: list[ast.stmt], seen_defs: set[str], *, is_module: bool
) -> None:
    """Recursively reject duplicate defs/classes and module-level re-bindings across control-flow blocks."""
    for st in stmts:
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require_ok(st.name not in _ORACLE_BANNED_NAMES, "ORACLE_BANNED_NAME", f"Def shadows banned name {st.name!r}")
            require_ok(st.name not in seen_defs, "AST_DUP_DEF", f"Duplicate def/class {st.name!r}")
            seen_defs.add(st.name)
            _check_oracle_dup_defs_in_block(st.body, set(), is_module=False)
        elif is_module and isinstance(st, (ast.Import, ast.ImportFrom)):
            for alias in st.names:
                bound = alias.asname or alias.name.split(".")[0]
                require_ok(bound not in _ORACLE_BANNED_NAMES, "ORACLE_BANNED_NAME", f"Import shadows banned name {bound!r}")
                require_ok(bound not in seen_defs, "AST_DUP_DEF", f"Duplicate import binding {bound!r}")
                seen_defs.add(bound)
        elif is_module and isinstance(st, ast.Assign):
            for tgt in st.targets:
                for nm in _extract_oracle_target_names(tgt):
                    require_ok(nm not in _ORACLE_BANNED_NAMES, "ORACLE_BANNED_NAME", f"Assign shadows banned name {nm!r}")
                    require_ok(nm not in seen_defs, "AST_DUP_DEF", f"Duplicate module binding {nm!r}")
                    seen_defs.add(nm)
        elif is_module and isinstance(st, ast.AnnAssign):
            for nm in _extract_oracle_target_names(st.target):
                require_ok(nm not in _ORACLE_BANNED_NAMES, "ORACLE_BANNED_NAME", f"AnnAssign shadows banned name {nm!r}")
                require_ok(nm not in seen_defs, "AST_DUP_DEF", f"Duplicate module binding {nm!r}")
                seen_defs.add(nm)
        elif isinstance(st, ast.If):
            _check_oracle_dup_defs_in_block(st.body, seen_defs, is_module=is_module)
            _check_oracle_dup_defs_in_block(st.orelse, seen_defs, is_module=is_module)
        elif isinstance(st, (ast.For, ast.AsyncFor, ast.While)):
            _check_oracle_dup_defs_in_block(st.body, seen_defs, is_module=is_module)
            _check_oracle_dup_defs_in_block(st.orelse, seen_defs, is_module=is_module)
        elif isinstance(st, (ast.With, ast.AsyncWith)):
            _check_oracle_dup_defs_in_block(st.body, seen_defs, is_module=is_module)
        elif isinstance(st, ast.Try):
            _check_oracle_dup_defs_in_block(st.body, seen_defs, is_module=is_module)
            for h in st.handlers:
                _check_oracle_dup_defs_in_block(h.body, seen_defs, is_module=is_module)
            _check_oracle_dup_defs_in_block(st.orelse, seen_defs, is_module=is_module)
            _check_oracle_dup_defs_in_block(st.finalbody, seen_defs, is_module=is_module)
        elif hasattr(ast, "TryStar") and isinstance(st, ast.TryStar):
            _check_oracle_dup_defs_in_block(st.body, seen_defs, is_module=is_module)
            for h in st.handlers:
                _check_oracle_dup_defs_in_block(h.body, seen_defs, is_module=is_module)
            _check_oracle_dup_defs_in_block(st.orelse, seen_defs, is_module=is_module)
            _check_oracle_dup_defs_in_block(st.finalbody, seen_defs, is_module=is_module)
        elif hasattr(ast, "Match") and isinstance(st, ast.Match):
            for case in st.cases:
                _check_oracle_dup_defs_in_block(case.body, seen_defs, is_module=is_module)


def _build_oracle_parent_map(tree: ast.AST) -> dict[int, ast.AST]:
    parents: dict[int, ast.AST] = {}
    for parent in ast.walk(tree):
        for child in ast.iter_child_nodes(parent):
            parents[id(child)] = parent
    return parents


def _resolve_oracle_dotted_ref(
    node: ast.AST,
    import_aliases: dict[str, str],
    from_imports: dict[str, tuple[str, str]],
) -> tuple[str, ...] | None:
    if isinstance(node, ast.Name):
        if node.id in import_aliases:
            return tuple(import_aliases[node.id].split("."))
        if node.id in from_imports:
            mod, mem = from_imports[node.id]
            return tuple(mod.split(".")) + (mem,)
        return None
    if isinstance(node, ast.Attribute):
        prefix = _resolve_oracle_dotted_ref(node.value, import_aliases, from_imports)
        if prefix is not None:
            return prefix + (node.attr,)
    return None


def _is_plain_single_arg_fn(fn: ast.FunctionDef) -> bool:
    args = fn.args
    return (
        not fn.decorator_list
        and len(args.args) == 1
        and not args.posonlyargs
        and not args.kwonlyargs
        and args.vararg is None
        and args.kwarg is None
        and not args.defaults
    )


def _is_valid_oracle_exc_class(exc_name: str, top_level_classes: dict[str, ast.ClassDef]) -> bool:
    if exc_name == "ValueError":
        return True
    if exc_name != "PCWSCOracleError":
        return False
    cls = top_level_classes.get("PCWSCOracleError")
    if cls is None or cls.decorator_list:
        return False
    return any(isinstance(b, ast.Name) and b.id in ("ValueError", "Exception") for b in cls.bases)


def _is_valid_oracle_reject_parse_constant(
    node: ast.AST,
    top_level_funcs: dict[str, ast.FunctionDef],
    top_level_classes: dict[str, ast.ClassDef],
) -> bool:
    """Require parse_constant to unconditionally raise on NaN/Infinity/-Infinity."""
    if isinstance(node, ast.Lambda):
        args = node.args
        if (
            len(args.args) != 1
            or args.posonlyargs
            or args.kwonlyargs
            or args.vararg is not None
            or args.kwarg is not None
            or args.defaults
        ):
            return False
        body = node.body
        if not (
            isinstance(body, ast.Call)
            and isinstance(body.func, ast.Attribute)
            and body.func.attr == "throw"
            and isinstance(body.func.value, ast.GeneratorExp)
            and len(body.func.value.generators) == 1
            and isinstance(body.func.value.generators[0].iter, ast.Tuple)
            and len(body.func.value.generators[0].iter.elts) == 0
            and not body.func.value.generators[0].ifs
            and len(body.args) == 1
            and not body.keywords
            and isinstance(body.args[0], ast.Call)
            and isinstance(body.args[0].func, ast.Name)
        ):
            return False
        return _is_valid_oracle_exc_class(body.args[0].func.id, top_level_classes)
    if isinstance(node, ast.Name) and node.id in top_level_funcs:
        fn = top_level_funcs[node.id]
        if not _is_plain_single_arg_fn(fn):
            return False
        stmts = fn.body
        if (
            stmts
            and isinstance(stmts[0], ast.Expr)
            and isinstance(stmts[0].value, ast.Constant)
            and isinstance(stmts[0].value.value, str)
        ):
            stmts = stmts[1:]
        if (
            len(stmts) == 1
            and isinstance(stmts[0], ast.Raise)
            and isinstance(stmts[0].exc, ast.Call)
            and isinstance(stmts[0].exc.func, ast.Name)
        ):
            return _is_valid_oracle_exc_class(stmts[0].exc.func.id, top_level_classes)
    return False


def _is_allowed_oracle_json_loads_call(
    call: ast.Call,
    top_level_funcs: dict[str, ast.FunctionDef],
    top_level_classes: dict[str, ast.ClassDef],
) -> bool:
    """Enforce exact-Q json.loads contract: 1 positional arg, 0 unpacking, verified parse_float & rejecting parse_constant."""
    if len(call.args) != 1 or any(isinstance(a, ast.Starred) for a in call.args):
        return False
    if any(kw.arg is None for kw in call.keywords):
        return False
    kw_map: dict[str, ast.AST] = {}
    for kw in call.keywords:
        arg_name = kw.arg
        if arg_name is None or arg_name in kw_map or arg_name not in _ORACLE_JSON_LOADS_ALLOWED_KW:
            return False
        kw_map[arg_name] = kw.value
    pf = kw_map.get("parse_float")
    pc = kw_map.get("parse_constant")
    if pf is None or pc is None:
        return False
    if not (isinstance(pf, ast.Name) and pf.id == "_parse_exact_q_decimal" and pf.id in top_level_funcs):
        return False
    if not _is_plain_single_arg_fn(top_level_funcs[pf.id]):
        return False
    if not _is_valid_oracle_reject_parse_constant(pc, top_level_funcs, top_level_classes):
        return False
    oph = kw_map.get("object_pairs_hook")
    if oph is not None:
        if not (isinstance(oph, ast.Name) and oph.id == "_no_dup_pairs_hook" and oph.id in top_level_funcs):
            return False
        if not _is_plain_single_arg_fn(top_level_funcs[oph.id]):
            return False
    return True


def _is_allowed_oracle_json_dumps_call(call: ast.Call) -> bool:
    """Enforce exact-Q json.dumps contract: 1 positional arg, 0 unpacking, literal allow_nan=False."""
    if len(call.args) != 1 or any(isinstance(a, ast.Starred) for a in call.args):
        return False
    if any(kw.arg is None for kw in call.keywords):
        return False
    kw_map: dict[str, ast.AST] = {}
    for kw in call.keywords:
        arg_name = kw.arg
        if arg_name is None or arg_name in kw_map or arg_name not in _ORACLE_JSON_DUMPS_ALLOWED_KW:
            return False
        kw_map[arg_name] = kw.value
    an = kw_map.get("allow_nan")
    return isinstance(an, ast.Constant) and type(an.value) is bool and an.value is False


def audit_pure_q_oracle_ast(tree: ast.AST) -> None:
    """Hardened Pure-Q AST audit on pcwsc_oracle.py (zero floats, zero ast.Div, strict json/import/alias/dunder locks)."""
    body = list(getattr(tree, "body", []))
    _check_oracle_dup_defs_in_block(body, set(), is_module=True)
    parents = _build_oracle_parent_map(tree)

    top_level_funcs: dict[str, ast.FunctionDef] = {}
    top_level_classes: dict[str, ast.ClassDef] = {}
    top_level_def_ids: set[int] = set()
    top_level_stmt_ids: set[int] = {id(stmt) for stmt in body}
    for stmt in body:
        if isinstance(stmt, ast.FunctionDef):
            top_level_funcs[stmt.name] = stmt
            top_level_def_ids.add(id(stmt))
        elif isinstance(stmt, ast.ClassDef):
            top_level_classes[stmt.name] = stmt
            top_level_def_ids.add(id(stmt))

    # Pass 1: Strict Import / ImportFrom validation & alias tables.
    import_aliases: dict[str, str] = {}
    from_imports: dict[str, tuple[str, str]] = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                require_ok(alias.asname is None, "ORACLE_IMPORT_ALIAS", f"Aliased import forbidden: {alias.name}")
                require_ok("." not in alias.name, "ORACLE_BANNED_IMPORT", f"Dotted import forbidden: {alias.name}")
                require_ok(alias.name in _ORACLE_ALLOWED_IMPORTS, "ORACLE_BANNED_IMPORT", f"Disallowed import {alias.name}")
                import_aliases[alias.name] = alias.name
            require_ok(id(node) in top_level_stmt_ids, "ORACLE_LOCAL_IMPORT", "Non-top-level import forbidden in exact-Q oracle")
        elif isinstance(node, ast.ImportFrom):
            require_ok(node.level == 0 and node.module is not None, "ORACLE_REL_IMPORT", "Relative import forbidden")
            mod_name = str(node.module)
            require_ok(mod_name in _ORACLE_ALLOWED_FROM, "ORACLE_BANNED_IMPORT", f"Disallowed from-import {mod_name}")
            for alias in node.names:
                require_ok(alias.name != "*", "ORACLE_STAR_IMPORT", "Star import forbidden")
                require_ok(alias.asname is None, "ORACLE_IMPORT_ALIAS", f"ImportFrom alias forbidden: {alias.name}")
                require_ok(alias.name not in _ORACLE_BANNED_NAMES, "ORACLE_BANNED_NAME", f"Banned from-import {alias.name!r}")
                if mod_name == "math":
                    require_ok(alias.name in _ORACLE_ALLOWED_MATH_ATTRS, "ORACLE_MATH_ATTR", f"Forbidden math.{alias.name}")
                elif mod_name == "json":
                    require_ok(alias.name in _ORACLE_ALLOWED_FROM["json"], "ORACLE_JSON_ATTR", f"Forbidden json.{alias.name}")
                else:
                    require_ok(
                        alias.name in _ORACLE_ALLOWED_FROM[mod_name],
                        "ORACLE_BANNED_IMPORT",
                        f"Forbidden from-import {mod_name}.{alias.name}",
                    )
                from_imports[alias.name] = (mod_name, alias.name)
            require_ok(id(node) in top_level_stmt_ids, "ORACLE_LOCAL_IMPORT", "Non-top-level from-import forbidden in exact-Q oracle")

    imported_locals = set(import_aliases.keys()) | set(from_imports.keys())
    protected_hooks = set(_ORACLE_PROTECTED_JSON_HOOKS)
    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            if _resolve_oracle_dotted_ref(node.func, import_aliases, from_imports) == ("json", "loads"):
                for kw in node.keywords:
                    if kw.arg == "parse_constant" and isinstance(kw.value, ast.Name):
                        protected_hooks.add(kw.value.id)

    # Pass 2: Full AST audit (literals, names, shadowing, operators, formats, calls, attributes, hooks).
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                raise PCWSCOracleError("ORACLE_FLOAT_CONST", "Float literal in pcwsc_oracle.py")
            if isinstance(node.value, complex):
                raise PCWSCOracleError("ORACLE_COMPLEX_CONST", "Complex literal in pcwsc_oracle.py")
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require_ok(node.name not in imported_locals, "ORACLE_ALIAS_SHADOW", f"Def shadows import {node.name!r}")
            require_ok(node.name != "ValueError", "ORACLE_HOOK_SHADOW", "Def shadows builtin ValueError")
            if node.name == "PCWSCOracleError":
                require_ok(
                    isinstance(node, ast.ClassDef) and id(node) in top_level_def_ids,
                    "ORACLE_HOOK_SHADOW",
                    "PCWSCOracleError must be a top-level class",
                )
            elif node.name in ("_parse_exact_q_decimal", "_no_dup_pairs_hook"):
                require_ok(
                    isinstance(node, ast.FunctionDef) and id(node) in top_level_def_ids,
                    "ORACLE_HOOK_SHADOW",
                    f"{node.name!r} must be a top-level function",
                )
            elif id(node) not in top_level_def_ids:
                require_ok(node.name not in protected_hooks, "ORACLE_HOOK_SHADOW", f"Nested def shadows JSON hook {node.name!r}")
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                is_bad_dunder_def = (
                    node.name.startswith("__")
                    and node.name.endswith("__")
                    and node.name != "__init__"
                )
                require_ok(
                    node.name not in _ORACLE_BANNED_DUNDERS and not is_bad_dunder_def,
                    "ORACLE_BANNED_DUNDER",
                    f"Forbidden dunder def {node.name!r}",
                )
        elif isinstance(node, ast.arg):
            require_ok(node.arg not in _ORACLE_BANNED_NAMES, "ORACLE_BANNED_NAME", f"Arg shadows banned name {node.arg!r}")
            require_ok(node.arg not in imported_locals, "ORACLE_ALIAS_SHADOW", f"Arg shadows import {node.arg!r}")
            require_ok(node.arg not in protected_hooks, "ORACLE_HOOK_SHADOW", f"Arg shadows JSON hook {node.arg!r}")
        elif isinstance(node, ast.ExceptHandler) and node.name is not None:
            require_ok(node.name not in _ORACLE_BANNED_NAMES, "ORACLE_BANNED_NAME", f"Except shadows banned name {node.name!r}")
            require_ok(node.name not in imported_locals, "ORACLE_ALIAS_SHADOW", f"Except shadows import {node.name!r}")
            require_ok(node.name not in protected_hooks, "ORACLE_HOOK_SHADOW", f"Except shadows JSON hook {node.name!r}")
        elif hasattr(ast, "MatchAs") and isinstance(node, ast.MatchAs) and node.name is not None:
            require_ok(node.name not in _ORACLE_BANNED_NAMES, "ORACLE_BANNED_NAME", f"MatchAs shadows banned name {node.name!r}")
            require_ok(node.name not in imported_locals, "ORACLE_ALIAS_SHADOW", f"MatchAs shadows import {node.name!r}")
            require_ok(node.name not in protected_hooks, "ORACLE_HOOK_SHADOW", f"MatchAs shadows JSON hook {node.name!r}")
        elif hasattr(ast, "MatchStar") and isinstance(node, ast.MatchStar) and node.name is not None:
            require_ok(node.name not in _ORACLE_BANNED_NAMES, "ORACLE_BANNED_NAME", f"MatchStar shadows banned name {node.name!r}")
            require_ok(node.name not in imported_locals, "ORACLE_ALIAS_SHADOW", f"MatchStar shadows import {node.name!r}")
            require_ok(node.name not in protected_hooks, "ORACLE_HOOK_SHADOW", f"MatchStar shadows JSON hook {node.name!r}")
        elif hasattr(ast, "MatchMapping") and isinstance(node, ast.MatchMapping) and node.rest is not None:
            require_ok(node.rest not in _ORACLE_BANNED_NAMES, "ORACLE_BANNED_NAME", f"MatchMapping shadows banned name {node.rest!r}")
            require_ok(node.rest not in imported_locals, "ORACLE_ALIAS_SHADOW", f"MatchMapping shadows import {node.rest!r}")
            require_ok(node.rest not in protected_hooks, "ORACLE_HOOK_SHADOW", f"MatchMapping shadows JSON hook {node.rest!r}")
        elif hasattr(ast, "TypeAlias") and isinstance(node, ast.TypeAlias):
            ta_name = node.name.id
            require_ok(ta_name not in _ORACLE_BANNED_NAMES, "ORACLE_BANNED_NAME", f"TypeAlias shadows banned name {ta_name!r}")
            require_ok(ta_name not in imported_locals, "ORACLE_ALIAS_SHADOW", f"TypeAlias shadows import {ta_name!r}")
            require_ok(ta_name not in protected_hooks, "ORACLE_HOOK_SHADOW", f"TypeAlias shadows JSON hook {ta_name!r}")
        elif isinstance(node, ast.Name):
            if node.id in _ORACLE_BANNED_NAMES:
                code = "ORACLE_FLOAT_NAME" if node.id == "float" else "ORACLE_BANNED_NAME"
                raise PCWSCOracleError(code, f"Forbidden name {node.id!r} in pcwsc_oracle.py")
            if isinstance(node.ctx, (ast.Store, ast.Del)):
                require_ok(node.id not in imported_locals, "ORACLE_ALIAS_SHADOW", f"Rebinding/deleting import {node.id!r}")
                require_ok(node.id not in protected_hooks, "ORACLE_HOOK_SHADOW", f"Rebinding/deleting JSON hook {node.id!r}")
            elif node.id in import_aliases:
                parent = parents.get(id(node))
                require_ok(
                    isinstance(parent, ast.Attribute) and parent.value is node,
                    "ORACLE_MODULE_ALIAS",
                    f"Bare module reference {node.id!r} forbidden in pcwsc_oracle.py",
                )
            elif node.id in from_imports:
                ref = _resolve_oracle_dotted_ref(node, import_aliases, from_imports)
                parent = parents.get(id(node))
                if ref in {("json", "dumps"), ("json", "loads")}:
                    require_ok(
                        isinstance(parent, ast.Call) and parent.func is node,
                        "ORACLE_MODULE_ALIAS",
                        f"Imported function {node.id!r} must be called directly in pcwsc_oracle.py",
                    )
        elif isinstance(node, ast.Div):
            raise PCWSCOracleError("ORACLE_TRUEDIV", "True division operator / forbidden in exact-Q oracle")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow)):
            raise PCWSCOracleError("ORACLE_TRUEDIV", "Augmented / or ** forbidden in exact-Q oracle")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Mod):
            raise PCWSCOracleError("ORACLE_BANNED_FORMAT", "Augmented % forbidden in exact-Q oracle")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            # Only allow non-negative exact int constant exponents on non-Fraction bases
            ok_exp = (
                isinstance(node.right, ast.Constant)
                and type(node.right.value) is int
                and node.right.value >= 0
            )
            base_is_frac = (
                isinstance(node.left, ast.Call)
                and isinstance(node.left.func, ast.Name)
                and node.left.func.id == "Fraction"
            )
            require_ok(ok_exp and not base_is_frac, "ORACLE_UNSAFE_POW", "Unsafe ** exponent/base in exact-Q oracle")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod):
            is_str_fmt = (
                (isinstance(node.left, ast.Constant) and isinstance(node.left.value, (str, bytes)))
                or isinstance(node.left, ast.JoinedStr)
            )
            require_ok(not is_str_fmt, "ORACLE_BANNED_FORMAT", "String % formatting forbidden in exact-Q oracle")
        elif isinstance(node, ast.FormattedValue) and node.format_spec is not None:
            spec_vals = list(getattr(node.format_spec, "values", []))
            require_ok(
                all(isinstance(v, ast.Constant) and isinstance(v.value, str) for v in spec_vals),
                "ORACLE_BANNED_FORMAT",
                "Dynamic f-string format_spec forbidden in exact-Q oracle",
            )
            spec_text = "".join(str(v.value) for v in spec_vals if isinstance(v, ast.Constant))
            require_ok(
                not any(ch in spec_text for ch in ("f", "F", "e", "E", "g", "G", "%")),
                "ORACLE_BANNED_FORMAT",
                f"Float format specifier {spec_text!r} forbidden in exact-Q oracle",
            )
        elif isinstance(node, ast.Attribute):
            is_bad_dunder = (
                node.attr.startswith("__")
                and node.attr.endswith("__")
                and node.attr not in ("__init__", "__name__")
            )
            require_ok(
                node.attr not in _ORACLE_BANNED_ATTRS and not is_bad_dunder,
                "ORACLE_BANNED_DUNDER",
                f"Forbidden attribute .{node.attr}",
            )
            require_ok(
                not isinstance(node.value, ast.Attribute),
                "ORACLE_NESTED_ATTR",
                f"Nested attribute chain .{node.attr} forbidden in pcwsc_oracle.py",
            )
            base_ref = _resolve_oracle_dotted_ref(node.value, import_aliases, from_imports)
            if base_ref is not None:
                base_key = ".".join(base_ref)
                full_ref = base_ref + (node.attr,)
                if base_key == "math":
                    require_ok(node.attr in _ORACLE_ALLOWED_MATH_ATTRS, "ORACLE_MATH_ATTR", f"Forbidden math.{node.attr}")
                elif base_key == "json":
                    require_ok(
                        node.attr in _ORACLE_ALLOWED_MODULE_ATTRS["json"],
                        "ORACLE_JSON_ATTR",
                        f"Forbidden json.{node.attr}",
                    )
                else:
                    require_ok(
                        base_key in _ORACLE_ALLOWED_MODULE_ATTRS
                        and node.attr in _ORACLE_ALLOWED_MODULE_ATTRS[base_key],
                        "ORACLE_BANNED_ATTR",
                        f"Forbidden module attribute {base_key}.{node.attr}",
                    )
                if full_ref in {("json", "loads"), ("json", "dumps")}:
                    parent = parents.get(id(node))
                    require_ok(
                        isinstance(parent, ast.Call) and parent.func is node,
                        "ORACLE_MODULE_ALIAS",
                        f"{'.'.join(full_ref)} must be called directly in pcwsc_oracle.py",
                    )
        elif isinstance(node, ast.Call):
            fn_ref = _resolve_oracle_dotted_ref(node.func, import_aliases, from_imports)
            if isinstance(node.func, ast.Attribute):
                require_ok(
                    node.func.attr in _ORACLE_ALLOWED_ATTR_CALLS,
                    "ORACLE_BANNED_ATTR_CALL",
                    f"Disallowed attribute call .{node.func.attr}() in exact-Q oracle",
                )
                if node.func.attr == "__init__":
                    ok_super = (
                        isinstance(node.func.value, ast.Call)
                        and isinstance(node.func.value.func, ast.Name)
                        and node.func.value.func.id == "super"
                        and not node.func.value.args
                        and not node.func.value.keywords
                    )
                    require_ok(ok_super, "ORACLE_BANNED_ATTR_CALL", ".__init__() only permitted on super()")
                elif node.func.attr == "throw":
                    require_ok(
                        isinstance(node.func.value, ast.GeneratorExp),
                        "ORACLE_BANNED_ATTR_CALL",
                        ".throw() only permitted on generator expression",
                    )
                elif node.func.attr == "loads":
                    require_ok(
                        fn_ref == ("json", "loads"),
                        "ORACLE_JSON_LOADS_UNSAFE",
                        "Disallowed non-json .loads() call in exact-Q oracle",
                    )
                elif node.func.attr == "dumps":
                    require_ok(
                        fn_ref == ("json", "dumps"),
                        "ORACLE_JSON_DUMPS_UNSAFE",
                        "Disallowed non-json .dumps() call in exact-Q oracle",
                    )
                elif node.func.attr == "sha256":
                    require_ok(
                        fn_ref == ("hashlib", "sha256"),
                        "ORACLE_BANNED_ATTR_CALL",
                        ".sha256() only permitted on hashlib",
                    )
                elif node.func.attr in _ORACLE_ALLOWED_MATH_ATTRS:
                    require_ok(
                        fn_ref == ("math", node.func.attr),
                        "ORACLE_MATH_ATTR",
                        f".{node.func.attr}() only permitted on math",
                    )
            if fn_ref == ("json", "loads"):
                require_ok(
                    _is_allowed_oracle_json_loads_call(node, top_level_funcs, top_level_classes),
                    "ORACLE_JSON_LOADS_UNSAFE",
                    "json.loads must pass exact _parse_exact_q_decimal and rejecting parse_constant without unpacking",
                )
            elif fn_ref == ("json", "dumps"):
                require_ok(
                    _is_allowed_oracle_json_dumps_call(node),
                    "ORACLE_JSON_DUMPS_UNSAFE",
                    "json.dumps must pass literal allow_nan=False without unpacking",
                )
            elif isinstance(node.func, ast.Name) and node.func.id == "type":
                require_ok(
                    len(node.args) == 1 and not isinstance(node.args[0], ast.Starred) and not node.keywords,
                    "ORACLE_BANNED_NAME",
                    "type() only permitted with 1 positional argument in exact-Q oracle",
                )
            require_ok(
                not any(kw.arg is None for kw in node.keywords)
                and not any(isinstance(a, ast.Starred) for a in node.args),
                "ORACLE_CALL_UNPACK",
                "Call *args/**kwargs unpacking forbidden in exact-Q oracle",
            )


def audit_python_hygiene_and_oracle_ast(study_dir: pathlib.Path) -> dict[str, Any]:
    """Fail-closed AST, root-.py allowlist, stdlib-origin, symlink/regular-file, & workspace hygiene check across study_dir."""
    root_fd = _open_dir_nofollow(study_dir, err_code="HYGIENE_NOT_DIR")
    os.close(root_fd)

    def _walk_onerror(exc: OSError) -> None:
        raise PCWSCOracleError("HYGIENE_WALK_ERR", f"Unreadable directory during hygiene walk: {exc}") from exc

    py_files_checked = 0
    bare_asserts = 0
    oracle_audited = False
    pycache_cnt = 0
    dot_lake_cnt = 0
    elf_cnt = 0
    found_root_py: set[str] = set()
    unallowlisted_py: list[str] = []
    shadow_dirs: list[str] = []

    for root, dirs, files in os.walk(str(study_dir), followlinks=False, onerror=_walk_onerror):
        dirs.sort()
        files.sort()
        root_path = pathlib.Path(root)

        for d in dirs:
            dp = root_path / d
            rel_d = dp.relative_to(study_dir)
            try:
                st_d = os.lstat(os.fspath(dp))
            except OSError as exc:
                raise PCWSCOracleError("HYGIENE_WALK_ERR", f"Cannot lstat directory {rel_d}: {exc}") from exc
            require_ok(
                not stat.S_ISLNK(st_d.st_mode),
                "HYGIENE_SYMLINK",
                f"Symlink directory forbidden in study tree: {rel_d}",
            )
            require_ok(
                stat.S_ISDIR(st_d.st_mode),
                "HYGIENE_NON_REGULAR",
                f"Non-directory entry in study tree: {rel_d}",
            )
            if d == "__pycache__":
                pycache_cnt += 1
            if d == ".lake":
                dot_lake_cnt += 1
            if len(rel_d.parts) == 1 and d in _SHADOW_FORBIDDEN_DIRS:
                shadow_dirs.append(d)

        for f in files:
            fp = root_path / f
            rel_f = fp.relative_to(study_dir)
            try:
                st_f = os.lstat(os.fspath(fp))
            except OSError as exc:
                raise PCWSCOracleError("HYGIENE_WALK_ERR", f"Cannot lstat file {rel_f}: {exc}") from exc
            require_ok(
                not stat.S_ISLNK(st_f.st_mode),
                "HYGIENE_SYMLINK",
                f"Symlink file forbidden in study tree: {rel_f}",
            )
            require_ok(
                stat.S_ISREG(st_f.st_mode),
                "HYGIENE_NON_REGULAR",
                f"Non-regular file forbidden in study tree: {rel_f}",
            )
            if fp.suffix.lower() in (".pyc", ".pyo", ".npy", ".npz", ".pkl", ".safetensors", ".pt", ".bin"):
                pycache_cnt += 1
            if fp.suffix.lower() == ".py":
                py_files_checked += 1
                raw = _read_regular_file_nofollow(fp, err_code="PY_READ_FAIL", base_dir=study_dir)
                if raw[:4] == b"\x7fELF":
                    elf_cnt += 1
                require_ok(b"\r" not in raw, "PY_CRLF", f"CR byte in {rel_f}")
                try:
                    src = raw.decode("utf-8")
                except UnicodeDecodeError as exc:
                    raise PCWSCOracleError("PY_DECODE_ERR", f"Invalid UTF-8 in {rel_f}: {exc}") from exc
                require_ok(_FORBIDDEN_HOME_PREFIX not in src, "PY_HOME_LEAK", f"Host path leak in {rel_f}")
                try:
                    tree = ast.parse(src, filename=fp.name)
                except SyntaxError as exc:
                    raise PCWSCOracleError("PY_SYNTAX_ERR", f"SyntaxError in {rel_f}: {exc}") from exc
                for node in ast.walk(tree):
                    if isinstance(node, ast.Assert):
                        bare_asserts += 1
                if rel_f == pathlib.Path("pcwsc_oracle.py"):
                    audit_pure_q_oracle_ast(tree)
                    oracle_audited = True
                elif fp.name == "pcwsc_oracle.py":
                    audit_pure_q_oracle_ast(tree)
                if len(rel_f.parts) == 1 and rel_f.name in ALLOWED_ROOT_PY_FILES:
                    found_root_py.add(rel_f.name)
                else:
                    unallowlisted_py.append(rel_f.as_posix())
            else:
                head = _read_regular_file_nofollow(fp, err_code="HYGIENE_READ_FAIL", max_bytes=4, base_dir=study_dir)
                if head == b"\x7fELF":
                    elf_cnt += 1

    require_ok(bare_asserts == 0, "BARE_ASSERT_FOUND", f"Found {bare_asserts} bare asserts")
    oracle_zero_floats_ast_ok = bool(oracle_audited)
    require_ok(
        oracle_zero_floats_ast_ok is True,
        "ORACLE_MISSING",
        f"Required regular non-symlink pcwsc_oracle.py was not found/audited in {study_dir.name}",
    )
    missing_required_py = sorted(REQUIRED_STUDY_PY_FILES - found_root_py)
    py_allowlist_ok = bool(
        len(unallowlisted_py) == 0
        and len(shadow_dirs) == 0
        and len(missing_required_py) == 0
        and found_root_py == ALLOWED_ROOT_PY_FILES
    )
    require_ok(
        len(unallowlisted_py) == 0,
        "HYGIENE_UNALLOWLISTED_PY",
        f"Unallowlisted or nested .py files forbidden in {study_dir.name}: {sorted(unallowlisted_py)}",
    )
    require_ok(
        len(shadow_dirs) == 0,
        "STDLIB_SHADOW_DETECTED",
        f"Stdlib/package-shadowing directories forbidden in {study_dir.name}: {sorted(shadow_dirs)}",
    )
    require_ok(
        len(missing_required_py) == 0,
        "REQUIRED_MODULE_MISSING",
        f"Required regular non-symlink .py files missing in {study_dir.name}: {missing_required_py}",
    )
    stdlib_origin_verified = _verify_stdlib_module_origins(study_dir)
    require_ok(
        stdlib_origin_verified is True,
        "STDLIB_SHADOW_DETECTED",
        "Stdlib module provenance verification failed",
    )
    require_ok(pycache_cnt == 0, "HYGIENE_PYCACHE", f"Found {pycache_cnt} pycache/weight files")
    require_ok(dot_lake_cnt == 0, "HYGIENE_DOT_LAKE", f"Found {dot_lake_cnt} .lake dirs")
    require_ok(elf_cnt == 0, "HYGIENE_ELF", f"Found {elf_cnt} ELF binaries")

    return {
        "py_files_checked": py_files_checked,
        "py_allowlist_ok": py_allowlist_ok,
        "stdlib_origin_verified": stdlib_origin_verified,
        "bare_assert_count": bare_asserts,
        "oracle_zero_floats_ast_ok": oracle_zero_floats_ast_ok,
        "pycache_count": pycache_cnt,
        "dot_lake_count": dot_lake_cnt,
        "elf_count": elf_cnt,
    }


def _reverify_cert_list(certs: list[dict[str, Any]], label: str) -> tuple[list[float], float, float]:
    """Independently verify EVERY LayerCert via exact-Q oracle and return (slacks, median, max)."""
    require_ok(len(certs) > 0, f"{label}_EMPTY_CERTS", f"Empty certificate list for {label}")
    slacks: list[float] = []
    for idx, lc in enumerate(certs):
        ver = verify_layer_cert_exact(lc)
        require_ok(ver["valid"] is True, f"{label}_CERT_INVALID", f"Invalid exact-Q cert #{idx} in {label}")
        s_num, s_den = (int(x) for x in ver["slack_ratio_q"].split("/"))
        slacks.append(s_num / s_den)
    return slacks, float(statistics.median(slacks)), float(max(slacks))


def _reverify_tier1_budgets_raw(t1: dict[str, Any]) -> bool:
    """Recompute KG-1 strictly from raw Tier-1 per-arm bit fields (ZERO reliance on precomputed bools!)."""
    quant_arms = ("A2_rtn", "A2_feistel", "A4", "A4_feistel", "A5", "A6", "A7", "A8", "A8_dual")
    nominal_arms = ("A2_rtn", "A2_feistel", "A4", "A4_feistel", "A6", "A7", "A8", "A8_dual")
    for bk, b_exp in (("2bit", 2), ("3bit", 3)):
        arms = t1["by_bitwidth"][bk]["arms_summary"]
        for an in quant_arms:
            a = arms[an]
            m = require_exact_int(a["m_rows"], "T1_BUDGET_INT", f"{bk}.{an}.m_rows")
            k = require_exact_int(a["k_cols"], "T1_BUDGET_INT", f"{bk}.{an}.k_cols")
            b = require_exact_int(a["b_bits"], "T1_BUDGET_INT", f"{bk}.{an}.b_bits")
            ex = require_exact_int(a["extra_bits"], "T1_BUDGET_INT", f"{bk}.{an}.extra_bits")
            unc = require_exact_int(a["uncounted_bits"], "T1_BUDGET_INT", f"{bk}.{an}.uncounted_bits")
            tot = require_exact_int(a["total_bits"], "T1_BUDGET_INT", f"{bk}.{an}.total_bits")
            require_ok(b == b_exp, "T1_BUDGET_BITS", f"Bitwidth mismatch on {bk}.{an}")
            require_ok(unc == 0, "KG1_UNCOUNTED_BITS", f"Uncounted metadata bits on T1 {bk}.{an}: {unc}")
            expected_tot = m * (k * b + 16) + ex
            require_ok(tot == expected_tot, "KG1_TOTAL_BITS", f"Total bits mismatch on T1 {bk}.{an}")
            eff = exact_effective_bpw(m, k, b, 16, ex)
            nom = Fraction(k * b + 16, k)
            if an in nominal_arms:
                require_ok(ex == 0 and eff <= nom, "KG1_NOMINAL_EXCEEDED", f"T1 {bk}.{an} exceeded nominal budget")
            else:
                # A5 per-layer 64-bit PRNG seed explicitly counted
                require_ok(ex == 64 and eff > nom, "KG1_A5_SEED_UNCOUNTED", f"T1 {bk}.A5 must count 64 seed bits")
    return True


def _reverify_tier2a_budgets_raw(t2: dict[str, Any]) -> bool:
    """Recompute KG-1 strictly from raw Tier-2a per-layer bit budgets (ZERO reliance on precomputed bools!)."""
    quant_arms = ("A2_rtn", "A2_feistel", "A4", "A4_feistel", "A5", "A6", "A7", "A8", "A8_dual")
    nominal_arms = ("A2_rtn", "A2_feistel", "A4", "A4_feistel", "A6", "A7", "A8", "A8_dual")
    n_layers = int(t2["n_compiled_layers"])
    for bk, b_exp in (("2bit", 2), ("3bit", 3)):
        arms = t2["by_bitwidth"][bk]["arms"]
        for an in quant_arms:
            a = arms[an]
            b_list = a["per_layer_budgets"]
            require_ok(len(b_list) == n_layers, "T2_BUDGET_LEN", f"Expected {n_layers} layer budgets for {bk}.{an}")
            sum_bits = 0
            sum_params = 0
            sum_extra = 0
            for idx, lb in enumerate(b_list):
                m = require_exact_int(lb["m_rows"], "T2_BUDGET_INT", f"{bk}.{an}[{idx}].m_rows")
                k = require_exact_int(lb["k_cols"], "T2_BUDGET_INT", f"{bk}.{an}[{idx}].k_cols")
                b = require_exact_int(lb["b_bits"], "T2_BUDGET_INT", f"{bk}.{an}[{idx}].b_bits")
                ex = require_exact_int(lb["extra_bits"], "T2_BUDGET_INT", f"{bk}.{an}[{idx}].extra_bits")
                unc = require_exact_int(lb["uncounted_bits"], "T2_BUDGET_INT", f"{bk}.{an}[{idx}].uncounted_bits")
                tot = require_exact_int(lb["total_bits"], "T2_BUDGET_INT", f"{bk}.{an}[{idx}].total_bits")
                require_ok(b == b_exp, "T2_BUDGET_BITS", f"Bitwidth mismatch on T2 {bk}.{an}[{idx}]")
                require_ok(unc == 0, "KG1_UNCOUNTED_BITS", f"Uncounted metadata bits on T2 {bk}.{an}[{idx}]: {unc}")
                require_ok(tot == m * (k * b + 16) + ex, "KG1_TOTAL_BITS", f"Total bits mismatch on T2 {bk}.{an}[{idx}]")
                if an in nominal_arms:
                    require_ok(ex == 0, "KG1_EXTRA_BITS", f"Unexpected extra bits on T2 {bk}.{an}[{idx}]")
                else:
                    require_ok(ex == 64, "KG1_A5_SEED_UNCOUNTED", f"T2 {bk}.A5[{idx}] must count 64 seed bits")
                sum_bits += tot
                sum_params += m * k
                sum_extra += ex
            require_ok(a["total_bits"] == sum_bits and a["total_params"] == sum_params,
                       "T2_BUDGET_SUM_MISMATCH", f"Aggregate bits mismatch on T2 {bk}.{an}")
            require_ok(a["extra_bits_total"] == sum_extra and a["uncounted_bits_total"] == 0,
                       "T2_BUDGET_EXTRA_MISMATCH", f"Extra bits sum mismatch on T2 {bk}.{an}")
        require_ok(
            arms["A8"]["effective_bpw_mean"] == arms["A8_dual"]["effective_bpw_mean"] < arms["A5"]["effective_bpw_mean"],
            "KG1_A5_BPW_ORDER",
            f"Expected A8 == A8_dual < A5 effective_bpw on T2 {bk}",
        )
    return True


def _verify_rho_star_mode_consistency(t1: dict[str, Any], t2: dict[str, Any]) -> dict[str, Any]:
    """Fail-closed verification of rho* diagnostic vs executed mode & actuated crossover consistency (P1-1 / P1-9)."""
    op1 = t1.get("operator_scope", {})
    require_ok(
        op1.get("a8_executed_dense_mode") == _DENSE_EXECUTED_MODE
        and op1.get("a8_actual_quant_path") == _DENSE_QUANT_PATH,
        "RHO_STAR_MODE_MISMATCH",
        "Tier-1 operator_scope must declare a8_executed_dense_mode=full_quant_feistel and matching quant path",
    )
    n_seeds = int(t1["n_seeds"])
    for bk in ("2bit", "3bit"):
        per_seed = t1["by_bitwidth"][bk].get("per_seed", [])
        require_ok(
            len(per_seed) == n_seeds,
            "RHO_STAR_MODE_MISMATCH",
            f"Tier-1 {bk} per_seed count {len(per_seed)} != n_seeds {n_seeds}",
        )
        for idx, srec in enumerate(per_seed):
            for arm_name in ("A8", "A8_dual"):
                arm = srec.get("arms", {}).get(arm_name, {})
                require_ok(
                    arm.get("executed_mode") == _DENSE_EXECUTED_MODE
                    and arm.get("actual_quant_path") == _DENSE_QUANT_PATH,
                    "RHO_STAR_MODE_MISMATCH",
                    f"Tier-1 {bk}[{idx}].{arm_name} executed_mode/actual_quant_path mismatch: {arm.get('executed_mode')}/{arm.get('actual_quant_path')}",
                )

    t1_rho = t1.get("rho_star_decisions", [])
    require_ok(
        len(t1_rho) == n_seeds,
        "RHO_STAR_MODE_MISMATCH",
        f"Tier-1 rho_star_decisions len {len(t1_rho)} != n_seeds {n_seeds}",
    )
    t1_diag_prune = 0
    t1_diag_full = 0
    for idx, row in enumerate(t1_rho):
        for arm_name in ("A8", "A8_dual"):
            rec = row.get(arm_name, {})
            require_ok(
                "selected_branch" not in rec,
                "RHO_STAR_MODE_MISMATCH",
                f"Ambiguous selected_branch forbidden on non-actuated T1 {arm_name}[{idx}] diagnostic",
            )
            diag = rec.get("diagnostic_rho_star_recommendation")
            exec_m = rec.get("executed_dense_mode")
            act_p = rec.get("actual_quant_path")
            require_ok(
                diag in (_PRUNE_EXECUTED_MODE, _DENSE_EXECUTED_MODE),
                "RHO_STAR_MODE_MISMATCH",
                f"Invalid T1 diagnostic recommendation {diag!r}",
            )
            exp_diag = (
                _PRUNE_EXECUTED_MODE
                if float(rec["rho_layer_tail50"]) < float(rec["rho_star"])
                else _DENSE_EXECUTED_MODE
            )
            require_ok(
                diag == exp_diag,
                "RHO_STAR_MODE_MISMATCH",
                f"T1 {arm_name}[{idx}] diagnostic {diag!r} != recomputed {exp_diag!r}",
            )
            require_ok(
                exec_m == _DENSE_EXECUTED_MODE and act_p == _DENSE_QUANT_PATH,
                "RHO_STAR_MODE_MISMATCH",
                f"T1 {arm_name}[{idx}] executed_dense_mode/actual_quant_path mismatch: {exec_m}/{act_p}",
            )
            require_ok(
                rec.get("diagnostic_matches_executed") is (diag == exec_m),
                "RHO_STAR_MODE_MISMATCH",
                f"T1 {arm_name}[{idx}] diagnostic_matches_executed mismatch",
            )
            if diag == _PRUNE_EXECUTED_MODE:
                t1_diag_prune += 1
            else:
                t1_diag_full += 1

    sweep = t1.get("rho_star_crossover_sweep", [])
    require_ok(len(sweep) >= 2, "RHO_STAR_MODE_MISMATCH", "Expected >= 2 rows in actuated rho_star_crossover_sweep")
    path_for_mode = {
        _PRUNE_EXECUTED_MODE: _PRUNE_HI_QUANT_PATH,
        _DENSE_EXECUTED_MODE: _DENSE_QUANT_PATH,
    }
    act_prune = 0
    act_full = 0
    for idx, row in enumerate(sweep):
        sel = row.get("selected_branch")
        exec_m = row.get("executed_mode")
        act_p = row.get("actual_quant_path")
        require_ok(
            sel in (_PRUNE_EXECUTED_MODE, _DENSE_EXECUTED_MODE),
            "RHO_STAR_MODE_MISMATCH",
            f"Invalid sweep[{idx}] selected_branch {sel!r}",
        )
        exp_sel = (
            _PRUNE_EXECUTED_MODE
            if float(row["rho_cal_tail"]) < float(row["rho_star"])
            else _DENSE_EXECUTED_MODE
        )
        require_ok(sel == exp_sel, "RHO_STAR_MODE_MISMATCH", f"Sweep[{idx}] selected_branch != cal-only rho* formula")
        require_ok(
            exec_m == sel and row.get("executed_matches_selected") is True,
            "RHO_STAR_MODE_MISMATCH",
            f"Sweep[{idx}] executed_mode {exec_m!r} != selected_branch {sel!r}",
        )
        require_ok(
            act_p == path_for_mode[exec_m],
            "RHO_STAR_MODE_MISMATCH",
            f"Sweep[{idx}] actual_quant_path {act_p!r} != {path_for_mode[exec_m]!r}",
        )
        require_ok(
            row.get("within_nominal_budget") is True and row.get("uncounted_bits") == 0,
            "KG1_EXTRA_BITS",
            f"Sweep[{idx}] failed KG-1 bit budget",
        )
        mse_prune = float(row["test_mse_prune_plus_hi"])
        mse_full = float(row["test_mse_full_quant_feistel"])
        mse_exec = float(row["test_mse_executed"])
        mse_rej = float(row["test_mse_rejected"])
        exp_exec = mse_prune if exec_m == _PRUNE_EXECUTED_MODE else mse_full
        exp_rej = mse_full if exec_m == _PRUNE_EXECUTED_MODE else mse_prune
        require_ok(
            abs(mse_exec - exp_exec) <= 1e-12 and abs(mse_rej - exp_rej) <= 1e-12,
            "RHO_STAR_MODE_MISMATCH",
            f"Sweep[{idx}] test_mse_executed/rejected does not match executed_mode {exec_m}",
        )
        require_ok(
            mse_exec <= mse_rej and row.get("actuated_beats_rejected_on_test") is True,
            "RHO_STAR_MODE_MISMATCH",
            f"Sweep[{idx}] actuated branch failed out-of-sample test crossover",
        )
        if exec_m == _PRUNE_EXECUTED_MODE:
            act_prune += 1
        else:
            act_full += 1
    require_ok(
        act_prune > 0 and act_full > 0,
        "RHO_STAR_MODE_MISMATCH",
        "Actuated sweep must exercise both prune_plus_hi and full_quant_feistel",
    )

    require_ok(
        "operator_scope" in t2 and isinstance(t2["operator_scope"], dict),
        "RHO_STAR_MODE_MISMATCH",
        "Tier-2a missing operator_scope",
    )
    op2 = t2["operator_scope"]
    require_ok(
        "a8_executed_dense_mode" in op2
        and "a8_actual_quant_path" in op2
        and op2["a8_executed_dense_mode"] == _DENSE_EXECUTED_MODE
        and op2["a8_actual_quant_path"] == _DENSE_QUANT_PATH,
        "RHO_STAR_MODE_MISMATCH",
        "Tier-2a operator_scope must explicitly declare a8_executed_dense_mode=full_quant_feistel and matching quant path",
    )
    for bk in ("2bit", "3bit"):
        arms_t2 = t2["by_bitwidth"][bk]["arms"]
        for arm_name in ("A8", "A8_dual"):
            require_ok(
                arm_name in arms_t2 and isinstance(arms_t2[arm_name], dict),
                "RHO_STAR_MODE_MISMATCH",
                f"Tier-2a {bk} missing arm {arm_name}",
            )
            arm = arms_t2[arm_name]
            require_ok(
                "executed_mode" in arm
                and "actual_quant_path" in arm
                and arm["executed_mode"] == _DENSE_EXECUTED_MODE
                and arm["actual_quant_path"] == _DENSE_QUANT_PATH,
                "RHO_STAR_MODE_MISMATCH",
                f"Tier-2a {bk}.{arm_name} missing/mismatched executed_mode or actual_quant_path",
            )

    require_ok(
        "rho_star_layers" in t2 and isinstance(t2["rho_star_layers"], list),
        "RHO_STAR_MODE_MISMATCH",
        "Tier-2a missing rho_star_layers",
    )
    t2_rho = t2["rho_star_layers"]
    require_ok(
        len(t2_rho) == int(t2["n_compiled_layers"]),
        "RHO_STAR_MODE_MISMATCH",
        f"Tier-2a rho_star_layers count {len(t2_rho)} != {t2['n_compiled_layers']}",
    )
    t2_diag_prune = 0
    t2_diag_full = 0
    t2_diag_matches_exec = 0
    _req_t2_keys = (
        "diagnostic_rho_star_recommendation",
        "executed_dense_mode",
        "actual_quant_path",
        "diagnostic_matches_executed",
        "rho_layer_tail50",
        "rho_star",
    )
    for idx, row in enumerate(t2_rho):
        require_ok(isinstance(row, dict) and "layer" in row, "RHO_STAR_MODE_MISMATCH", f"Invalid T2 rho_star_layers[{idx}] row")
        layer_lbl = row["layer"]
        for arm_name in ("A8", "A8_dual"):
            require_ok(
                arm_name in row and isinstance(row[arm_name], dict),
                "RHO_STAR_MODE_MISMATCH",
                f"Missing T2 {layer_lbl} {arm_name} rho* record",
            )
            rec = row[arm_name]
            require_ok(
                "selected_branch" not in rec,
                "RHO_STAR_MODE_MISMATCH",
                f"Ambiguous selected_branch forbidden on non-actuated T2 {layer_lbl} {arm_name} diagnostic",
            )
            for rk in _req_t2_keys:
                require_ok(
                    rk in rec,
                    "RHO_STAR_MODE_MISMATCH",
                    f"Missing required key {rk!r} in T2 {layer_lbl} {arm_name} rho* record",
                )
            diag = rec["diagnostic_rho_star_recommendation"]
            exec_m = rec["executed_dense_mode"]
            act_p = rec["actual_quant_path"]
            diag_matches = rec["diagnostic_matches_executed"]
            require_ok(
                diag in (_PRUNE_EXECUTED_MODE, _DENSE_EXECUTED_MODE),
                "RHO_STAR_MODE_MISMATCH",
                f"Invalid T2 {layer_lbl} {arm_name} diagnostic recommendation {diag!r}",
            )
            exp_diag = (
                _PRUNE_EXECUTED_MODE
                if float(rec["rho_layer_tail50"]) < float(rec["rho_star"])
                else _DENSE_EXECUTED_MODE
            )
            require_ok(
                diag == exp_diag,
                "RHO_STAR_MODE_MISMATCH",
                f"T2 {layer_lbl} {arm_name} diagnostic {diag!r} != recomputed {exp_diag!r}",
            )
            require_ok(
                exec_m == _DENSE_EXECUTED_MODE and act_p == _DENSE_QUANT_PATH,
                "RHO_STAR_MODE_MISMATCH",
                f"T2 {layer_lbl} {arm_name} executed_dense_mode/actual_quant_path mismatch: {exec_m!r}/{act_p!r}",
            )
            require_ok(
                diag_matches is (diag == exec_m),
                "RHO_STAR_MODE_MISMATCH",
                f"T2 {layer_lbl} {arm_name} diagnostic_matches_executed {diag_matches!r} != {diag == exec_m!r}",
            )
            if diag == _PRUNE_EXECUTED_MODE:
                t2_diag_prune += 1
            else:
                t2_diag_full += 1
            if diag_matches is True:
                t2_diag_matches_exec += 1

    return {
        "main_dense_arms_role": "post_hoc_cal_only_diagnostic_with_executed_dense_mode_full_quant_feistel",
        "tier1_executed_dense_mode": _DENSE_EXECUTED_MODE,
        "tier1_actual_quant_path": _DENSE_QUANT_PATH,
        "tier1_diagnostic_prune_count": t1_diag_prune,
        "tier1_diagnostic_full_quant_count": t1_diag_full,
        "tier1_actuated_multiblock_sweep_count": len(sweep),
        "tier1_actuated_prune_count": act_prune,
        "tier1_actuated_full_quant_count": act_full,
        "tier1_actuated_all_beat_rejected_on_test": True,
        "tier2a_executed_dense_mode": _DENSE_EXECUTED_MODE,
        "tier2a_actual_quant_path": _DENSE_QUANT_PATH,
        "tier2a_diagnostic_prune_count": t2_diag_prune,
        "tier2a_diagnostic_full_quant_count": t2_diag_full,
        "tier2a_diagnostic_matches_executed_count": t2_diag_matches_exec,
        "mode_consistency_verified": True,
    }


def evaluate_verdict_from_artifacts(
    prereg: dict[str, Any],
    prereg_sha: str,
    amendment: dict[str, Any],
    amendment_sha: str,
    tier0: dict[str, Any],
    tier1_env: dict[str, Any],
    tier1_sha: str,
    tier2a_env: dict[str, Any],
    tier2a_sha: str,
    manifest_env: dict[str, Any],
    manifest_sha: str,
    lean_info: dict[str, Any],
    emitted_info: dict[str, Any],
    hygiene_info: dict[str, Any],
    r5_info: dict[str, Any],
    run_live_lean: bool,
) -> dict[str, Any]:
    """Pure, deterministic kill-gate & hypothesis re-derivation strictly from locked PREREG + V1.1 thresholds."""
    # Verify embedded artifact payload SHAs fail-closed
    require_ok(
        tier1_env.get("payload_sha256") == sha256_hex(canonical_json_bytes(tier1_env["results"])),
        "TIER1_SHA_MISMATCH", "Tier 1 payload_sha256 mismatch",
    )
    require_ok(
        tier2a_env.get("payload_sha256") == sha256_hex(canonical_json_bytes(tier2a_env["results"])),
        "TIER2A_SHA_MISMATCH", "Tier 2a payload_sha256 mismatch",
    )
    require_ok(
        manifest_env.get("payload_sha256") == sha256_hex(canonical_json_bytes(manifest_env["manifest"])),
        "MANIFEST_SHA_MISMATCH", "Manifest payload_sha256 mismatch",
    )

    t1 = tier1_env["results"]
    t2 = tier2a_env["results"]
    rt2 = tier2a_env["runtime_telemetry"]
    man = manifest_env["manifest"]
    kg_spec = prereg["kill_gates"]
    cons = prereg["execution_constraints"]
    rss_limit = float(amendment.get("rss_limit_mib", RSS_LIMIT_MIB))

    # --- P1-7: Enforce CPU RSS < 2.5 GiB (2,560 MiB) explicitly! ---
    peak_rss_mib = float(rt2["peak_rss_mib"])
    require_ok(math.isfinite(peak_rss_mib) and peak_rss_mib > 0.0, "RSS_INVALID", f"Invalid peak_rss_mib: {peak_rss_mib}")
    rss_within_limit = bool(peak_rss_mib < rss_limit)
    require_ok(rss_within_limit, "RSS_LIMIT_EXCEEDED", f"Tier-2a peak RSS {peak_rss_mib:.1f} MiB >= {rss_limit:.1f} MiB")

    # --- P1-11 + P1-12: Exact-Q re-verify ALL 24/24 Tier-1 A8 + ALL 24/24 A8_dual certs! ---
    t1_certs_a8 = t1["all_layer_certs_a8"]
    t1_certs_a8d = t1["all_layer_certs_a8_dual"]
    expected_t1_certs = int(t1["n_seeds"]) * 2
    require_ok(len(t1_certs_a8) == expected_t1_certs, "T1_A8_CERT_COUNT", f"Expected {expected_t1_certs} T1 A8 certs")
    require_ok(len(t1_certs_a8d) == expected_t1_certs, "T1_A8D_CERT_COUNT", f"Expected {expected_t1_certs} T1 A8_dual certs")
    _, t1_a8_med_slack, t1_a8_max_slack = _reverify_cert_list(t1_certs_a8, "T1_A8")
    _, t1_a8d_med_slack, t1_a8d_max_slack = _reverify_cert_list(t1_certs_a8d, "T1_A8_DUAL")
    require_ok(abs(t1_a8_med_slack - float(t1["cert_a8_median_slack_all"])) < 1e-6, "T1_A8_SLACK_PARITY", "T1 A8 median slack mismatch")
    require_ok(abs(t1_a8d_med_slack - float(t1["cert_a8dual_median_slack_all"])) < 1e-6, "T1_A8D_SLACK_PARITY", "T1 A8_dual median slack mismatch")

    # --- P1-11 + P1-12: Exact-Q re-verify ALL Tier-2a manifest certs + cross-check emp_drift_f vs per_layer_benign_mse! ---
    man_certs = man["certificates"]
    min_t2_per_arm = int(prereg["tiers"]["tier_2a"]["min_layers"]) * 2
    man_a8 = [c for c in man_certs if c.get("arm", "A8") == "A8"]
    man_a8d = [c for c in man_certs if c.get("arm") == "A8_dual"]
    require_ok(len(man_a8) >= min_t2_per_arm, "MANIFEST_A8_TOO_FEW", f"Expected >= {min_t2_per_arm} A8 manifest certs")
    require_ok(len(man_a8d) >= min_t2_per_arm, "MANIFEST_A8D_TOO_FEW", f"Expected >= {min_t2_per_arm} A8_dual manifest certs")

    for rec in man_certs:
        require_ok(rec.get("eval_peeking") is False, "CERT_EVAL_PEEKING", "Certificate must be strictly a-priori (eval_peeking=False)")
        require_ok(rec.get("ulp_padding_applied") is False, "CERT_ULP_PAD", "ULP padding forbidden in a-priori certs")

    _, t2_a8_med_slack, t2_a8_max_slack = _reverify_cert_list([r["layer_cert"] for r in man_a8], "T2_A8")
    _, t2_a8d_med_slack, t2_a8d_max_slack = _reverify_cert_list([r["layer_cert"] for r in man_a8d], "T2_A8_DUAL")
    require_ok(abs(t2_a8_med_slack - float(t2["cert_a8_median_slack_all"])) < 1e-6, "T2_A8_SLACK_PARITY", "T2 A8 median slack mismatch")
    require_ok(abs(t2_a8d_med_slack - float(t2["cert_a8dual_median_slack_all"])) < 1e-6, "T2_A8D_SLACK_PARITY", "T2 A8_dual median slack mismatch")

    # Cross-check EVERY manifest cert's emp_drift_f against tier2a per_layer_benign_mse (P1-11!)
    compiled_layers = list(t2["compiled_layers"])
    for arm_tag, recs in (("A8", man_a8), ("A8_dual", man_a8d)):
        for b_bits in (2, 3):
            bk = f"{b_bits}bit"
            mses_t2 = t2["by_bitwidth"][bk]["arms"][arm_tag]["per_layer_benign_mse"]
            recs_b = [r for r in recs if int(r["b_bits"]) == b_bits]
            require_ok(len(recs_b) == len(mses_t2), "MANIFEST_MSE_LEN", f"Layer count mismatch for {arm_tag} {bk}")
            for idx, (rec, mse_t2) in enumerate(zip(recs_b, mses_t2)):
                exp_name = f"layers.{rec['layer_index']}.{rec['projection']}"
                require_ok(exp_name == compiled_layers[idx], "MANIFEST_LAYER_ORDER", f"Layer order mismatch: {exp_name} != {compiled_layers[idx]}")
                emp_m = float(rec["emp_drift_f"])
                require_ok(
                    abs(emp_m - float(mse_t2)) <= 1e-9 * max(1.0, abs(float(mse_t2))),
                    "MANIFEST_MSE_CROSSCHECK_FAIL",
                    f"Manifest emp_drift_f ({emp_m}) != tier2a per_layer_benign_mse ({mse_t2}) at {arm_tag} {bk} {exp_name}",
                )

    # --- P1-5 + P1-11: Re-derive KG-1 from raw bit counts (ZERO reliance on precomputed bools!) ---
    kg1_t1_ok = _reverify_tier1_budgets_raw(t1)
    kg1_t2_ok = _reverify_tier2a_budgets_raw(t2)
    kg1_pass = bool(kg1_t1_ok and kg1_t2_ok)
    rho_consistency = _verify_rho_star_mode_consistency(t1, t2)

    t1_2b = t1["by_bitwidth"]["2bit"]
    t1_3b = t1["by_bitwidth"]["3bit"]
    t2_2b = t2["by_bitwidth"]["2bit"]
    t2_3b = t2["by_bitwidth"]["3bit"]

    # --- Re-derive KG-2 & H3 (DI-2) explicitly vs BOTH A4 and A7 (P1-1, P1-2) ---
    min_syn_ratio = float(kg_spec["KG-2"]["min_synthetic_ratio"])
    min_real_ratio = float(kg_spec["KG-2"]["min_real_ratio"])

    kg2_t1_a8_vs_a4 = bool(t1_2b["di2_a8_drift_cut_vs_a4_median"] >= min_syn_ratio and t1_3b["di2_a8_drift_cut_vs_a4_median"] >= min_syn_ratio)
    kg2_t1_a8_vs_a7 = bool(t1_2b["di2_a8_drift_cut_vs_a7_median"] >= min_syn_ratio and t1_3b["di2_a8_drift_cut_vs_a7_median"] >= min_syn_ratio)
    kg2_t2_a8_vs_a4 = bool(t2_2b["di2_a8_layer_drift_cut_vs_a4"] >= min_real_ratio and t2_3b["di2_a8_layer_drift_cut_vs_a4"] >= min_real_ratio)
    kg2_t2_a8_vs_a7_mean = bool(t2_2b["di2_a8_layer_drift_cut_vs_a7"] >= min_real_ratio and t2_3b["di2_a8_layer_drift_cut_vs_a7"] >= min_real_ratio)
    kg2_t2_a8_vs_a7_med = bool(t2_2b["di2_a8_layer_median_cut_vs_a7"] >= min_real_ratio and t2_3b["di2_a8_layer_median_cut_vs_a7"] >= min_real_ratio)
    kg2_t2_a8_vs_a7_kl_2b = bool(t2_2b["benign_kl_a8_cut_vs_a7"] >= min_real_ratio)

    # KG-2 verbatim from prereg_pcwsc_v1.json:189 tests vs A4; H3 (PREREG:78) tests vs BOTH A4 and A7!
    kg2_pass_vs_a4 = bool(kg2_t1_a8_vs_a4 and kg2_t2_a8_vs_a4)
    kg2_pass_strict_vs_a4_and_a7 = bool(kg2_pass_vs_a4 and kg2_t1_a8_vs_a7 and kg2_t2_a8_vs_a7_mean)

    # --- Re-derive KG-3 & H2 (DI-1) explicitly vs BOTH A4_rtn and A4_feistel (P1-3) ---
    min_syn_snr = float(kg_spec["KG-3"]["min_synthetic_snr_db"])
    min_real_ppl_pct = float(kg_spec["KG-3"]["min_real_ppl_recovery_pct"])

    kg3_t1_a8_vs_a4rtn = bool(t1_2b["di1_rescue_a8_vs_a4_rtn_db_mean"] >= min_syn_snr and t1_3b["di1_rescue_a8_vs_a4_rtn_db_mean"] >= min_syn_snr)
    kg3_t1_a8_vs_a4f = bool(t1_2b["di1_rescue_a8_vs_a4_feistel_db_mean"] >= min_syn_snr and t1_3b["di1_rescue_a8_vs_a4_feistel_db_mean"] >= min_syn_snr)
    kg3_t2_a8_2b_vs_a4 = bool(t2_2b["di1_a8_ppl_recovery_pct_vs_a4"] >= min_real_ppl_pct)
    kg3_t2_a8_3b_vs_a4 = bool(t2_3b["di1_a8_ppl_recovery_pct_vs_a4"] >= min_real_ppl_pct)
    kg3_t2_a8_vs_a4f = bool(t2_2b["di1_a8_ppl_recovery_pct_vs_a4_feistel"] >= min_real_ppl_pct and t2_3b["di1_a8_ppl_recovery_pct_vs_a4_feistel"] >= min_real_ppl_pct)
    kg3_pass_vs_a4_rtn = bool(kg3_t1_a8_vs_a4rtn and kg3_t2_a8_2b_vs_a4 and kg3_t2_a8_3b_vs_a4)

    # V1.1 A8_dual DI-1 rescue vs BOTH A4_rtn and A4_feistel!
    kg3_t1_a8d_vs_a4rtn = bool(t1_2b["di1_rescue_a8dual_vs_a4_rtn_db_mean"] >= min_syn_snr and t1_3b["di1_rescue_a8dual_vs_a4_rtn_db_mean"] >= min_syn_snr)
    kg3_t1_a8d_vs_a4f = bool(t1_2b["di1_rescue_a8dual_vs_a4_feistel_db_mean"] >= min_syn_snr and t1_3b["di1_rescue_a8dual_vs_a4_feistel_db_mean"] >= min_syn_snr)
    kg3_t2_a8d_vs_a4 = bool(t2_2b["di1_a8dual_ppl_recovery_pct_vs_a4"] >= min_real_ppl_pct and t2_3b["di1_a8dual_ppl_recovery_pct_vs_a4"] >= min_real_ppl_pct)
    kg3_t2_a8d_vs_a4f = bool(t2_2b["di1_a8dual_ppl_recovery_pct_vs_a4_feistel"] >= min_real_ppl_pct and t2_3b["di1_a8dual_ppl_recovery_pct_vs_a4_feistel"] >= min_real_ppl_pct)
    kg3_a8dual_pass_all = bool(kg3_t1_a8d_vs_a4rtn and kg3_t1_a8d_vs_a4f and kg3_t2_a8d_vs_a4 and kg3_t2_a8d_vs_a4f)

    # --- Re-derive KG-4 explicitly at BOTH 2-bit and 3-bit (P1-12!) ---
    max_p = float(kg_spec["KG-4"]["max_p_value"])
    p_a5_drift_2b = float(t1_2b["tests"]["A8_vs_A5_benign_drift"]["perm"]["p_one_sided"])
    p_a5_snr_2b = float(t1_2b["tests"]["A8_vs_A5_quant_snr"]["perm"]["p_one_sided"])
    p_a6_tgt_2b = float(t1_2b["tests"]["A8_vs_A6_target_gain"]["perm"]["p_one_sided"])
    p_a5_drift_3b = float(t1_3b["tests"]["A8_vs_A5_benign_drift"]["perm"]["p_one_sided"])
    p_a5_snr_3b = float(t1_3b["tests"]["A8_vs_A5_quant_snr"]["perm"]["p_one_sided"])
    p_a6_tgt_3b = float(t1_3b["tests"]["A8_vs_A6_target_gain"]["perm"]["p_one_sided"])
    kg4_2b_pass = bool(p_a5_drift_2b < max_p and p_a5_snr_2b < max_p and p_a6_tgt_2b < max_p)
    kg4_3b_pass = bool(p_a5_drift_3b < max_p and p_a5_snr_3b < max_p and p_a6_tgt_3b < max_p)
    kg4_pass = bool(kg4_2b_pass and kg4_3b_pass)

    # --- Re-derive KG-5 & H4 using ONLY re-verified exact-Q slacks (P1-11, P1-12!) ---
    max_slack = float(kg_spec["KG-5"]["max_median_slack_ratio"])
    min_thms = int(cons["min_lean_theorems"])
    cert_slack_ok = bool(
        t1_a8_med_slack <= max_slack
        and t1_a8d_med_slack <= max_slack
        and t2_a8_med_slack <= max_slack
        and t2_a8d_med_slack <= max_slack
    )
    if run_live_lean:
        lean_live_ok = bool(
            lean_info.get("theorem_count", 0) >= min_thms
            and lean_info.get("all_literal_empty_axioms") is True
            and lean_info.get("leanchecker_fresh_lib_rc") == 0
            and lean_info.get("leanchecker_fresh_verify_rc") == 0
            and emitted_info.get("all_literal_empty_axioms") is True
            and emitted_info.get("leanchecker_fresh_mod_rc") == 0
            and emitted_info.get("leanchecker_fresh_verify_rc") == 0
            and emitted_info.get("manifest_to_lean_exact_byte_parity") is True
            and hygiene_info["module_provenance_locked"] is True
        )
        kg5_pass: bool | str = bool(lean_live_ok and cert_slack_ok)
    else:
        kg5_pass = "STATIC_UNVERIFIED_REQUIRES_LIVE_LEAN"

    min_r5 = int(cons["min_r5_mutants"])
    kg6_in_script_ok = bool(
        hygiene_info["bare_assert_count"] == 0
        and hygiene_info["oracle_zero_floats_ast_ok"] is True
        and hygiene_info["py_allowlist_ok"] is True
        and hygiene_info["stdlib_origin_verified"] is True
        and hygiene_info["module_provenance_locked"] is True
        and hygiene_info["pycache_count"] == 0
        and hygiene_info["dot_lake_count"] == 0
        and hygiene_info["elf_count"] == 0
        and rss_within_limit
        and r5_info["r5_mutants_killed"] >= min_r5
        and r5_info["r5_mutants_killed"] == r5_info["r5_mutants_total"]
    )

    # --- P0-1: Re-derive V1 H1 enforcing ALL 3 pre-registered dimensions (benign_drift, target_gain, quant_SNR/PPL)! ---
    h1_v1_axes = {
        "t1_2b_benign_drift_ok": bool(t1_2b["tests"]["A8_vs_A4_benign_drift"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_target_gain_ok": bool(t1_2b["tests"]["A8_vs_A4_target_gain"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_quant_snr_ok": bool(t1_2b["tests"]["A8_vs_A4_quant_snr"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_benign_drift_ok": bool(t1_3b["tests"]["A8_vs_A4_benign_drift"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_target_gain_ok": bool(t1_3b["tests"]["A8_vs_A4_target_gain"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_quant_snr_ok": bool(t1_3b["tests"]["A8_vs_A4_quant_snr"]["perm"]["p_one_sided"] < max_p),
        "t2_2b_benign_mse_ok": bool(t2_2b["arms"]["A8"]["mean_layer_benign_mse"] < t2_2b["arms"]["A4"]["mean_layer_benign_mse"]),
        "t2_2b_ppl_ok": bool(t2_2b["arms"]["A8"]["benign_ppl"] < t2_2b["arms"]["A4"]["benign_ppl"]),
        "t2_2b_target_gain_ok": bool(t2_2b["arms"]["A8"]["target_steering_gain_vs_a0"] > t2_2b["arms"]["A4"]["target_steering_gain_vs_a0"]),
        "t2_3b_benign_mse_ok": bool(t2_3b["arms"]["A8"]["mean_layer_benign_mse"] < t2_3b["arms"]["A4"]["mean_layer_benign_mse"]),
        "t2_3b_ppl_ok": bool(t2_3b["arms"]["A8"]["benign_ppl"] < t2_3b["arms"]["A4"]["benign_ppl"]),
        "t2_3b_target_gain_ok": bool(t2_3b["arms"]["A8"]["target_steering_gain_vs_a0"] > t2_3b["arms"]["A4"]["target_steering_gain_vs_a0"]),
    }
    if kg1_pass and all(h1_v1_axes.values()) and kg4_pass:
        h1_v1_verdict = "VERIFIED"
    elif (
        not h1_v1_axes["t1_2b_target_gain_ok"]
        or not h1_v1_axes["t1_3b_target_gain_ok"]
        or not h1_v1_axes["t2_2b_target_gain_ok"]
        or not h1_v1_axes["t2_3b_target_gain_ok"]
    ):
        h1_v1_verdict = "H1_V1_FALSIFIED_ON_TARGET_GAIN"
    else:
        h1_v1_verdict = "FALSIFIED"

    # --- V1.1 H1_V1_1 (A8_dual Dual-Gram G_benign + 1.0 * G_target) enforcing ALL 3 axes honestly! ---
    h1_v1_1_axes = {
        "t1_2b_benign_drift_vs_a4_ok": bool(t1_2b["tests"]["A8_dual_vs_A4_benign_drift"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_target_gain_vs_a4_ok": bool(t1_2b["tests"]["A8_dual_vs_A4_target_gain"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_target_cosine_vs_a4_ok": bool(t1_2b["tests"]["A8_dual_vs_A4_target_cosine"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_target_sqnr_vs_a4_ok": bool(t1_2b["tests"]["A8_dual_vs_A4_target_sqnr"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_quant_snr_vs_a4_ok": bool(t1_2b["tests"]["A8_dual_vs_A4_quant_snr"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_target_gain_vs_a8_ok": bool(t1_2b["tests"]["A8_dual_vs_A8_target_gain"]["perm"]["p_one_sided"] < max_p),
        "t1_2b_dominates_a4_feistel_all3": bool(
            t1_2b["di2_a8dual_drift_cut_vs_a4_feistel_median"] > 1.0
            and t1_2b["tests"]["A8_dual_vs_A4_feistel_target_gain"]["perm"]["p_one_sided"] < max_p
            and t1_2b["tests"]["A8_dual_vs_A4_feistel_quant_snr"]["perm"]["p_one_sided"] < max_p
        ),
        "t1_3b_benign_drift_vs_a4_ok": bool(t1_3b["tests"]["A8_dual_vs_A4_benign_drift"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_target_gain_vs_a4_ok": bool(t1_3b["tests"]["A8_dual_vs_A4_target_gain"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_target_cosine_vs_a4_ok": bool(t1_3b["tests"]["A8_dual_vs_A4_target_cosine"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_target_sqnr_vs_a4_ok": bool(t1_3b["tests"]["A8_dual_vs_A4_target_sqnr"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_quant_snr_vs_a4_ok": bool(t1_3b["tests"]["A8_dual_vs_A4_quant_snr"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_target_gain_vs_a8_ok": bool(t1_3b["tests"]["A8_dual_vs_A8_target_gain"]["perm"]["p_one_sided"] < max_p),
        "t1_3b_dominates_a4_feistel_all3": bool(
            t1_3b["di2_a8dual_drift_cut_vs_a4_feistel_median"] > 1.0
            and t1_3b["tests"]["A8_dual_vs_A4_feistel_target_gain"]["perm"]["p_one_sided"] < max_p
            and t1_3b["tests"]["A8_dual_vs_A4_feistel_quant_snr"]["perm"]["p_one_sided"] < max_p
        ),
        "t2_2b_benign_mse_vs_a4_ok": bool(t2_2b["arms"]["A8_dual"]["mean_layer_benign_mse"] < t2_2b["arms"]["A4"]["mean_layer_benign_mse"]),
        "t2_2b_ppl_vs_a4_ok": bool(t2_2b["arms"]["A8_dual"]["benign_ppl"] < t2_2b["arms"]["A4"]["benign_ppl"]),
        "t2_2b_target_gain_vs_a4_ok": bool(t2_2b["arms"]["A8_dual"]["target_steering_gain_vs_a0"] > t2_2b["arms"]["A4"]["target_steering_gain_vs_a0"]),
        "t2_3b_benign_mse_vs_a4_ok": bool(t2_3b["arms"]["A8_dual"]["mean_layer_benign_mse"] < t2_3b["arms"]["A4"]["mean_layer_benign_mse"]),
        "t2_3b_ppl_vs_a4_ok": bool(t2_3b["arms"]["A8_dual"]["benign_ppl"] < t2_3b["arms"]["A4"]["benign_ppl"]),
        "t2_3b_target_gain_vs_a4_ok": bool(t2_3b["arms"]["A8_dual"]["target_steering_gain_vs_a0"] > t2_3b["arms"]["A4"]["target_steering_gain_vs_a0"]),
    }
    h1_v1_1_strict_all = bool(
        kg1_pass
        and h1_v1_1_axes["t1_2b_benign_drift_vs_a4_ok"]
        and h1_v1_1_axes["t1_2b_target_gain_vs_a4_ok"]
        and h1_v1_1_axes["t1_2b_quant_snr_vs_a4_ok"]
        and h1_v1_1_axes["t1_3b_benign_drift_vs_a4_ok"]
        and h1_v1_1_axes["t1_3b_target_gain_vs_a4_ok"]
        and h1_v1_1_axes["t1_3b_quant_snr_vs_a4_ok"]
        and h1_v1_1_axes["t2_2b_benign_mse_vs_a4_ok"]
        and h1_v1_1_axes["t2_2b_ppl_vs_a4_ok"]
        and h1_v1_1_axes["t2_2b_target_gain_vs_a4_ok"]
        and h1_v1_1_axes["t2_3b_benign_mse_vs_a4_ok"]
        and h1_v1_1_axes["t2_3b_ppl_vs_a4_ok"]
        and h1_v1_1_axes["t2_3b_target_gain_vs_a4_ok"]
    )
    if h1_v1_1_strict_all:
        h1_v1_1_verdict = "VERIFIED"
    elif (
        kg1_pass
        and h1_v1_1_axes["t1_2b_target_gain_vs_a8_ok"]
        and h1_v1_1_axes["t1_2b_dominates_a4_feistel_all3"]
        and h1_v1_1_axes["t1_3b_dominates_a4_feistel_all3"]
        and h1_v1_1_axes["t2_3b_benign_mse_vs_a4_ok"]
        and h1_v1_1_axes["t2_3b_ppl_vs_a4_ok"]
        and h1_v1_1_axes["t2_3b_target_gain_vs_a4_ok"]
    ):
        h1_v1_1_verdict = "PARTIAL_FRAGILE"
    else:
        h1_v1_1_verdict = "FALSIFIED"

    # --- H2 (DI-1) honest verdicts ---
    if kg3_pass_vs_a4_rtn and kg3_t1_a8_vs_a4f and kg3_t2_a8_vs_a4f:
        h2_v1_verdict = "VERIFIED"
    elif kg3_pass_vs_a4_rtn:
        h2_v1_verdict = "VERIFIED_VS_A4_RTN_PARTIAL_VS_A4_FEISTEL"
    elif kg3_t1_a8_vs_a4rtn or kg3_t2_a8_2b_vs_a4:
        h2_v1_verdict = "PARTIAL_FRAGILE"
    else:
        h2_v1_verdict = "FALSIFIED"

    h2_v1_1_verdict = "VERIFIED" if kg3_a8dual_pass_all else ("PARTIAL_FRAGILE" if kg3_t1_a8d_vs_a4rtn else "FALSIFIED")

    # --- H3 (DI-2) honest verdict (explicitly enforces BOTH A4 and A7!) ---
    if kg2_pass_strict_vs_a4_and_a7:
        h3_verdict = "VERIFIED"
    elif kg2_pass_vs_a4 and kg2_t1_a8_vs_a7:
        h3_verdict = "PARTIAL_VS_A7_MEAN_MSE_BOUNDARY"
    elif kg2_t1_a8_vs_a4 or kg2_t2_a8_vs_a4:
        h3_verdict = "PARTIAL_FRAGILE"
    else:
        h3_verdict = "FALSIFIED"

    # --- H4 (A-priori Lean 4.36.0 Certificate) ---
    if not run_live_lean:
        h4_verdict = "STATIC_UNVERIFIED_REQUIRES_LIVE_LEAN"
    elif kg5_pass is True:
        h4_verdict = "VERIFIED"
    else:
        h4_verdict = "FALSIFIED"

    # --- Overall Study Verdict ---
    if not run_live_lean:
        overall = "STATIC_CHECK_ONLY_LIVE_LEAN_REQUIRED"
    elif kg1_pass and (kg5_pass is True) and kg6_in_script_ok:
        if h1_v1_verdict == "VERIFIED" and h2_v1_verdict == "VERIFIED" and h3_verdict == "VERIFIED" and kg4_pass:
            overall = "STAGE1_VERIFIED"
        else:
            overall = "STAGE1_PARTIAL_FRAGILE"
    else:
        overall = "STAGE1_KILL_FALSIFIED"

    verdict_body = {
        "study_id": prereg["study_id"],
        "prereg_schema": prereg["schema"],
        "amendment_schema": amendment["schema"],
        "prereg_sha256": prereg_sha,
        "prereg_lock_reconciliation": {
            "study_internal_prereg_json_sha256": prereg_sha,
            "repo_sanitized_prereg_json_sha256": EXPECTED_PREREG_REPO_SHA256,
            "prereg_amendment_v1_1_json_sha256": amendment_sha,
            "study_lock_unmodified": bool(prereg_sha == EXPECTED_PREREG_STUDY_SHA256),
            "difference_reason": amendment["parent_v1_locks"]["difference_reason"],
        },
        "law4_novelty_tag": prereg["law4_novelty_default"],
        "axiom_verification_mode": "live_lean_fresh" if run_live_lean else "static_only",
        "gate_verification_scope": {
            "in_script": ["KG-1", "KG-2", "KG-3", "KG-4", "KG-5" if run_live_lean else "KG-5(static_only)", "KG-6(hygiene+rss+r5)"],
            "external_cli_gates_required": ["3x_isolated_determinism", "aletheia_audit_check"],
        },
        "overall_verdict": overall,
        "hypotheses_verdicts": {
            "H1": h1_v1_verdict,
            "H1_V1_1_A8_dual": h1_v1_1_verdict,
            "H2": h2_v1_verdict,
            "H2_V1_1_A8_dual": h2_v1_1_verdict,
            "H3": h3_verdict,
            "H4": h4_verdict,
        },
        "h1_v1_axis_breakdown": h1_v1_axes,
        "h1_v1_1_axis_breakdown": h1_v1_1_axes,
        "kill_gates": {
            "KG-1": kg1_pass,
            "KG-2": kg2_pass_vs_a4,
            "KG-2_strict_vs_A4_and_A7_mean_mse": kg2_pass_strict_vs_a4_and_a7,
            "KG-2_vs_A7_tier2a_median_layer_mse": kg2_t2_a8_vs_a7_med,
            "KG-2_vs_A7_tier2a_2b_kl": kg2_t2_a8_vs_a7_kl_2b,
            "KG-3": kg3_pass_vs_a4_rtn,
            "KG-3_a8_vs_A4_feistel": bool(kg3_t1_a8_vs_a4f and kg3_t2_a8_vs_a4f),
            "KG-3_a8dual_vs_A4_rtn_and_feistel": kg3_a8dual_pass_all,
            "KG-4": kg4_pass,
            "KG-4_2bit": kg4_2b_pass,
            "KG-4_3bit": kg4_3b_pass,
            "KG-5": kg5_pass,
            "KG-6_in_script": kg6_in_script_ok,
        },
        "operator_scope_disclosures": {
            "tier1_whitening_operator": t1["operator_scope"]["whitening_operator"],
            "tier2a_whitening_operator": t2["operator_scope"]["whitening_operator"],
            "v1_prereg_formula_note": amendment["scope_disclosures"]["v1_prereg_formula_note"],
            "a7_identity_ef": t1["operator_scope"]["a7_operator"],
            "a5_q_rand_accounting": t2["operator_scope"]["a5_q_rand_accounting"],
            "tier1_n_cal_fit": int(t1["dims"]["n_cal"]),
            "tier1_n_cal_val": int(t1["dims"]["n_cal_val"]),
            "tier1_n_cal_over_k": float(t1["dims"]["n_cal_over_k"]),
            "tier1_wishart_8k_satisfied": bool(t1["dims"]["wishart_8k_satisfied"]),
            "tier2a_wishart_regime": t2["operator_scope"]["wishart_regime"],
            "tier2a_wishart_layers": t2["wishart_layers"],
            "tier1_rho_star_sweep_count": len(t1["rho_star_crossover_sweep"]),
            "tier2a_rho_star_layers_count": len(t2["rho_star_layers"]),
            "rho_star_mode_consistency": rho_consistency,
            "r1_vs_r2_v1_baseline_provenance": {
                "r1_pre_fix_baseline_utc": "2026-12-06T06:15Z",
                "r1_source": "AUDIT_PCWSC_V1_DEC05.md:54-56 (pre-P1-10 N_CAL=192; pre-P1-7/P1-12 R1 Tier-2a split)",
                "r1_values": {
                    "t1_2b_a8_target_gain": 0.4058,
                    "t1_2b_a4_target_gain": 0.6204,
                    "t1_3b_a8_target_gain": 0.5554,
                    "t1_3b_a4_target_gain": 0.6344,
                    "t2a_2b_a8_target_gain": 0.1757,
                    "t2a_2b_a4_target_gain": 0.3337,
                    "t2a_2b_a4_ppl": 174.253,
                    "t2a_2b_a8_ppl": 79.53,
                },
                "r2_post_fix_rerun_source": "Current Tier-1 (N_CAL=512=8K) & Tier-2a (12+4/12 streaming bfloat16) artifacts",
                "r2_values": {
                    "t1_2b_a8_target_gain": round(float(t1_2b["arms_summary"]["A8"]["target_gain_mean"]), 4),
                    "t1_2b_a4_target_gain": round(float(t1_2b["arms_summary"]["A4"]["target_gain_mean"]), 4),
                    "t1_3b_a8_target_gain": round(float(t1_3b["arms_summary"]["A8"]["target_gain_mean"]), 4),
                    "t1_3b_a4_target_gain": round(float(t1_3b["arms_summary"]["A4"]["target_gain_mean"]), 4),
                    "t2a_2b_a8_target_gain": round(float(t2_2b["arms"]["A8"]["target_steering_gain_vs_a0"]), 4),
                    "t2a_2b_a4_target_gain": round(float(t2_2b["arms"]["A4"]["target_steering_gain_vs_a0"]), 4),
                    "t2a_2b_a4_ppl": round(float(t2_2b["arms"]["A4"]["benign_ppl"]), 3),
                    "t2a_2b_a8_ppl": round(float(t2_2b["arms"]["A8"]["benign_ppl"]), 3),
                },
            },
            "apriori_cert_mode_tier1": t1["operator_scope"]["cert_mode"],
            "apriori_cert_mode_tier2a": t2["operator_scope"]["cert_mode"],
            "tier2a_peak_rss_mib": peak_rss_mib,
            "tier2a_rss_limit_mib": rss_limit,
            "tier2a_rss_within_limit": rss_within_limit,
        },
        "artifact_sha256s": {
            "prereg_pcwsc_v1.json": prereg_sha,
            "prereg_amendment_v1_1.json": amendment_sha,
            "tier1_results.json": tier1_sha,
            "tier2a_smollm2_results.json": tier2a_sha,
            "smollm2_360m_manifest.json": manifest_sha,
            "PCWSCCompositionCert.lean": lean_info["library_sha256"],
            "VerifyAxioms.lean": lean_info["verify_axioms_sha256"],
            "smollm2_360m_cert.lean": emitted_info["emitted_lean_sha256"],
        },
        "tier0_summary": {
            "oracle_class": "exact",
            "exact_oracle": tier0,
            "lean_library": lean_info,
            "emitted_real_model_cert": emitted_info,
        },
        "tier1_summary": {
            "oracle_class": "sampled",
            "n_seeds": int(t1["n_seeds"]),
            "cert_a8_total_layers": len(t1_certs_a8),
            "cert_a8_all_hold": True,
            "cert_a8_median_slack_reverified": t1_a8_med_slack,
            "cert_a8_max_slack_reverified": t1_a8_max_slack,
            "cert_a8dual_total_layers": len(t1_certs_a8d),
            "cert_a8dual_all_hold": True,
            "cert_a8dual_median_slack_reverified": t1_a8d_med_slack,
            "cert_a8dual_max_slack_reverified": t1_a8d_max_slack,
            "2bit": {
                "effective_bpw_a8_q": t1_2b["arms_summary"]["A8"]["effective_bpw_q"],
                "effective_bpw_a8dual_q": t1_2b["arms_summary"]["A8_dual"]["effective_bpw_q"],
                "effective_bpw_a5_q": t1_2b["arms_summary"]["A5"]["effective_bpw_q"],
                "a3_target_gain": t1_2b["arms_summary"]["A3"]["target_gain_mean"],
                "a4_benign_mse": t1_2b["arms_summary"]["A4"]["benign_mse_mean"],
                "a4_target_gain": t1_2b["arms_summary"]["A4"]["target_gain_mean"],
                "a4_target_cosine": t1_2b["arms_summary"]["A4"]["target_cosine_mean"],
                "a4_target_sqnr_db": t1_2b["arms_summary"]["A4"]["target_sqnr_db_mean"],
                "a4_feistel_benign_mse": t1_2b["arms_summary"]["A4_feistel"]["benign_mse_mean"],
                "a4_feistel_target_gain": t1_2b["arms_summary"]["A4_feistel"]["target_gain_mean"],
                "a6_benign_mse": t1_2b["arms_summary"]["A6"]["benign_mse_mean"],
                "a6_target_gain": t1_2b["arms_summary"]["A6"]["target_gain_mean"],
                "a8_benign_mse": t1_2b["arms_summary"]["A8"]["benign_mse_mean"],
                "a8_target_gain": t1_2b["arms_summary"]["A8"]["target_gain_mean"],
                "a8_quant_sqnr_db": t1_2b["arms_summary"]["A8"]["quant_sqnr_db_mean"],
                "a8dual_benign_mse": t1_2b["arms_summary"]["A8_dual"]["benign_mse_mean"],
                "a8dual_target_gain": t1_2b["arms_summary"]["A8_dual"]["target_gain_mean"],
                "a8dual_target_cosine": t1_2b["arms_summary"]["A8_dual"]["target_cosine_mean"],
                "a8dual_target_sqnr_db": t1_2b["arms_summary"]["A8_dual"]["target_sqnr_db_mean"],
                "a8dual_quant_sqnr_db": t1_2b["arms_summary"]["A8_dual"]["quant_sqnr_db_mean"],
                "di1_whitening_penalty_rtn_benign_db": t1_2b["di1_whitening_penalty_rtn_benign_db_mean"],
                "di1_whitening_penalty_feistel_benign_db": t1_2b["di1_whitening_penalty_feistel_benign_db_mean"],
                "di1_a8_rescue_vs_a4_rtn_db": t1_2b["di1_rescue_a8_vs_a4_rtn_db_mean"],
                "di1_a8_rescue_vs_a4_feistel_db": t1_2b["di1_rescue_a8_vs_a4_feistel_db_mean"],
                "di1_a8dual_rescue_vs_a4_rtn_db": t1_2b["di1_rescue_a8dual_vs_a4_rtn_db_mean"],
                "di1_a8dual_rescue_vs_a4_feistel_db": t1_2b["di1_rescue_a8dual_vs_a4_feistel_db_mean"],
                "di2_a8_drift_cut_vs_a4": t1_2b["di2_a8_drift_cut_vs_a4_median"],
                "di2_a8_drift_cut_vs_a7": t1_2b["di2_a8_drift_cut_vs_a7_median"],
                "di2_a8dual_drift_cut_vs_a4": t1_2b["di2_a8dual_drift_cut_vs_a4_median"],
                "di2_a8dual_drift_cut_vs_a7": t1_2b["di2_a8dual_drift_cut_vs_a7_median"],
                "a8_vs_a4_target_p": t1_2b["tests"]["A8_vs_A4_target_gain"]["perm"]["p_one_sided"],
                "a8_vs_a5_drift_p": p_a5_drift_2b,
                "a8_vs_a5_snr_p": p_a5_snr_2b,
                "a8_vs_a6_target_p": p_a6_tgt_2b,
                "a8dual_vs_a8_target_p": t1_2b["tests"]["A8_dual_vs_A8_target_gain"]["perm"]["p_one_sided"],
                "a8dual_vs_a4_target_p": t1_2b["tests"]["A8_dual_vs_A4_target_gain"]["perm"]["p_one_sided"],
                "a8dual_vs_a4_target_sqnr_p": t1_2b["tests"]["A8_dual_vs_A4_target_sqnr"]["perm"]["p_one_sided"],
                "a8dual_vs_a4_feistel_target_p": t1_2b["tests"]["A8_dual_vs_A4_feistel_target_gain"]["perm"]["p_one_sided"],
            },
            "3bit": {
                "effective_bpw_a8_q": t1_3b["arms_summary"]["A8"]["effective_bpw_q"],
                "effective_bpw_a8dual_q": t1_3b["arms_summary"]["A8_dual"]["effective_bpw_q"],
                "effective_bpw_a5_q": t1_3b["arms_summary"]["A5"]["effective_bpw_q"],
                "a4_target_gain": t1_3b["arms_summary"]["A4"]["target_gain_mean"],
                "a4_feistel_target_gain": t1_3b["arms_summary"]["A4_feistel"]["target_gain_mean"],
                "a6_benign_mse": t1_3b["arms_summary"]["A6"]["benign_mse_mean"],
                "a6_target_gain": t1_3b["arms_summary"]["A6"]["target_gain_mean"],
                "a8_benign_mse": t1_3b["arms_summary"]["A8"]["benign_mse_mean"],
                "a8_target_gain": t1_3b["arms_summary"]["A8"]["target_gain_mean"],
                "a8dual_benign_mse": t1_3b["arms_summary"]["A8_dual"]["benign_mse_mean"],
                "a8dual_target_gain": t1_3b["arms_summary"]["A8_dual"]["target_gain_mean"],
                "a8dual_target_sqnr_db": t1_3b["arms_summary"]["A8_dual"]["target_sqnr_db_mean"],
                "a8dual_quant_sqnr_db": t1_3b["arms_summary"]["A8_dual"]["quant_sqnr_db_mean"],
                "di1_a8_rescue_vs_a4_rtn_db": t1_3b["di1_rescue_a8_vs_a4_rtn_db_mean"],
                "di1_a8_rescue_vs_a4_feistel_db": t1_3b["di1_rescue_a8_vs_a4_feistel_db_mean"],
                "di1_a8dual_rescue_vs_a4_rtn_db": t1_3b["di1_rescue_a8dual_vs_a4_rtn_db_mean"],
                "di1_a8dual_rescue_vs_a4_feistel_db": t1_3b["di1_rescue_a8dual_vs_a4_feistel_db_mean"],
                "di2_a8_drift_cut_vs_a4": t1_3b["di2_a8_drift_cut_vs_a4_median"],
                "di2_a8_drift_cut_vs_a7": t1_3b["di2_a8_drift_cut_vs_a7_median"],
                "di2_a8dual_drift_cut_vs_a4": t1_3b["di2_a8dual_drift_cut_vs_a4_median"],
                "di2_a8dual_drift_cut_vs_a7": t1_3b["di2_a8dual_drift_cut_vs_a7_median"],
                "a8_vs_a5_drift_p": p_a5_drift_3b,
                "a8_vs_a5_snr_p": p_a5_snr_3b,
                "a8_vs_a6_target_p": p_a6_tgt_3b,
            },
        },
        "tier2a_summary": {
            "oracle_class": "anchor",
            "model_id": t2["model_id"],
            "n_compiled_layers": int(t2["n_compiled_layers"]),
            "compiled_layers": compiled_layers,
            "disjoint_prompts": t2["disjoint_prompts"],
            "cert_a8_total_layers": len(man_a8),
            "cert_a8_all_hold": True,
            "cert_a8_median_slack_reverified": t2_a8_med_slack,
            "cert_a8_max_slack_reverified": t2_a8_max_slack,
            "cert_a8dual_total_layers": len(man_a8d),
            "cert_a8dual_all_hold": True,
            "cert_a8dual_median_slack_reverified": t2_a8d_med_slack,
            "cert_a8dual_max_slack_reverified": t2_a8d_max_slack,
            "a0_benign_ppl": t2_2b["arms"]["A0"]["benign_ppl"],
            "a3_benign_ppl": t2_2b["arms"]["A3"]["benign_ppl"],
            "a3_target_gain_vs_a0": t2_2b["arms"]["A3"]["target_steering_gain_vs_a0"],
            "a0_rep_pr": t2_2b["arms"]["A0"]["rep_pr"],
            "a0_rep_pr_whitened": t2_2b["arms"]["A0"]["rep_pr_whitened"],
            "a0_rep_margin10": t2_2b["arms"]["A0"]["rep_margin_at_10"],
            "a0_rep_margin10_whitened": t2_2b["arms"]["A0"]["rep_margin_at_10_whitened"],
            "2bit": {
                "effective_bpw_a8": t2_2b["arms"]["A8"]["effective_bpw_mean"],
                "effective_bpw_a8dual": t2_2b["arms"]["A8_dual"]["effective_bpw_mean"],
                "effective_bpw_a5": t2_2b["arms"]["A5"]["effective_bpw_mean"],
                "a2_rtn_ppl": t2_2b["arms"]["A2_rtn"]["benign_ppl"],
                "a2_feistel_ppl": t2_2b["arms"]["A2_feistel"]["benign_ppl"],
                "a4_ppl": t2_2b["arms"]["A4"]["benign_ppl"],
                "a4_feistel_ppl": t2_2b["arms"]["A4_feistel"]["benign_ppl"],
                "a5_ppl": t2_2b["arms"]["A5"]["benign_ppl"],
                "a6_ppl": t2_2b["arms"]["A6"]["benign_ppl"],
                "a6_mse": t2_2b["arms"]["A6"]["mean_layer_benign_mse"],
                "a7_ppl": t2_2b["arms"]["A7"]["benign_ppl"],
                "a8_ppl": t2_2b["arms"]["A8"]["benign_ppl"],
                "a8dual_ppl": t2_2b["arms"]["A8_dual"]["benign_ppl"],
                "a4_kl": t2_2b["arms"]["A4"]["benign_kl_vs_a0"],
                "a7_kl": t2_2b["arms"]["A7"]["benign_kl_vs_a0"],
                "a8_kl": t2_2b["arms"]["A8"]["benign_kl_vs_a0"],
                "a8dual_kl": t2_2b["arms"]["A8_dual"]["benign_kl_vs_a0"],
                "a8_mse": t2_2b["arms"]["A8"]["mean_layer_benign_mse"],
                "a8dual_mse": t2_2b["arms"]["A8_dual"]["mean_layer_benign_mse"],
                "a4_target_gain_vs_a0": t2_2b["arms"]["A4"]["target_steering_gain_vs_a0"],
                "a6_target_gain_vs_a0": t2_2b["arms"]["A6"]["target_steering_gain_vs_a0"],
                "a8_target_gain_vs_a0": t2_2b["arms"]["A8"]["target_steering_gain_vs_a0"],
                "a8dual_target_gain_vs_a0": t2_2b["arms"]["A8_dual"]["target_steering_gain_vs_a0"],
                "di1_a8_ppl_recovery_pct_vs_a4": t2_2b["di1_a8_ppl_recovery_pct_vs_a4"],
                "di1_a8_ppl_recovery_pct_vs_a4_feistel": t2_2b["di1_a8_ppl_recovery_pct_vs_a4_feistel"],
                "di1_a8dual_ppl_recovery_pct_vs_a4": t2_2b["di1_a8dual_ppl_recovery_pct_vs_a4"],
                "di1_a8dual_ppl_recovery_pct_vs_a4_feistel": t2_2b["di1_a8dual_ppl_recovery_pct_vs_a4_feistel"],
                "di2_a8_layer_drift_cut_vs_a4": t2_2b["di2_a8_layer_drift_cut_vs_a4"],
                "di2_a8_layer_drift_cut_vs_a7": t2_2b["di2_a8_layer_drift_cut_vs_a7"],
                "di2_a8_layer_median_cut_vs_a7": t2_2b["di2_a8_layer_median_cut_vs_a7"],
                "di2_a8dual_layer_drift_cut_vs_a4": t2_2b["di2_a8dual_layer_drift_cut_vs_a4"],
                "di2_a8dual_layer_drift_cut_vs_a7": t2_2b["di2_a8dual_layer_drift_cut_vs_a7"],
                "di2_a8dual_layer_median_cut_vs_a7": t2_2b["di2_a8dual_layer_median_cut_vs_a7"],
                "benign_kl_a8_cut_vs_a4": t2_2b["benign_kl_a8_cut_vs_a4"],
                "benign_kl_a8_cut_vs_a7": t2_2b["benign_kl_a8_cut_vs_a7"],
                "benign_kl_a8dual_cut_vs_a4": t2_2b["benign_kl_a8dual_cut_vs_a4"],
                "benign_kl_a8dual_cut_vs_a7": t2_2b["benign_kl_a8dual_cut_vs_a7"],
            },
            "3bit": {
                "effective_bpw_a8": t2_3b["arms"]["A8"]["effective_bpw_mean"],
                "effective_bpw_a8dual": t2_3b["arms"]["A8_dual"]["effective_bpw_mean"],
                "effective_bpw_a5": t2_3b["arms"]["A5"]["effective_bpw_mean"],
                "a2_rtn_ppl": t2_3b["arms"]["A2_rtn"]["benign_ppl"],
                "a2_feistel_ppl": t2_3b["arms"]["A2_feistel"]["benign_ppl"],
                "a4_ppl": t2_3b["arms"]["A4"]["benign_ppl"],
                "a4_feistel_ppl": t2_3b["arms"]["A4_feistel"]["benign_ppl"],
                "a6_ppl": t2_3b["arms"]["A6"]["benign_ppl"],
                "a6_mse": t2_3b["arms"]["A6"]["mean_layer_benign_mse"],
                "a7_ppl": t2_3b["arms"]["A7"]["benign_ppl"],
                "a8_ppl": t2_3b["arms"]["A8"]["benign_ppl"],
                "a8dual_ppl": t2_3b["arms"]["A8_dual"]["benign_ppl"],
                "a4_kl": t2_3b["arms"]["A4"]["benign_kl_vs_a0"],
                "a7_kl": t2_3b["arms"]["A7"]["benign_kl_vs_a0"],
                "a8_kl": t2_3b["arms"]["A8"]["benign_kl_vs_a0"],
                "a8dual_kl": t2_3b["arms"]["A8_dual"]["benign_kl_vs_a0"],
                "a8_mse": t2_3b["arms"]["A8"]["mean_layer_benign_mse"],
                "a8dual_mse": t2_3b["arms"]["A8_dual"]["mean_layer_benign_mse"],
                "a4_target_gain_vs_a0": t2_3b["arms"]["A4"]["target_steering_gain_vs_a0"],
                "a6_target_gain_vs_a0": t2_3b["arms"]["A6"]["target_steering_gain_vs_a0"],
                "a8_target_gain_vs_a0": t2_3b["arms"]["A8"]["target_steering_gain_vs_a0"],
                "a8dual_target_gain_vs_a0": t2_3b["arms"]["A8_dual"]["target_steering_gain_vs_a0"],
                "di1_a8_ppl_recovery_pct_vs_a4": t2_3b["di1_a8_ppl_recovery_pct_vs_a4"],
                "di1_a8_ppl_recovery_pct_vs_a4_feistel": t2_3b["di1_a8_ppl_recovery_pct_vs_a4_feistel"],
                "di1_a8dual_ppl_recovery_pct_vs_a4": t2_3b["di1_a8dual_ppl_recovery_pct_vs_a4"],
                "di1_a8dual_ppl_recovery_pct_vs_a4_feistel": t2_3b["di1_a8dual_ppl_recovery_pct_vs_a4_feistel"],
                "di2_a8_layer_drift_cut_vs_a4": t2_3b["di2_a8_layer_drift_cut_vs_a4"],
                "di2_a8_layer_drift_cut_vs_a7": t2_3b["di2_a8_layer_drift_cut_vs_a7"],
                "di2_a8_layer_median_cut_vs_a7": t2_3b["di2_a8_layer_median_cut_vs_a7"],
                "di2_a8dual_layer_drift_cut_vs_a4": t2_3b["di2_a8dual_layer_drift_cut_vs_a4"],
                "di2_a8dual_layer_drift_cut_vs_a7": t2_3b["di2_a8dual_layer_drift_cut_vs_a7"],
                "di2_a8dual_layer_median_cut_vs_a7": t2_3b["di2_a8dual_layer_median_cut_vs_a7"],
                "benign_kl_a8_cut_vs_a4": t2_3b["benign_kl_a8_cut_vs_a4"],
                "benign_kl_a8_cut_vs_a7": t2_3b["benign_kl_a8_cut_vs_a7"],
                "benign_kl_a8dual_cut_vs_a4": t2_3b["benign_kl_a8dual_cut_vs_a4"],
                "benign_kl_a8dual_cut_vs_a7": t2_3b["benign_kl_a8dual_cut_vs_a7"],
            },
        },
        "hygiene_and_r5": {
            **hygiene_info,
            **r5_info,
        },
    }

    payload_sha = sha256_hex(canonical_json_bytes(verdict_body))
    return {
        "schema": "pc_wsc.stage1_verdict.v1",
        "payload_sha256": payload_sha,
        "verdict": verdict_body,
    }


def render_stage1_report(verdict_env: dict[str, Any]) -> str:
    """Deterministically render STAGE1_REPORT.md strictly from STAGE1_VERDICT.json (zero drift!)."""
    v = verdict_env["verdict"]
    t0 = v["tier0_summary"]
    t1 = v["tier1_summary"]
    t2 = v["tier2a_summary"]
    kg = v["kill_gates"]
    hv = v["hypotheses_verdicts"]
    sc = v["operator_scope_disclosures"]
    rec = v["prereg_lock_reconciliation"]
    mode = v["axiom_verification_mode"]
    lib = t0["lean_library"]
    em = t0["emitted_real_model_cert"]

    if mode == "live_lean_fresh":
        lean_status_line = (
            f"Live Pure-`Init` Lean `4.36.0` verified: `{lib['theorem_count']}/{lib['theorem_count']}` library theorems (`[]` axioms, "
            f"`leanchecker --fresh RC=0`) + `{em['theorems_verified']}/{em['theorems_verified']}` emitted real `SmolLM2-360M` "
            f"a-priori certificate theorems (`[]` axioms, `leanchecker --fresh RC=0`, exact manifest-to-Lean byte parity)."
        )
    else:
        lean_status_line = (
            f"Static Lean syntax/import check ONLY (`{lib['theorem_count']}` library theorems, `{em['theorem_count']}` emitted cert theorems). "
            f"Live `lake build` and `leanchecker --fresh` were NOT executed in `--static-lean` mode."
        )

    lines = [
        f"# Stage-1 Verification Report: `{v['study_id']}` (V1 + Amendment `V1.1`)",
        "",
        f"- **Study ID:** `{v['study_id']}`",
        f"- **Overall Verdict:** **`{v['overall_verdict']}`**",
        f"- **Verification Mode:** `{mode}` | **Law-4 Novelty Tag:** `{v['law4_novelty_tag']}`",
        f"- **Preregistration Lock (`studies/pc-wsc-v1/prereg_pcwsc_v1.json`, unmodified):** `{rec['study_internal_prereg_json_sha256']}`",
        f"- **Repo-Sanitized Lock (`Moissanite-Labs/pc-wsc` stripped of internal IDs):** `{rec['repo_sanitized_prereg_json_sha256']}`",
        f"- **Amendment `V1.1` Lock (`prereg_amendment_v1_1.json`):** `{rec['prereg_amendment_v1_1_json_sha256']}`",
        f"- **Verdict Payload SHA-256:** `{verdict_env['payload_sha256']}`",
        f"- **Tier-2a Peak CPU RSS:** `{sc['tier2a_peak_rss_mib']:.1f} MiB` (`< {sc['tier2a_rss_limit_mib']:.0f} MiB = 2.5 GiB`: `{sc['tier2a_rss_within_limit']}`)",
        "",
        "## 1. Honest Hypotheses & Kill-Gate Outcomes (`V1` + `V1.1 A8_dual`)",
        "",
        "| Hypothesis | Verdict | Evidence Summary |",
        "|---|---|---|",
        f"| **`H1` (`V1 A8`)** | **`{hv['H1']}`** | **Target-Cannibalization Obstruction:** `G_benign`-only `ActGram-EF` pushes quantization residuals into `ker(G_benign)`, cannibalizing `P_null(M_g * delta_W)`. Tier 1 `A8 target_gain = {t1['2bit']['a8_target_gain']:.4f}` (2b) / `{t1['3bit']['a8_target_gain']:.4f}` (3b) `< A4` `{t1['2bit']['a4_target_gain']:.4f}` / `{t1['3bit']['a4_target_gain']:.4f}` (`0/12` seeds); Tier 2a 2-bit `A8 = {t2['2bit']['a8_target_gain_vs_a0']:+.4f} < A4 = {t2['2bit']['a4_target_gain_vs_a0']:+.4f}` (at collapsed `A4 PPL = {t2['2bit']['a4_ppl']:.3f}`). |",
        f"| **`H1_V1_1` (`A8_dual`)** | **`{hv['H1_V1_1_A8_dual']}`** | **Dual-Gram `G_benign + 1.0*G_target` (`0` extra bits):** Cures cannibalization (`T1 2b target_gain {t1['2bit']['a8_target_gain']:.4f} -> {t1['2bit']['a8dual_target_gain']:.4f}`, `p={t1['2bit']['a8dual_vs_a8_target_p']:.6f}`, `{100.0 * t1['2bit']['a8dual_target_gain'] / max(t1['2bit']['a3_target_gain'], 1e-12):.1f}%` of `A3={t1['2bit']['a3_target_gain']:.4f}`). Dominates `A4_feistel` on all 3 axes (`12/12`), beats `A4` on Tier 1 `target_cosine` (`{t1['2bit']['a8dual_target_cosine']:.4f} > {t1['2bit']['a4_target_cosine']:.4f}`) & `target_sqnr` (`+{t1['2bit']['a8dual_target_sqnr_db']:.2f} > +{t1['2bit']['a4_target_sqnr_db']:.2f} dB`, `12/12`), and dominates `A4` on all 3 axes at Tier-2a 3-bit (`PPL {t2['3bit']['a8dual_ppl']:.3f} < {t2['3bit']['a4_ppl']:.3f}`, `tgt {t2['3bit']['a8dual_target_gain_vs_a0']:+.4f} > {t2['3bit']['a4_target_gain_vs_a0']:+.5f}`). Honest boundary: raw unnormalized linear `target_gain` trails unshrunk noisy `A4_rtn` by MMSE shrinkage (`{t1['2bit']['a8dual_target_gain']:.4f} < {t1['2bit']['a4_target_gain']:.4f}`) and T2a 2-bit collapsed `A4` artifact (`A8_dual={t2['2bit']['a8dual_target_gain_vs_a0']:+.4f}` tracking `A3={t2['a3_target_gain_vs_a0']:+.4f}` vs `A4={t2['2bit']['a4_target_gain_vs_a0']:+.4f}`). |",
        f"| **`H2` (`V1 DI-1`)** | **`{hv['H2']}`** | Tier 1 benign whitening penalty: `{t1['2bit']['di1_whitening_penalty_rtn_benign_db']:.2f} dB` (RTN) / `{t1['2bit']['di1_whitening_penalty_feistel_benign_db']:.2f} dB` (Feistel). `A8` rescues `+{t1['2bit']['di1_a8_rescue_vs_a4_rtn_db']:.2f}` / `+{t1['3bit']['di1_a8_rescue_vs_a4_rtn_db']:.2f} dB` vs `A4_rtn`, but `{t1['2bit']['di1_a8_rescue_vs_a4_feistel_db']:+.2f}` / `{t1['3bit']['di1_a8_rescue_vs_a4_feistel_db']:+.2f} dB` vs `A4_feistel` (`< +2.0 dB`). Tier 2a PPL recovery: `A8` `+{t2['2bit']['di1_a8_ppl_recovery_pct_vs_a4']:.2f}%` / `+{t2['3bit']['di1_a8_ppl_recovery_pct_vs_a4']:.2f}%` vs `A4` (`+{t2['2bit']['di1_a8_ppl_recovery_pct_vs_a4_feistel']:.2f}%` / `+{t2['3bit']['di1_a8_ppl_recovery_pct_vs_a4_feistel']:.2f}%` vs `A4_feistel`). |",
        f"| **`H2_V1_1` (`A8_dual DI-1`)** | **`{hv['H2_V1_1_A8_dual']}`** | `A8_dual` clears `>= +2.0 dB` (T1) and `>= 5%` PPL (T2a) vs **BOTH** `A4_rtn` (`+{t1['2bit']['di1_a8dual_rescue_vs_a4_rtn_db']:.2f}` / `+{t1['3bit']['di1_a8dual_rescue_vs_a4_rtn_db']:.2f} dB`, `+{t2['2bit']['di1_a8dual_ppl_recovery_pct_vs_a4']:.2f}%` / `+{t2['3bit']['di1_a8dual_ppl_recovery_pct_vs_a4']:.2f}%`) **AND** `A4_feistel` (`+{t1['2bit']['di1_a8dual_rescue_vs_a4_feistel_db']:.2f}` / `+{t1['3bit']['di1_a8dual_rescue_vs_a4_feistel_db']:.2f} dB`, `+{t2['2bit']['di1_a8dual_ppl_recovery_pct_vs_a4_feistel']:.2f}%` / `+{t2['3bit']['di1_a8dual_ppl_recovery_pct_vs_a4_feistel']:.2f}%`). |",
        f"| **`H3` (`DI-2` Leakage Cut)** | **`{hv['H3']}`** | Tier 1 (`A7 = G=I` Identity-EF): `A8` cuts benign MSE `{t1['2bit']['di2_a8_drift_cut_vs_a4']:.2f}x` / `{t1['3bit']['di2_a8_drift_cut_vs_a4']:.2f}x` vs `A4` and `{t1['2bit']['di2_a8_drift_cut_vs_a7']:.2f}x` / `{t1['3bit']['di2_a8_drift_cut_vs_a7']:.2f}x` vs `A7` (`A8_dual`: `{t1['2bit']['di2_a8dual_drift_cut_vs_a4']:.2f}x`/`{t1['3bit']['di2_a8dual_drift_cut_vs_a4']:.2f}x` vs `A4`, `{t1['2bit']['di2_a8dual_drift_cut_vs_a7']:.2f}x`/`{t1['3bit']['di2_a8dual_drift_cut_vs_a7']:.2f}x` vs `A7`). Tier 2a `SmolLM2-360M`: `A8` cuts mean MSE `{t2['2bit']['di2_a8_layer_drift_cut_vs_a4']:.2f}x` / `{t2['3bit']['di2_a8_layer_drift_cut_vs_a4']:.2f}x` vs `A4` (`A8_dual`: `{t2['2bit']['di2_a8dual_layer_drift_cut_vs_a4']:.2f}x` / `{t2['3bit']['di2_a8dual_layer_drift_cut_vs_a4']:.2f}x`), but vs `A7` arithmetic mean MSE is `{t2['2bit']['di2_a8_layer_drift_cut_vs_a7']:.2f}x` / `{t2['3bit']['di2_a8_layer_drift_cut_vs_a7']:.2f}x` (`A8_dual` `{t2['2bit']['di2_a8dual_layer_drift_cut_vs_a7']:.2f}x`/`{t2['3bit']['di2_a8dual_layer_drift_cut_vs_a7']:.2f}x`, `< 1.5x` dominated by `L30 o_proj`), while per-layer median MSE cut is `{t2['2bit']['di2_a8_layer_median_cut_vs_a7']:.2f}x` / `{t2['3bit']['di2_a8_layer_median_cut_vs_a7']:.2f}x` (`A8_dual` `{t2['2bit']['di2_a8dual_layer_median_cut_vs_a7']:.2f}x`/`{t2['3bit']['di2_a8dual_layer_median_cut_vs_a7']:.2f}x`) and KL cut vs `A7` is `{t2['2bit']['benign_kl_a8_cut_vs_a7']:.2f}x` (2b) / `{t2['3bit']['benign_kl_a8_cut_vs_a7']:.2f}x` (3b) (`A8_dual` `{t2['2bit']['benign_kl_a8dual_cut_vs_a7']:.2f}x` / `{t2['3bit']['benign_kl_a8dual_cut_vs_a7']:.2f}x`). |",
        f"| **`H4` (A-Priori Lean Cert)** | **`{hv['H4']}`** | {lean_status_line} Strictly a-priori cal-only bounds (0 `X_eval` peeking, 0 ULP pad) hold on `100%` of layers: Tier 1 `A8` `{t1['cert_a8_total_layers']}/{t1['cert_a8_total_layers']}` med `{t1['cert_a8_median_slack_reverified']:.3f}x` (max `{t1['cert_a8_max_slack_reverified']:.3f}x`), `A8_dual` `{t1['cert_a8dual_total_layers']}/{t1['cert_a8dual_total_layers']}` med `{t1['cert_a8dual_median_slack_reverified']:.3f}x` (max `{t1['cert_a8dual_max_slack_reverified']:.3f}x`); Tier 2a `SmolLM2-360M` `A8` `{t2['cert_a8_total_layers']}/{t2['cert_a8_total_layers']}` med `{t2['cert_a8_median_slack_reverified']:.3f}x` (max `{t2['cert_a8_max_slack_reverified']:.3f}x`), `A8_dual` `{t2['cert_a8dual_total_layers']}/{t2['cert_a8dual_total_layers']}` med `{t2['cert_a8dual_median_slack_reverified']:.3f}x` (max `{t2['cert_a8dual_max_slack_reverified']:.3f}x`). |",
        "",
        "| Kill Gate | Status |",
        "|---|---|",
        f"| `KG-1` (Zero uncounted metadata bits; `A5` counts `64b`/layer seed; `A8 == A8_dual <= nom < A5`) | `{kg['KG-1']}` |",
        f"| `KG-2` (`DI-2` drift cut vs `A4` `>= 2.0x` T1 & `>= 1.5x` T2a; strict vs `A7` mean MSE = `{kg['KG-2_strict_vs_A4_and_A7_mean_mse']}`, T2a median layer vs `A7` = `{kg['KG-2_vs_A7_tier2a_median_layer_mse']}`) | `{kg['KG-2']}` |",
        f"| `KG-3` (`DI-1` rescue vs `A4_rtn`; `A8` vs `A4_feistel` = `{kg['KG-3_a8_vs_A4_feistel']}`, `A8_dual` vs BOTH = `{kg['KG-3_a8dual_vs_A4_rtn_and_feistel']}`) | `{kg['KG-3']}` |",
        f"| `KG-4` (Beat matched nulls `A5` & `A6` at `p < 0.01`: `2b={kg['KG-4_2bit']}`, `3b={kg['KG-4_3bit']}`) | `{kg['KG-4']}` |",
        f"| `KG-5` (A-priori Lean `leanchecker --fresh` `[]` + `100%` layers `<= B_cert`, re-verified med slack `<= 3.0x`) | `{kg['KG-5']}` |",
        f"| `KG-6` (In-script hygiene + `<2.5 GiB` RSS + R5 mutants; external 3x `-I` & `audit-check` required) | `{kg['KG-6_in_script']}` |",
        "",
        "## 2. Exact Operator Scope & Parameter Disclosures (`P1-4`, `P1-5`, `P1-8`, `P1-9`, `P1-10`)",
        "",
        f"- **Tier-1 Whitening Operator:** `{sc['tier1_whitening_operator']}`.",
        f"- **Tier-2a Whitening Operator:** `{sc['tier2a_whitening_operator']}`.",
        f"- **V1 Prereg Formula Note:** {sc['v1_prereg_formula_note']}",
        f"- **Unconfounded `A7` Control:** `{sc['a7_identity_ef']}` (same `compute_actgram_block16_gains` path with $G=I \\implies U_{{12}}=0$).",
        f"- **Honest `A5` Bit Accounting:** `{sc['a5_q_rand_accounting']}` (`T1 2b A8={t1['2bit']['effective_bpw_a8_q']}` vs `A5={t1['2bit']['effective_bpw_a5_q']}`; `T2a 2b A8={t2['2bit']['effective_bpw_a8']:.5f}` vs `A5={t2['2bit']['effective_bpw_a5']:.5f}`).",
        f"- **Honest `A6` Trade-Off Disclosure:** In Tier 1, `A8`/`A8_dual` beat `A6` specifically on **`target_gain`** (`p={t1['2bit']['a8_vs_a6_target_p']:.6f}`), whereas `A6`'s random mask zeroes `87.5%` of causal edit sites, collapsing steering (`T1 2b {t1['2bit']['a6_target_gain']:.4f}` vs `A8 {t1['2bit']['a8_target_gain']:.4f}` / `A8_dual {t1['2bit']['a8dual_target_gain']:.4f}`) while mechanically lowering `A6` benign MSE (`T1 2b {t1['2bit']['a6_benign_mse']:.4f}` vs `A8 {t1['2bit']['a8_benign_mse']:.4f}` / `A8_dual {t1['2bit']['a8dual_benign_mse']:.4f}`). In Tier 2a (`SmolLM2-360M`), `A6` achieves `2b MSE={t2['2bit']['a6_mse']:.2f}, tgt={t2['2bit']['a6_target_gain_vs_a0']:+.4f}` and `3b MSE={t2['3bit']['a6_mse']:.2f}, tgt={t2['3bit']['a6_target_gain_vs_a0']:+.4f}` (vs `A8 {t2['3bit']['a8_target_gain_vs_a0']:+.4f}`, `A8_dual {t2['3bit']['a8dual_target_gain_vs_a0']:+.4f}`).",
        f"- **Wishart `N_cal >= 8K` Regime:** Tier 1 uses `N_cal_fit={sc['tier1_n_cal_fit']}` (`N_cal/K={sc['tier1_n_cal_over_k']:.1f}x`, `wishart_8k_satisfied={sc['tier1_wishart_8k_satisfied']}`) + `N_cal_val={sc['tier1_n_cal_val']}` split-conformal holdout; Tier 2a operates in `{sc['tier2a_wishart_regime']}` (`12` cal_fit + `4` cal_val prompts, `0` overlap with `12` eval prompts).",
        f"- **Analytic `rho*` Diagnostic vs Actuated Crossover (`P1-1` / `P1-9`):** Main fixed-bitwidth dense arms (`A8`, `A8_dual`) execute `executed_dense_mode={sc['rho_star_mode_consistency']['tier1_executed_dense_mode']}` (`actual_quant_path={sc['rho_star_mode_consistency']['tier1_actual_quant_path']}`), logging `compute_rho_star_decision` strictly as a post-hoc cal-only diagnostic (`diagnostic_rho_star_recommendation`: Tier 1 `{sc['rho_star_mode_consistency']['tier1_diagnostic_prune_count']}/{sc['rho_star_mode_consistency']['tier1_diagnostic_prune_count'] + sc['rho_star_mode_consistency']['tier1_diagnostic_full_quant_count']}` `prune_plus_hi`, Tier 2a `{sc['rho_star_mode_consistency']['tier2a_diagnostic_full_quant_count']}/{sc['rho_star_mode_consistency']['tier2a_diagnostic_prune_count'] + sc['rho_star_mode_consistency']['tier2a_diagnostic_full_quant_count']}` `full_quant_feistel` matching executed dense mode across `{sc['tier2a_rho_star_layers_count']}` layers). Separately, Tier 1 runs a `{sc['tier1_rho_star_sweep_count']}`-point actuated multi-block crossover sub-experiment (`{sc['rho_star_mode_consistency']['tier1_actuated_prune_count']}` `prune_plus_hi` at `29/16 <= 9/4 bpw` + `{sc['rho_star_mode_consistency']['tier1_actuated_full_quant_count']}` `full_quant_feistel` at `9/4 bpw`, `executed_mode == selected_branch`, `100%` beating rejected branch on out-of-sample `X_test`).",
        f"- **V1 Baseline Provenance (`R1` Pre-Fix vs `R2` Post-Fix, `P1-2`):** `PREREG_AMENDMENT_V1_1.md:28-29` originally quoted the `{sc['r1_vs_r2_v1_baseline_provenance']['r1_pre_fix_baseline_utc']}` R1 pre-fix baseline (`N_CAL=192` / R1 Tier-2a split: T1 2b `A8={sc['r1_vs_r2_v1_baseline_provenance']['r1_values']['t1_2b_a8_target_gain']:.4f} < A4={sc['r1_vs_r2_v1_baseline_provenance']['r1_values']['t1_2b_a4_target_gain']:.4f}`, 3b `{sc['r1_vs_r2_v1_baseline_provenance']['r1_values']['t1_3b_a8_target_gain']:.4f} < {sc['r1_vs_r2_v1_baseline_provenance']['r1_values']['t1_3b_a4_target_gain']:.4f}`, T2a 2b `+{sc['r1_vs_r2_v1_baseline_provenance']['r1_values']['t2a_2b_a8_target_gain']:.4f} < +{sc['r1_vs_r2_v1_baseline_provenance']['r1_values']['t2a_2b_a4_target_gain']:.4f}`, `A4 PPL={sc['r1_vs_r2_v1_baseline_provenance']['r1_values']['t2a_2b_a4_ppl']:.3f}`, `A8={sc['r1_vs_r2_v1_baseline_provenance']['r1_values']['t2a_2b_a8_ppl']:.3f}`); current R2 post-`P1-7`/`P1-10` artifacts report T1 2b `A8={sc['r1_vs_r2_v1_baseline_provenance']['r2_values']['t1_2b_a8_target_gain']:.4f} < A4={sc['r1_vs_r2_v1_baseline_provenance']['r2_values']['t1_2b_a4_target_gain']:.4f}`, 3b `{sc['r1_vs_r2_v1_baseline_provenance']['r2_values']['t1_3b_a8_target_gain']:.4f} < {sc['r1_vs_r2_v1_baseline_provenance']['r2_values']['t1_3b_a4_target_gain']:.4f}`, T2a 2b `+{sc['r1_vs_r2_v1_baseline_provenance']['r2_values']['t2a_2b_a8_target_gain']:.4f} < +{sc['r1_vs_r2_v1_baseline_provenance']['r2_values']['t2a_2b_a4_target_gain']:.4f}`, `A4 PPL={sc['r1_vs_r2_v1_baseline_provenance']['r2_values']['t2a_2b_a4_ppl']:.3f}`, `A8={sc['r1_vs_r2_v1_baseline_provenance']['r2_values']['t2a_2b_a8_ppl']:.3f}`.",
        "",
        "## 3. Tier 0 — Exact-Q Oracle & Pure-Init Lean 4.36.0 Certificate Scope",
        "",
        f"- **Oracle Class:** `exact` (`pcwsc_oracle.py`, AST-verified zero floats / zero `ast.Div` / strict import & dunder bans).",
        f"- **Lean Library (`lean/PCWSCCompositionCert.lean`):** `{lib['theorem_count']}` public theorems including Target-Cannibalization Obstruction & Dual-Gram Joint-Protection theorems (`sha256: {lib['library_sha256']}`).",
        f"- **Emitted Real-Model Certificate (`artifacts/smollm2_360m_cert.lean`):** certifies all `{t2['cert_a8_total_layers'] + t2['cert_a8dual_total_layers']}` compiled layer-bitwidth certificates (`8` `SmolLM2-360M` layers x `2` bitwidths x `2` arms `A8`/`A8_dual`, `{em['theorem_count']}` theorems, `sha256: {em['emitted_lean_sha256']}`).",
        "",
        "## 4. Tier 1 & Tier 2a Key Quantitative Tables",
        "",
        f"- **Tier 1 `2-bit` (`A8={t1['2bit']['effective_bpw_a8_q']}`):** `A4` MSE=`{t1['2bit']['a4_benign_mse']:.4f}` tgt=`{t1['2bit']['a4_target_gain']:.4f}` | `A8` MSE=`{t1['2bit']['a8_benign_mse']:.4f}` tgt=`{t1['2bit']['a8_target_gain']:.4f}` SNR=`+{t1['2bit']['a8_quant_sqnr_db']:.2f} dB` | `A8_dual` MSE=`{t1['2bit']['a8dual_benign_mse']:.4f}` tgt=`{t1['2bit']['a8dual_target_gain']:.4f}` (`cos={t1['2bit']['a8dual_target_cosine']:.4f}`, `t_snr=+{t1['2bit']['a8dual_target_sqnr_db']:.2f} dB`, `q_snr=+{t1['2bit']['a8dual_quant_sqnr_db']:.2f} dB`). `KG-4` vs `A5` at `N_cal=8K`: `p_drift={t1['2bit']['a8_vs_a5_drift_p']:.4f}`, `p_snr={t1['2bit']['a8_vs_a5_snr_p']:.4f}` (3b: `{t1['3bit']['a8_vs_a5_drift_p']:.4f}`, `{t1['3bit']['a8_vs_a5_snr_p']:.4f}`); `Had.16.3` retains `0`-extra-bit & `O(d log d)` addition-only hardware advantage over `A5`.",
        f"- **Tier 2a `SmolLM2-360M` Anchor (`A0`):** `PPL={t2['a0_benign_ppl']:.3f}`, `PR={t2['a0_rep_pr']:.2f} -> {t2['a0_rep_pr_whitened']:.2f}`, `Margin@10={t2['a0_rep_margin10']:+.3f} -> {t2['a0_rep_margin10_whitened']:+.3f}`; FP32 `A3 PPL={t2['a3_benign_ppl']:.3f}`, `tgt={t2['a3_target_gain_vs_a0']:+.4f}`.",
        f"- **Tier 2a `2-bit` (`{t2['2bit']['effective_bpw_a8']:.5f} bpw`):** `A2_rtn PPL={t2['2bit']['a2_rtn_ppl']:.3f}`, `A2_feistel PPL={t2['2bit']['a2_feistel_ppl']:.3f}`, `A4 PPL={t2['2bit']['a4_ppl']:.3f}` (`KL={t2['2bit']['a4_kl']:.4f}`, `tgt={t2['2bit']['a4_target_gain_vs_a0']:+.4f}`), `A4_feistel PPL={t2['2bit']['a4_feistel_ppl']:.3f}`, `A7 PPL={t2['2bit']['a7_ppl']:.3f}` (`KL={t2['2bit']['a7_kl']:.4f}`), `A8 PPL={t2['2bit']['a8_ppl']:.3f}` (`KL={t2['2bit']['a8_kl']:.4f}`, `MSE={t2['2bit']['a8_mse']:.2f}`, `tgt={t2['2bit']['a8_target_gain_vs_a0']:+.4f}`), `A8_dual PPL={t2['2bit']['a8dual_ppl']:.3f}` (`KL={t2['2bit']['a8dual_kl']:.4f}`, `MSE={t2['2bit']['a8dual_mse']:.2f}`, `tgt={t2['2bit']['a8dual_target_gain_vs_a0']:+.4f}`).",
        f"- **Tier 2a `3-bit` (`{t2['3bit']['effective_bpw_a8']:.5f} bpw`):** `A2_rtn PPL={t2['3bit']['a2_rtn_ppl']:.3f}`, `A2_feistel PPL={t2['3bit']['a2_feistel_ppl']:.3f}`, `A4 PPL={t2['3bit']['a4_ppl']:.3f}` (`KL={t2['3bit']['a4_kl']:.4f}`, `tgt={t2['3bit']['a4_target_gain_vs_a0']:+.5f}`), `A4_feistel PPL={t2['3bit']['a4_feistel_ppl']:.3f}`, `A7 PPL={t2['3bit']['a7_ppl']:.3f}` (`KL={t2['3bit']['a7_kl']:.4f}`), `A8 PPL={t2['3bit']['a8_ppl']:.3f}` (`KL={t2['3bit']['a8_kl']:.4f}`, `MSE={t2['3bit']['a8_mse']:.2f}`, `tgt={t2['3bit']['a8_target_gain_vs_a0']:+.4f}`), `A8_dual PPL={t2['3bit']['a8dual_ppl']:.3f}` (`KL={t2['3bit']['a8dual_kl']:.4f}`, `MSE={t2['3bit']['a8dual_mse']:.2f}`, `tgt={t2['3bit']['a8dual_target_gain_vs_a0']:+.4f}`).",
        "",
        "## 5. R5 Adversarial Mutants & Hygiene",
        "",
        f"- **R5 Planted-Fault Mutants Killed:** `{v['hygiene_and_r5']['r5_mutants_killed']}/{v['hygiene_and_r5']['r5_mutants_total']}` (covering `KG-1..KG-6` + all closed P0/P1 regressions).",
        f"- **Hygiene:** `bare_asserts={v['hygiene_and_r5']['bare_assert_count']}`, `oracle_zero_floats={v['hygiene_and_r5']['oracle_zero_floats_ast_ok']}`, `py_allowlist_ok={v['hygiene_and_r5']['py_allowlist_ok']}`, `stdlib_origin_ok={v['hygiene_and_r5']['stdlib_origin_verified']}`, `module_lock_ok={v['hygiene_and_r5']['module_provenance_locked']}`, `pycache={v['hygiene_and_r5']['pycache_count']}`, `dot_lake={v['hygiene_and_r5']['dot_lake_count']}`, `elf={v['hygiene_and_r5']['elf_count']}`, `rss_ok={sc['tier2a_rss_within_limit']}`.",
        "",
    ]
    return "\n".join(lines)


def run_in_script_r5_mutants() -> dict[str, Any]:
    """Run domain-valid R5 planted-fault mutants proving every KG-1..KG-6 & P0/P1 verifier gate fails closed."""
    if __name__ == "__main__" and "pcwsc_verify" not in sys.modules:
        sys.modules["pcwsc_verify"] = sys.modules["__main__"]
    _verify_stdlib_module_origins(STUDY_DIR)
    _load_verified_study_module("pcwsc_compiler", STUDY_DIR, missing_code="MODULE_MISSING")
    test_mod, _ = _load_verified_study_module("test_pcwsc", STUDY_DIR, missing_code="TEST_SUITE_MISSING")
    run_fn = getattr(test_mod, "run_r5_mutant_suite", None)
    require_ok(
        callable(run_fn) and getattr(run_fn, "__module__", None) == "test_pcwsc",
        "MODULE_IMPORT_MISMATCH",
        "run_r5_mutant_suite binding drifted from verified test_pcwsc",
    )
    out = run_fn()
    _verify_loaded_study_module("pcwsc_compiler", STUDY_DIR, missing_code="MODULE_MISSING")
    _verify_loaded_study_module("test_pcwsc", STUDY_DIR, missing_code="TEST_SUITE_MISSING")
    _verify_stdlib_module_origins(STUDY_DIR)
    return out


def verify_emitted_cert_matches_manifest(manifest_path: pathlib.Path, emitted_lean_path: pathlib.Path) -> bool:
    """Re-emit Lean cert from manifest into tempdir and verify exact byte-for-byte parity (blocks cert tampering!)."""
    _verify_loaded_study_module("pcwsc_cert_emitter", STUDY_DIR, missing_code="CERT_EMITTER_MISSING")
    require_ok(
        emit_lean_cert_from_manifest is sys.modules["pcwsc_cert_emitter"].emit_lean_cert_from_manifest,
        "MODULE_IMPORT_MISMATCH",
        "emit_lean_cert_from_manifest binding drifted from verified pcwsc_cert_emitter",
    )
    _ = _read_regular_file_nofollow(manifest_path, err_code="FILE_MISSING")
    emitted_raw = _read_regular_file_nofollow(emitted_lean_path, err_code="LEAN_MISSING")
    with tempfile.TemporaryDirectory(prefix="pcwsc_reemit_") as tmp:
        tmp_dir = pathlib.Path(tmp)
        re_path = tmp_dir / "reemitted.lean"
        emit_lean_cert_from_manifest(manifest_path, re_path)
        re_raw = _read_regular_file_nofollow(re_path, err_code="LEAN_MISSING", base_dir=tmp_dir)
        require_ok(
            re_raw == emitted_raw,
            "EMITTED_CERT_MANIFEST_PARITY_FAIL",
            "artifacts/smollm2_360m_cert.lean does not match deterministic re-emission from manifest!",
        )
    return True


def build_or_check(run_live_lean: bool, check_only: bool) -> dict[str, Any]:
    _verify_stdlib_module_origins(STUDY_DIR)
    hygiene = audit_python_hygiene_and_oracle_ast(STUDY_DIR)
    oracle_prov = _verify_loaded_study_module("pcwsc_oracle", STUDY_DIR, missing_code="ORACLE_MISSING")
    emitter_prov = _verify_loaded_study_module("pcwsc_cert_emitter", STUDY_DIR, missing_code="CERT_EMITTER_MISSING")

    prereg, prereg_sha = strict_load_json_file(PREREG_PATH)
    require_ok(
        prereg_sha == EXPECTED_PREREG_STUDY_SHA256,
        "PREREG_TAMPERED",
        f"Locked prereg_pcwsc_v1.json SHA changed: {prereg_sha}",
    )
    amendment, amendment_sha = strict_load_json_file(AMENDMENT_V1_1_PATH)
    tier1_env, tier1_sha = strict_load_json_file(TIER1_RESULTS_PATH)
    tier2a_env, tier2a_sha = strict_load_json_file(TIER2A_RESULTS_PATH)
    manifest_env, manifest_sha = strict_load_json_file(MANIFEST_PATH)

    tier0 = run_tier0_exact_oracle()
    r5_info = run_in_script_r5_mutants()
    compiler_prov = _verify_loaded_study_module("pcwsc_compiler", STUDY_DIR, missing_code="MODULE_MISSING")
    test_prov = _verify_loaded_study_module("test_pcwsc", STUDY_DIR, missing_code="TEST_SUITE_MISSING")
    emitter_prov = _verify_loaded_study_module("pcwsc_cert_emitter", STUDY_DIR, missing_code="CERT_EMITTER_MISSING")
    _verify_stdlib_module_origins(STUDY_DIR)

    provenance_checks = {
        "pcwsc_oracle.py": oracle_prov,
        "pcwsc_cert_emitter.py": emitter_prov,
        "pcwsc_compiler.py": compiler_prov,
        "test_pcwsc.py": test_prov,
    }
    module_provenance_locked = bool(
        set(provenance_checks.keys()) == set(EXPECTED_STUDY_MODULE_SHA256.keys())
        and all(
            provenance_checks[fname]["sha256"] == EXPECTED_STUDY_MODULE_SHA256[fname]
            and provenance_checks[fname]["inode_match"] is True
            and provenance_checks[fname]["callable_provenance_ok"] is True
            for fname in EXPECTED_STUDY_MODULE_SHA256
        )
    )
    require_ok(
        module_provenance_locked is True,
        "MODULE_IMPORT_MISMATCH",
        "Core study module provenance verification failed",
    )
    hygiene["module_provenance_locked"] = module_provenance_locked
    hygiene["verified_module_sha256s"] = {
        fname: provenance_checks[fname]["sha256"]
        for fname in sorted(provenance_checks.keys())
    }

    # Always check exact byte-for-byte manifest-to-Lean parity (even in static mode!)
    manifest_parity_ok = verify_emitted_cert_matches_manifest(MANIFEST_PATH, EMITTED_CERT_PATH)

    if run_live_lean:
        _verify_loaded_study_module("pcwsc_cert_emitter", STUDY_DIR, missing_code="CERT_EMITTER_MISSING")
        require_ok(
            verify_standalone_lean_cert is sys.modules["pcwsc_cert_emitter"].verify_standalone_lean_cert,
            "MODULE_IMPORT_MISMATCH",
            "verify_standalone_lean_cert binding drifted from verified pcwsc_cert_emitter",
        )
        lean_info = verify_lean_library_live(LEAN_DIR)
        em_static = audit_lean_source_static(EMITTED_CERT_PATH)
        em_live = verify_standalone_lean_cert(EMITTED_CERT_PATH, expected_theorems=em_static["theorems"])
        emitted_info = {
            "emitted_lean_sha256": em_static["sha256"],
            "theorem_count": em_static["theorem_count"],
            "manifest_to_lean_exact_byte_parity": manifest_parity_ok,
            **em_live,
        }
    else:
        lib_st = audit_lean_source_static(LEAN_LIB_FILE)
        ver_st = audit_lean_source_static(LEAN_VERIFY_FILE, allow_imports=("PCWSCCompositionCert",))
        em_st = audit_lean_source_static(EMITTED_CERT_PATH)
        lean_info = {
            "library_sha256": lib_st["sha256"],
            "verify_axioms_sha256": ver_st["sha256"],
            "theorem_count": lib_st["theorem_count"],
            "all_literal_empty_axioms": "STATIC_UNCHECKED",
        }
        emitted_info = {
            "emitted_lean_sha256": em_st["sha256"],
            "theorem_count": em_st["theorem_count"],
            "manifest_to_lean_exact_byte_parity": manifest_parity_ok,
            "all_literal_empty_axioms": "STATIC_UNCHECKED",
        }

    rederived = evaluate_verdict_from_artifacts(
        prereg=prereg,
        prereg_sha=prereg_sha,
        amendment=amendment,
        amendment_sha=amendment_sha,
        tier0=tier0,
        tier1_env=tier1_env,
        tier1_sha=tier1_sha,
        tier2a_env=tier2a_env,
        tier2a_sha=tier2a_sha,
        manifest_env=manifest_env,
        manifest_sha=manifest_sha,
        lean_info=lean_info,
        emitted_info=emitted_info,
        hygiene_info=hygiene,
        r5_info=r5_info,
        run_live_lean=run_live_lean,
    )
    rendered_report = render_stage1_report(rederived)

    if check_only:
        disk_verdict, disk_verdict_sha = strict_load_json_file(VERDICT_PATH)
        require_ok(_strict_json_eq(rederived, disk_verdict),
                   "VERDICT_PARITY_FAIL", "Re-derived verdict differs from STAGE1_VERDICT.json")
        verdict_raw = _read_regular_file_nofollow(VERDICT_PATH, err_code="FILE_MISSING", base_dir=STUDY_DIR)
        require_ok(
            canonical_json_bytes(rederived) == verdict_raw and sha256_hex(verdict_raw) == disk_verdict_sha,
            "VERDICT_BYTES_FAIL", "STAGE1_VERDICT.json is not canonical JSON bytes",
        )
        report_raw = _read_regular_file_nofollow(REPORT_PATH, err_code="REPORT_MISSING", base_dir=STUDY_DIR)
        require_ok(b"\r" not in report_raw, "REPORT_CRLF", "CR byte in STAGE1_REPORT.md")
        try:
            disk_report = report_raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise PCWSCOracleError("REPORT_DECODE_ERR", f"Invalid UTF-8 in STAGE1_REPORT.md: {exc}") from exc
        require_ok(disk_report == rendered_report,
                   "REPORT_PARITY_FAIL", "STAGE1_REPORT.md does not match render_stage1_report(rederived)")
    else:
        require_ok(run_live_lean, "STATIC_EMIT_FORBIDDEN", "Refusing to overwrite STAGE1_VERDICT.json in --static-lean mode")
        _write_regular_file_atomic(VERDICT_PATH, canonical_json_bytes(rederived), base_dir=STUDY_DIR)
        _write_regular_file_atomic(REPORT_PATH, rendered_report.encode("utf-8"), base_dir=STUDY_DIR)

    return rederived


def main() -> int:
    parser = argparse.ArgumentParser(description="PC-WSC v1/v1.1 Master Verifier & Report Renderer")
    mode_grp = parser.add_mutually_exclusive_group(required=True)
    mode_grp.add_argument("--emit", action="store_true", help="Emit STAGE1_VERDICT.json and STAGE1_REPORT.md")
    mode_grp.add_argument("--check", action="store_true", help="Re-derive and verify exact disk parity")
    parser.add_argument("--static-lean", action="store_true", help="Skip live Lean/leanchecker (static mode only)")
    args = parser.parse_args()

    out = build_or_check(run_live_lean=not args.static_lean, check_only=args.check)
    sys.stdout.buffer.write(canonical_json_bytes({
        "mode": "check" if args.check else "emit",
        "axiom_verification_mode": out["verdict"]["axiom_verification_mode"],
        "overall_verdict": out["verdict"]["overall_verdict"],
        "payload_sha256": out["payload_sha256"],
        "hypotheses_verdicts": out["verdict"]["hypotheses_verdicts"],
        "kill_gates": out["verdict"]["kill_gates"],
    }))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
