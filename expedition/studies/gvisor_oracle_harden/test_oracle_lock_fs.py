#!/usr/bin/env python3
"""R5 adversarial & gVisor-bypass-simulation test suite for oracle_lock_fs.py.

Pure Python 3 stdlib, zero bare asserts, zero float literals.
"""
from __future__ import annotations

import errno
import json
import os
from pathlib import Path
import stat
import sys
import tempfile
import threading
import unittest
from unittest import mock

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import oracle_lock_fs as olf  # noqa: E402


class _EvilPath(type(Path())):
    """Concrete Path subclass that must be refused by type validation."""


class _FakeStat:
    """Mutable stat-like wrapper for simulating gVisor/TOCTOU drift."""

    def __init__(
        self,
        base: os.stat_result,
        *,
        st_mode: int | None = None,
        st_dev: int | None = None,
        st_ino: int | None = None,
        st_nlink: int | None = None,
    ) -> None:
        self.st_mode = base.st_mode if st_mode is None else st_mode
        self.st_dev = base.st_dev if st_dev is None else st_dev
        self.st_ino = base.st_ino if st_ino is None else st_ino
        self.st_nlink = base.st_nlink if st_nlink is None else st_nlink


def _naive_nofollow_dir_open(dir_path: Path) -> int:
    """Vulnerable bare O_DIRECTORY|O_NOFOLLOW walk (used to prove simulated gVisor bypasses it)."""
    cur_fd = os.open("/", os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    try:
        for seg in dir_path.parts[1:]:
            nxt = os.open(seg, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC, dir_fd=cur_fd)
            os.close(cur_fd)
            cur_fd = nxt
        return cur_fd
    except BaseException:
        os.close(cur_fd)
        raise


class TestOracleLockFSHardening(unittest.TestCase):
    def _expect_err(self, code: str, fn: object, *args: object, **kwargs: object) -> None:
        self.assertTrue(callable(fn))
        try:
            fn(*args, **kwargs)  # type: ignore[operator]
        except olf.OracleLockFSError as exc:
            self.assertEqual(exc.code, code, f"expected {code}, got {exc.code}: {exc.message}")
            return
        self.fail(f"expected OracleLockFSError({code}), but call succeeded")

    def test_01_positive_controls_and_containment(self) -> None:
        with tempfile.TemporaryDirectory(prefix="olf_pos_") as td:
            root = Path(os.path.realpath(td))
            target_abs = root / "sub" / "nested" / "note.txt"
            olf.atomic_write_utf8_hardened(
                target_abs,
                "alpha\nbeta\n",
                root=root,
                create_parents=True,
            )
            self.assertEqual(olf.read_regular_utf8_hardened(target_abs, root=root), "alpha\nbeta\n")
            self.assertEqual(olf.read_regular_utf8_hardened("sub/nested/note.txt", root=root), "alpha\nbeta\n")
            self.assertEqual(olf.read_regular_utf8_hardened(str(target_abs)), "alpha\nbeta\n")

            # Overwrite existing regular file + exact max_bytes boundary (len == limit passes, limit - 1 fails)
            olf.atomic_write_bytes_hardened(target_abs, b"12345", root=root, mode=0o600)
            self.assertEqual(olf.read_regular_bytes_hardened(target_abs, max_bytes=5, root=root), b"12345")
            self._expect_err("FILE_TOO_LARGE", olf.read_regular_bytes_hardened, target_abs, max_bytes=4, root=root)
            self.assertEqual(stat.S_IMODE(os.stat(target_abs).st_mode), 0o600)

            # mode=0 minimum accepted, max_bytes=1 minimum accepted
            zero_mode_f = root / "zero_mode.txt"
            olf.atomic_write_bytes_hardened(zero_mode_f, b"z", root=root, mode=0)
            os.chmod(zero_mode_f, 0o600)
            self.assertEqual(olf.read_regular_bytes_hardened(zero_mode_f, max_bytes=1, root=root), b"z")

            # Direct open_dir_chain_hardened + open_regular_file_hardened + root-equality guard
            dfd = olf.open_dir_chain_hardened("sub/nested", root=root)
            os.close(dfd)
            dfd2 = olf.open_dir_chain_hardened(root / "created_dir", root=root, create_missing=True)
            os.close(dfd2)
            # Re-open existing dir with create_missing=True hits FileExistsError branch cleanly
            dfd3 = olf.open_dir_chain_hardened(root / "created_dir", root=root, create_missing=True)
            os.close(dfd3)
            rfd, st_r = olf.open_regular_file_hardened(target_abs, root=root)
            os.close(rfd)
            self.assertTrue(stat.S_ISREG(st_r.st_mode))
            self._expect_err("NOT_REGULAR_FILE", olf.open_parent_dir_hardened, root, root=root)
            self._expect_err("NOT_REGULAR_FILE", olf.open_parent_dir_hardened, Path("/"))

            # verify_no_symlink_ancestors permits clean existing/non-existing paths and "/"
            olf.verify_no_symlink_ancestors(Path("/"))
            olf.verify_no_symlink_ancestors(target_abs, root=root)
            olf.verify_no_symlink_ancestors(root / "future_dir" / "future.txt", root=root)
            olf.verify_no_symlink_ancestors(root / "missing.txt", root=root)

    def test_02_real_symlinks_chained_dangling_and_containment_escapes(self) -> None:
        with tempfile.TemporaryDirectory(prefix="olf_sym_") as td:
            base = Path(os.path.realpath(td))
            root = base / "ws"
            outside = base / "outside"
            root_evil = base / "ws_evil"
            root.mkdir()
            outside.mkdir()
            root_evil.mkdir()
            secret = outside / "secret.txt"
            secret.write_text("SECRET\n", encoding="utf-8")
            evil_f = root_evil / "x.txt"
            evil_f.write_text("EVIL\n", encoding="utf-8")

            real_dir = root / "real_dir"
            real_dir.mkdir()
            reg_file = real_dir / "reg.txt"
            reg_file.write_text("ok\n", encoding="utf-8")

            # Real symlink directory, chained symlink directories, and chained symlink files
            sym_dir = root / "sym_dir"
            sym_dir.symlink_to(real_dir)
            chain_dir_2 = root / "chain_dir_2"
            chain_dir_2.symlink_to(real_dir)
            chain_dir_1 = root / "chain_dir_1"
            chain_dir_1.symlink_to(chain_dir_2)

            sym_leaf = root / "sym_leaf.txt"
            sym_leaf.symlink_to(reg_file)
            chain_leaf_2 = root / "chain_leaf_2.txt"
            chain_leaf_2.symlink_to(reg_file)
            chain_leaf_1 = root / "chain_leaf_1.txt"
            chain_leaf_1.symlink_to(chain_leaf_2)

            # Dangling symlinks inside root (caught by lstat walk) + outside root (caught by realpath containment)
            dangling_dir = root / "dangling_dir"
            dangling_dir.symlink_to(root / "does_not_exist_dir")
            dangling_leaf = root / "dangling_leaf.txt"
            dangling_leaf.symlink_to(root / "does_not_exist_file.txt")
            escape_dangling = root / "escape_dangling"
            escape_dangling.symlink_to(outside / "does_not_exist_dir")

            # Escape symlink inside root pointing outside root
            escape_dir = root / "escape_dir"
            escape_dir.symlink_to(outside)

            for bad_anc in (sym_dir / "reg.txt", chain_dir_1 / "reg.txt", dangling_dir / "x.txt"):
                self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.read_regular_bytes_hardened, bad_anc, root=root)
                self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.atomic_write_bytes_hardened, bad_anc, b"x", root=root)
                self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.verify_no_symlink_ancestors, bad_anc, root=root)
                self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.open_dir_chain_hardened, bad_anc.parent, root=root)

            self._expect_err("PATH_OUTSIDE_ROOT", olf.read_regular_bytes_hardened, escape_dangling / "x.txt", root=root)
            self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.read_regular_bytes_hardened, escape_dangling / "x.txt")

            for bad_leaf in (sym_leaf, chain_leaf_1, dangling_leaf):
                self._expect_err("SYMLINK_FORBIDDEN", olf.read_regular_bytes_hardened, bad_leaf, root=root)
                self._expect_err("SYMLINK_FORBIDDEN", olf.atomic_write_bytes_hardened, bad_leaf, b"x", root=root)
                self._expect_err("SYMLINK_FORBIDDEN", olf.verify_no_symlink_ancestors, bad_leaf, root=root)

            # Symlinked root itself is rejected
            self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.read_regular_bytes_hardened, sym_dir / "reg.txt", root=sym_dir)
            self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.read_regular_bytes_hardened, "reg.txt", root=sym_dir)

            # Containment escape checks (including prefix-collision ws_evil vs ws, escape_dir/secret.txt, and outside link -> inside root)
            outside_link = outside / "link_into_ws.txt"
            outside_link.symlink_to(reg_file)
            self._expect_err("PATH_OUTSIDE_ROOT", olf.verify_realpath_containment, secret, root)
            self._expect_err("PATH_OUTSIDE_ROOT", olf.verify_realpath_containment, evil_f, root)
            self._expect_err("PATH_OUTSIDE_ROOT", olf.verify_realpath_containment, escape_dir / "secret.txt", root)
            self._expect_err("PATH_OUTSIDE_ROOT", olf.verify_realpath_containment, outside_link, root)
            self._expect_err("PATH_OUTSIDE_ROOT", olf.read_regular_bytes_hardened, evil_f, root=root)

            # Containment check handles string vs Path and non-existent target inside root vs outside
            rr, rt = olf.verify_realpath_containment("sub/ok.txt", str(root))
            self.assertEqual(rr, root)
            self.assertEqual(rt, root / "sub" / "ok.txt")

            # Ancestor realpath mismatch fallback when root is None and mocked _walk_dir_segments doesn't catch
            with mock.patch.object(olf.os.path, "realpath", side_effect=lambda x: str(outside) if str(x).endswith("real_dir") else os.path.normpath(x)):
                self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.open_dir_chain_hardened, real_dir)
                self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.open_parent_dir_hardened, real_dir / "reg.txt")

    def test_03_fifo_non_regular_and_hardlinks(self) -> None:
        with tempfile.TemporaryDirectory(prefix="olf_nonreg_") as td:
            root = Path(os.path.realpath(td))
            sub = root / "subdir"
            sub.mkdir()
            reg = sub / "reg.txt"
            reg.write_bytes(b"hello")
            fifo = root / "pipe.fifo"
            os.mkfifo(fifo)

            # Non-blocking FIFO rejection verified with strict timeout guard (never hangs)
            box: dict[str, object] = {}

            def _try_fifo() -> None:
                try:
                    olf.read_regular_bytes_hardened(fifo, root=root)
                except BaseException as exc:  # noqa: BLE001
                    box["exc"] = exc

            th = threading.Thread(target=_try_fifo, daemon=True)
            th.start()
            th.join(timeout=5)
            self.assertFalse(th.is_alive(), "FIFO read hung instead of failing closed")
            self.assertIsInstance(box.get("exc"), olf.OracleLockFSError)
            self.assertEqual(box["exc"].code, "NOT_REGULAR_FILE")  # type: ignore[attr-defined]

            # Writing onto a FIFO or directory, opening a directory as a file, traversing a file as a directory
            # Verify os.open is never invoked on leaf FIFO/hardlink when lstat pre-check rejects!
            orig_open = os.open
            opened_leaves: list[object] = []

            def _spy_leaf_open(p: object, fl: int, mode: int = 0o777, *, dir_fd: int | None = None) -> int:
                opened_leaves.append(p)
                if dir_fd is None:
                    return orig_open(p, fl, mode)  # type: ignore[arg-type]
                return orig_open(p, fl, mode, dir_fd=dir_fd)  # type: ignore[arg-type]

            with mock.patch.object(olf.os, "open", side_effect=_spy_leaf_open):
                self._expect_err("NOT_REGULAR_FILE", olf.open_regular_file_hardened, fifo, root=root)
            self.assertNotIn("pipe.fifo", opened_leaves)
            self._expect_err("NOT_REGULAR_FILE", olf.atomic_write_bytes_hardened, fifo, b"x", root=root)
            self._expect_err("NOT_REGULAR_FILE", olf.open_regular_file_hardened, sub, root=root)
            self._expect_err("NOT_REGULAR_FILE", olf.atomic_write_bytes_hardened, sub, b"x", root=root)
            self._expect_err("NOT_A_DIRECTORY", olf.open_regular_file_hardened, reg / "child.txt", root=root)
            self._expect_err("DIR_NOT_FOUND", olf.open_regular_file_hardened, root / "missing_dir" / "child.txt", root=root)
            self._expect_err("FILE_NOT_FOUND", olf.open_regular_file_hardened, root / "missing.txt", root=root)

            # Hardlink rejection toggle (must reject at lstat before leaf os.open!)
            hard = root / "hard.txt"
            os.link(reg, hard)
            self.assertEqual(olf.read_regular_bytes_hardened(hard, root=root, reject_hardlinks=False), b"hello")
            opened_leaves.clear()
            with mock.patch.object(olf.os, "open", side_effect=_spy_leaf_open):
                self._expect_err("HARDLINK_FORBIDDEN", olf.read_regular_bytes_hardened, hard, root=root, reject_hardlinks=True)
            self.assertNotIn("hard.txt", opened_leaves)
            self._expect_err("HARDLINK_FORBIDDEN", olf.atomic_write_bytes_hardened, hard, b"new", root=root, reject_hardlinks=True)

    def test_04_simulated_gvisor_bypass_caught_by_lstat_and_fstat(self) -> None:
        """Simulate gVisor VFS where O_DIRECTORY|O_NOFOLLOW silently follows directory symlinks."""
        with tempfile.TemporaryDirectory(prefix="olf_gvisor_") as td:
            root = Path(os.path.realpath(td))
            real_dir = root / "real_dir"
            real_dir.mkdir()
            (real_dir / "secret.txt").write_bytes(b"BYPASS_TARGET\n")
            sym_dir = root / "sym_dir"
            sym_dir.symlink_to(real_dir)
            sym_leaf = root / "sym_leaf.txt"
            sym_leaf.symlink_to(real_dir / "secret.txt")

            orig_open = os.open
            orig_lstat = os.lstat
            orig_fstat = os.fstat

            def gvisor_open(path: object, flags: int, mode: int = 0o777, *, dir_fd: int | None = None) -> int:
                # Simulate gVisor ignoring O_NOFOLLOW when opening symlinks!
                stripped = flags & ~getattr(os, "O_NOFOLLOW", 0)
                if dir_fd is None:
                    return orig_open(path, stripped, mode)  # type: ignore[arg-type]
                return orig_open(path, stripped, mode, dir_fd=dir_fd)  # type: ignore[arg-type]

            # 1. Prove naive bare O_DIRECTORY|O_NOFOLLOW walk silently SUCCEEDS (bypasses) under gVisor!
            with mock.patch.object(olf.os, "open", side_effect=gvisor_open):
                # Also patch global os.open for naive helper
                with mock.patch("os.open", side_effect=gvisor_open):
                    leaked_dfd = _naive_nofollow_dir_open(sym_dir)
                    try:
                        self.assertTrue(stat.S_ISDIR(orig_fstat(leaked_dfd).st_mode))
                    finally:
                        os.close(leaked_dfd)

                # 2. Prove oracle_lock_fs STILL blocks 100% via lstat pre-check!
                self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.open_dir_chain_hardened, sym_dir)
                self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.read_regular_bytes_hardened, sym_dir / "secret.txt")
                self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.atomic_write_bytes_hardened, sym_dir / "w.txt", b"x")
                self._expect_err("SYMLINK_FORBIDDEN", olf.read_regular_bytes_hardened, sym_leaf)

            # 3. Simulate TOCTOU race + gVisor: lstat returns stale real_dir stat while os.open follows sym_dir!
            #    Prove fstat post-check (st_dev, st_ino) STILL blocks 100%!
            stale_dir_st = orig_lstat(real_dir)
            fake_sym_lstat_ino = _FakeStat(stale_dir_st, st_ino=stale_dir_st.st_ino + 99999)
            fake_sym_lstat_dev = _FakeStat(stale_dir_st, st_dev=stale_dir_st.st_dev + 1)

            def raced_lstat_dir_ino(path: object, *, dir_fd: int | None = None) -> object:
                if path == "sym_dir":
                    return fake_sym_lstat_ino
                return orig_lstat(path, dir_fd=dir_fd)  # type: ignore[arg-type]

            def raced_lstat_dir_dev(path: object, *, dir_fd: int | None = None) -> object:
                if path == "sym_dir":
                    return fake_sym_lstat_dev
                return orig_lstat(path, dir_fd=dir_fd)  # type: ignore[arg-type]

            with mock.patch.object(olf.os, "open", side_effect=gvisor_open):
                with mock.patch.object(olf.os, "lstat", side_effect=raced_lstat_dir_ino):
                    self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.open_dir_chain_hardened, sym_dir)
                with mock.patch.object(olf.os, "lstat", side_effect=raced_lstat_dir_dev):
                    self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.open_dir_chain_hardened, sym_dir)
                # Direct _step_dir_fd check (isolated from realpath wrapper) kills fstat dev/ino mutant
                p_dfd = orig_open(root, os.O_RDONLY | os.O_DIRECTORY)
                try:
                    with mock.patch.object(olf.os, "lstat", side_effect=raced_lstat_dir_ino):
                        self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf._step_dir_fd, p_dfd, "sym_dir")
                    with mock.patch.object(olf.os, "lstat", side_effect=raced_lstat_dir_dev):
                        self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf._step_dir_fd, p_dfd, "sym_dir")
                finally:
                    os.close(p_dfd)

                # fstat returning S_ISLNK or non-dir on directory open
                with mock.patch.object(olf.os, "fstat", side_effect=lambda fd: _FakeStat(orig_fstat(fd), st_mode=stat.S_IFLNK | 0o777)):
                    self._expect_err("ANCESTOR_IDENTITY_MISMATCH", olf.open_dir_chain_hardened, real_dir)
                # Step dir fstat returning S_ISLNK / non-dir (allow anchor to pass first)
                fstat_seq = [0]

                def step_bad_fstat(fd: int) -> object:
                    fstat_seq[0] += 1
                    st = orig_fstat(fd)
                    if fstat_seq[0] >= 2:
                        return _FakeStat(st, st_mode=stat.S_IFREG | 0o644)
                    return st

                with mock.patch.object(olf.os, "fstat", side_effect=step_bad_fstat):
                    self._expect_err("NOT_A_DIRECTORY", olf.open_dir_chain_hardened, real_dir)

                fstat_lnk_seq = [0]

                def step_lnk_fstat(fd: int) -> object:
                    fstat_lnk_seq[0] += 1
                    st = orig_fstat(fd)
                    if fstat_lnk_seq[0] >= 2:
                        return _FakeStat(st, st_mode=stat.S_IFLNK | 0o777)
                    return st

                with mock.patch.object(olf.os, "fstat", side_effect=step_lnk_fstat):
                    self._expect_err("NOT_A_DIRECTORY", olf.open_dir_chain_hardened, real_dir)

            # 4. Simulated TOCTOU + gVisor on leaf file open and read
            reg_file = real_dir / "secret.txt"
            stale_reg = orig_lstat(reg_file)

            def raced_lstat_leaf_ino(path: object, *, dir_fd: int | None = None) -> object:
                if path == "sym_leaf.txt":
                    return _FakeStat(stale_reg, st_ino=stale_reg.st_ino + 777)
                return orig_lstat(path, dir_fd=dir_fd)  # type: ignore[arg-type]

            def raced_lstat_leaf_dev(path: object, *, dir_fd: int | None = None) -> object:
                if path == "sym_leaf.txt":
                    return _FakeStat(stale_reg, st_dev=stale_reg.st_dev + 1)
                return orig_lstat(path, dir_fd=dir_fd)  # type: ignore[arg-type]

            with mock.patch.object(olf.os, "open", side_effect=gvisor_open):
                with mock.patch.object(olf.os, "lstat", side_effect=raced_lstat_leaf_ino):
                    self._expect_err("SYMLINK_FORBIDDEN", olf.read_regular_bytes_hardened, sym_leaf)
                with mock.patch.object(olf.os, "lstat", side_effect=raced_lstat_leaf_dev):
                    self._expect_err("SYMLINK_FORBIDDEN", olf.read_regular_bytes_hardened, sym_leaf)

            # Leaf fstat S_ISLNK / non-reg / hardlink / post-read drift
            def _leaf_fstat_mode(mode: int) -> None:
                calls = [0]
                target_calls = len(reg_file.parts)

                def _fs(fd: int) -> object:
                    calls[0] += 1
                    st = orig_fstat(fd)
                    if calls[0] >= target_calls:
                        return _FakeStat(st, st_mode=mode)
                    return st

                with mock.patch.object(olf.os, "fstat", side_effect=_fs):
                    self._expect_err("NOT_REGULAR_FILE", olf.open_regular_file_hardened, reg_file)

            _leaf_fstat_mode(stat.S_IFLNK | 0o777)
            _leaf_fstat_mode(stat.S_IFIFO | 0o600)

            # Leaf fstat hardlink drift
            hl_calls = [0]
            target_calls = len(reg_file.parts)

            def _fs_nlink(fd: int) -> object:
                hl_calls[0] += 1
                st = orig_fstat(fd)
                if hl_calls[0] >= target_calls:
                    return _FakeStat(st, st_nlink=2)
                return st

            with mock.patch.object(olf.os, "fstat", side_effect=_fs_nlink):
                self._expect_err("HARDLINK_FORBIDDEN", olf.open_regular_file_hardened, reg_file, reject_hardlinks=True)

            # Post-read fstat identity drift (st_ino, st_dev, S_ISLNK, not S_ISREG)
            for drift_kw in (
                {"st_ino": stale_reg.st_ino + 1},
                {"st_dev": stale_reg.st_dev + 1},
                {"st_mode": stat.S_IFLNK | 0o777},
                {"st_mode": stat.S_IFDIR | 0o755},
            ):
                rcalls = [0]

                def _fs_drift(fd: int, kw: dict[str, int] = drift_kw) -> object:
                    rcalls[0] += 1
                    st = orig_fstat(fd)
                    if rcalls[0] > target_calls:
                        return _FakeStat(st, **kw)
                    return st

                with mock.patch.object(olf.os, "fstat", side_effect=_fs_drift):
                    self._expect_err("FILE_IDENTITY_DRIFT", olf.read_regular_bytes_hardened, reg_file)

    def test_05_validation_pwd_io_error_and_atomic_write_edge_cases(self) -> None:
        with tempfile.TemporaryDirectory(prefix="olf_edge_") as td:
            root = Path(os.path.realpath(td))
            real_dir = root / "real_dir"
            real_dir.mkdir()
            sym_dir = root / "sym_dir"
            sym_dir.symlink_to(real_dir)
            reg = real_dir / "reg.txt"
            reg.write_bytes(b"abc\n")

            # Type, NUL, surrogate, empty, and '..' validation
            self._expect_err("INVALID_PATH_TYPE", olf.validate_path_input, _EvilPath(reg))
            self._expect_err("INVALID_PATH_TYPE", olf.validate_path_input, 123)
            self._expect_err("EMPTY_PATH", olf.validate_path_input, "")
            self._expect_err("INVALID_PATH_NUL", olf.validate_path_input, "bad\x00name")
            self._expect_err("INVALID_UNICODE_PATH", olf.validate_path_input, "bad_" + chr(0xDC80))
            self._expect_err("DOTDOT_FORBIDDEN", olf.validate_path_input, "a/../b")
            self._expect_err("INVALID_INT", olf.read_regular_bytes_hardened, reg, max_bytes=True)
            self._expect_err("INT_TOO_SMALL", olf.read_regular_bytes_hardened, reg, max_bytes=0)
            self._expect_err("INVALID_INT", olf.atomic_write_bytes_hardened, reg, b"x", mode=True)
            self._expect_err("INT_TOO_SMALL", olf.atomic_write_bytes_hardened, reg, b"x", mode=-1)
            self._expect_err("INVALID_PAYLOAD_BYTES", olf.atomic_write_bytes_hardened, reg, "not_bytes")
            self._expect_err("INVALID_TEXT_TYPE", olf.atomic_write_utf8_hardened, reg, b"not_str")
            self._expect_err("CRLF_FORBIDDEN", olf.atomic_write_utf8_hardened, reg, "a\r\nb\n")
            self._expect_err("INVALID_UNICODE_TEXT", olf.atomic_write_utf8_hardened, reg, "bad" + chr(0xD800))

            # reject_crlf=False allows CR on write and read; invalid UTF-8 bytes fail cleanly
            crlf_f = root / "crlf.txt"
            olf.atomic_write_utf8_hardened(crlf_f, "a\r\n", root=root, reject_crlf=False)
            self.assertEqual(olf.read_regular_utf8_hardened(crlf_f, root=root, reject_crlf=False), "a\r\n")
            self._expect_err("CRLF_FORBIDDEN", olf.read_regular_utf8_hardened, crlf_f, root=root, reject_crlf=True)
            bad_utf8 = root / "bad_utf8.bin"
            bad_utf8.write_bytes(b"\xff\xfe")
            self._expect_err("INVALID_UTF8", olf.read_regular_utf8_hardened, bad_utf8, root=root)

            # Relative paths and $PWD symlink checks
            orig_cwd = os.getcwd()
            try:
                os.chdir(real_dir)
                with mock.patch.dict(os.environ, {"PWD": str(sym_dir)}):
                    self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.read_regular_bytes_hardened, Path("reg.txt"))
                    self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf.verify_no_symlink_ancestors, Path("reg.txt"))
                with mock.patch.dict(os.environ, {"PWD": str(root / "nonexistent_pwd")}):
                    self.assertEqual(olf.read_regular_bytes_hardened(Path("reg.txt")), b"abc\n")
                with mock.patch.dict(os.environ, {"PWD": "/tmp/" + chr(0xDC80)}):
                    self._expect_err("INVALID_UNICODE_PATH", olf.read_regular_bytes_hardened, Path("reg.txt"))
                with mock.patch.dict(os.environ, {"PWD": "rel_pwd"}):
                    self.assertEqual(olf.read_regular_bytes_hardened(Path("reg.txt")), b"abc\n")
            finally:
                os.chdir(orig_cwd)

            # Anchor lstat/open/fstat and step open/lstat error branches
            orig_lstat = os.lstat
            orig_open = os.open
            orig_fstat = os.fstat
            with mock.patch.object(olf.os, "lstat", side_effect=OSError(errno.EIO, "anchor lstat eio")):
                self._expect_err("DIR_OPEN_ERROR", olf._open_anchor_dir_fd, "/")
            with mock.patch.object(olf.os, "lstat", return_value=_FakeStat(orig_lstat("/"), st_mode=stat.S_IFLNK | 0o777)):
                self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf._open_anchor_dir_fd, "/")
            with mock.patch.object(olf.os, "lstat", return_value=_FakeStat(orig_lstat("/"), st_mode=stat.S_IFREG | 0o644)):
                self._expect_err("NOT_A_DIRECTORY", olf._open_anchor_dir_fd, "/")
            with mock.patch.object(olf.os, "open", side_effect=OSError(errno.EACCES, "anchor open eacces")):
                self._expect_err("DIR_OPEN_ERROR", olf._open_anchor_dir_fd, "/")
            with mock.patch.object(olf.os, "fstat", side_effect=lambda fd: _FakeStat(orig_fstat(fd), st_mode=stat.S_IFREG | 0o644)):
                self._expect_err("ANCESTOR_IDENTITY_MISMATCH", olf._open_anchor_dir_fd, "/")
            with mock.patch.object(olf.os, "fstat", side_effect=lambda fd: _FakeStat(orig_fstat(fd), st_dev=orig_fstat(fd).st_dev + 1)):
                self._expect_err("ANCESTOR_IDENTITY_MISMATCH", olf._open_anchor_dir_fd, "/")
            with mock.patch.object(olf.os, "fstat", side_effect=lambda fd: _FakeStat(orig_fstat(fd), st_ino=orig_fstat(fd).st_ino + 1)):
                self._expect_err("ANCESTOR_IDENTITY_MISMATCH", olf._open_anchor_dir_fd, "/")

            # Step-level ELOOP, EIO, and lstat EIO
            dfd = orig_open(real_dir, os.O_RDONLY | os.O_DIRECTORY)
            try:
                with mock.patch.object(olf.os, "lstat", side_effect=OSError(errno.EIO, "step lstat eio")):
                    self._expect_err("DIR_OPEN_ERROR", olf._step_dir_fd, dfd, "x")
                with mock.patch.object(olf.os, "open", side_effect=OSError(errno.ELOOP, "eloop")):
                    self._expect_err("SYMLINK_ANCESTOR_FORBIDDEN", olf._step_dir_fd, dfd, "reg.txt" if False else ".")
                with mock.patch.object(olf.os, "open", side_effect=OSError(errno.ENOENT, "enoent")):
                    self._expect_err("DIR_NOT_FOUND", olf._step_dir_fd, dfd, ".")
                with mock.patch.object(olf.os, "open", side_effect=OSError(errno.EIO, "eio")):
                    self._expect_err("DIR_OPEN_ERROR", olf._step_dir_fd, dfd, ".")
            finally:
                os.close(dfd)

            # Leaf open/lstat/read error branches + atomic write retry/exhausted/short-write/chmod
            with mock.patch.object(olf.os, "lstat", side_effect=lambda p, dir_fd=None: (_ for _ in ()).throw(OSError(errno.EIO, "leaf eio")) if p == "reg.txt" else orig_lstat(p, dir_fd=dir_fd)):
                self._expect_err("FILE_READ_ERROR", olf.open_regular_file_hardened, reg)
                self._expect_err("FILE_WRITE_ERROR", olf.atomic_write_bytes_hardened, reg, b"x")

            def _leaf_open_err(err_no: int, code: str) -> None:
                def _op(p: object, fl: int, mode: int = 0o777, *, dir_fd: int | None = None) -> int:
                    if p == "reg.txt":
                        raise OSError(err_no, "sim leaf open err")
                    if dir_fd is None:
                        return orig_open(p, fl, mode)  # type: ignore[arg-type]
                    return orig_open(p, fl, mode, dir_fd=dir_fd)  # type: ignore[arg-type]

                with mock.patch.object(olf.os, "open", side_effect=_op):
                    self._expect_err(code, olf.open_regular_file_hardened, reg)

            _leaf_open_err(errno.ELOOP, "SYMLINK_FORBIDDEN")
            _leaf_open_err(errno.ENOENT, "FILE_NOT_FOUND")
            _leaf_open_err(errno.EIO, "FILE_READ_ERROR")

            with mock.patch.object(olf.os, "read", side_effect=OSError(errno.EIO, "read eio")):
                self._expect_err("FILE_READ_ERROR", olf.read_regular_bytes_hardened, reg)

            # Atomic write temp FileExistsError retry once -> succeeds; 32x FileExistsError -> TEMP_SLOT_EXHAUSTED
            tmp_calls = [0]

            def _open_retry_once(p: object, fl: int, mode: int = 0o777, *, dir_fd: int | None = None) -> int:
                if isinstance(p, str) and p.endswith(".tmp"):
                    tmp_calls[0] += 1
                    if tmp_calls[0] == 1:
                        raise FileExistsError("slot collision")
                if dir_fd is None:
                    return orig_open(p, fl, mode)  # type: ignore[arg-type]
                return orig_open(p, fl, mode, dir_fd=dir_fd)  # type: ignore[arg-type]

            with mock.patch.object(olf.os, "open", side_effect=_open_retry_once):
                olf.atomic_write_bytes_hardened(root / "retry.txt", b"retried", root=root)
            self.assertEqual(olf.read_regular_bytes_hardened(root / "retry.txt", root=root), b"retried")

            def _open_always_exists(p: object, fl: int, mode: int = 0o777, *, dir_fd: int | None = None) -> int:
                if isinstance(p, str) and p.endswith(".tmp"):
                    raise FileExistsError("slot collision")
                if dir_fd is None:
                    return orig_open(p, fl, mode)  # type: ignore[arg-type]
                return orig_open(p, fl, mode, dir_fd=dir_fd)  # type: ignore[arg-type]

            with mock.patch.object(olf.os, "open", side_effect=_open_always_exists):
                self._expect_err("TEMP_SLOT_EXHAUSTED", olf.atomic_write_bytes_hardened, root / "exhaust.txt", b"x", root=root)

            def _open_tmp_eio(p: object, fl: int, mode: int = 0o777, *, dir_fd: int | None = None) -> int:
                if isinstance(p, str) and p.endswith(".tmp"):
                    raise OSError(errno.EIO, "tmp create eio")
                if dir_fd is None:
                    return orig_open(p, fl, mode)  # type: ignore[arg-type]
                return orig_open(p, fl, mode, dir_fd=dir_fd)  # type: ignore[arg-type]

            with mock.patch.object(olf.os, "open", side_effect=_open_tmp_eio):
                self._expect_err("FILE_WRITE_ERROR", olf.atomic_write_bytes_hardened, root / "tmpeio.txt", b"x", root=root)

            # Temp fstat anomalies (S_ISLNK, not S_ISREG, st_nlink != 1)
            for bad_tmp_kw in (
                {"st_mode": stat.S_IFLNK | 0o777},
                {"st_mode": stat.S_IFIFO | 0o600},
                {"st_nlink": 2},
            ):
                tcalls = [0]
                want_call = len((root / "badtmp.txt").parts)

                def _fs_tmp(fd: int, kw: dict[str, int] = bad_tmp_kw) -> object:
                    tcalls[0] += 1
                    st = orig_fstat(fd)
                    if tcalls[0] >= want_call:
                        return _FakeStat(st, **kw)
                    return st

                with mock.patch.object(olf.os, "fstat", side_effect=_fs_tmp):
                    self._expect_err("TEMP_IDENTITY_ERROR", olf.atomic_write_bytes_hardened, root / "badtmp.txt", b"x", root=root)

            # Partial write loop + zero-byte short write cleanup
            orig_write = os.write
            chunks_seen: list[bytes] = []

            def _partial_write(fd: int, data: bytes) -> int:
                b_data = bytes(data)
                chunks_seen.append(b_data[:2])
                return orig_write(fd, b_data[:2])

            with mock.patch.object(olf.os, "write", side_effect=_partial_write):
                olf.atomic_write_bytes_hardened(root / "partial.txt", b"abcdefgh", root=root)
            self.assertEqual(len(chunks_seen), 4)
            self.assertEqual(olf.read_regular_bytes_hardened(root / "partial.txt", root=root), b"abcdefgh")

            with mock.patch.object(olf.os, "write", return_value=0):
                self._expect_err("SHORT_WRITE", olf.atomic_write_bytes_hardened, root / "short.txt", b"abc", root=root)
            self.assertEqual([p.name for p in root.iterdir() if p.name.endswith(".tmp")], [])

            if os.geteuid() != 0:
                ro_dir = root / "ro_dir"
                ro_dir.mkdir()
                os.chmod(ro_dir, 0o500)
                try:
                    self._expect_err(
                        "DIR_CREATE_ERROR",
                        olf.atomic_write_bytes_hardened,
                        ro_dir / "new_sub" / "f.txt",
                        b"x",
                        root=root,
                        create_parents=True,
                    )
                finally:
                    os.chmod(ro_dir, 0o700)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestOracleLockFSHardening)
    res = unittest.TextTestRunner(stream=sys.stderr, verbosity=1).run(suite)
    if not res.wasSuccessful():
        raise SystemExit(1)
    summary = {
        "schema": "gvisor_oracle_harden_r5.v1",
        "tests_run": res.testsRun,
        "failures": len(res.failures),
        "errors": len(res.errors),
        "passed": True,
    }
    sys.stdout.write(json.dumps(summary, sort_keys=True) + "\n")
