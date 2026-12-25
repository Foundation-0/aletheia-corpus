#!/usr/bin/env python3
"""Kaizen sync: real full verification, repos that are not checked out; scanner: fields of other tools survive (R4-safe)."""
from __future__ import annotations

from contextlib import redirect_stdout
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import kaizen_mechanical_sync as sync
import kaizen_session_scanner as scanner

COMPILER = """import json, pathlib, sys
here = pathlib.Path(__file__).resolve().parent
with open(here / "calls.jsonl", "a") as fh:
    fh.write(json.dumps([sys.flags.optimize, *sys.argv[1:]]) + "\\n")
raise SystemExit(5 if sys.argv[1] == (here / "fail_on").read_text() else 0)
"""


def equal(actual, expected) -> None:
    if actual != expected:
        raise AssertionError(f"expected {expected!r}, got {actual!r}")


class TempCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="ksync_")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.exp = self.root / "projects" / "expedition"
        self.watermark = self.exp / "cartography" / "kaizen_watermark.json"
        self.watermark.parent.mkdir(parents=True)


class FullVerifyTests(TempCase):
    def run_sync(self, *flags: str, fail_on: str = "") -> tuple[int, str, list[list]]:
        corpus = self.exp / sync.CORPUS_RELPATH
        (corpus / "tools").mkdir(parents=True, exist_ok=True)
        (corpus / "tools" / "compile_aletheia_corpus.py").write_text(COMPILER, encoding="utf-8")
        (corpus / "tools" / "fail_on").write_text(fail_on, encoding="utf-8")
        (corpus / "tools" / "calls.jsonl").unlink(missing_ok=True)
        (corpus / "data.txt").write_text("x\n", encoding="utf-8")
        (corpus / "SHA256SUMS").write_text(hashlib.sha256(b"x\n").hexdigest() + "  data.txt\n", encoding="utf-8")
        (corpus / "SECRET_SCRUB_RECEIPT.json").write_text(json.dumps(
            {"rules_checked": ["private_key_block"], "post_scrub_verification": {"live_secrets_remaining": 0, "passed": True}}), encoding="utf-8")
        self.watermark.unlink(missing_ok=True)
        argv = ["sync", "--expedition", str(self.exp), "--brain-dir", str(self.root / "brain"), "--projects-dir", str(self.root / "projects"), "--no-net", *flags]
        checks = (dict.fromkeys(("epistemic", "crystal", "diagnose", "autopeel"), "ok"), dict.fromkeys(("ep", "cr", "dx", "ap"), 0.0))
        out = io.StringIO()
        with patch.object(sys, "argv", argv), patch.dict(os.environ, {"XDG_CACHE_HOME": str(self.root / "cache")}), redirect_stdout(out), \
             patch.object(sync, "run_checks", return_value=checks), patch.object(sync, "webidx_rag_step", return_value=("fresh", 0.0)):
            rc = sync.main()
        log = corpus / "tools" / "calls.jsonl"
        calls = [json.loads(row) for row in log.read_text(encoding="utf-8").splitlines()] if log.is_file() else []
        return rc, out.getvalue(), calls

    def test_flag_reaches_the_compiler(self) -> None:
        fast = [[0, "--include-torus"], [0, "--verify-only"], [1, "--verify-only"], [0, "--verify-only"]]
        rc, out, calls = self.run_sync("--force-corpus")
        equal((rc, calls), (0, fast))
        rc, out, calls = self.run_sync("--force-corpus", "--full-verify")
        equal((rc, calls), (0, [*fast, [0, "--full-verify"], [0, "--self-test"]]))
        corpus = next(row for row in out.splitlines() if row.startswith("corpus:"))
        if " full=OK " not in corpus or len(corpus) >= sync.COLS:
            raise AssertionError(corpus)

    def test_non_push_skips_corpus_and_keeps_manifest_honest(self) -> None:
        self.run_sync()  # Creates the corpus fixture files; no compiler is called.
        corpus = self.exp / sync.CORPUS_RELPATH
        env = {**os.environ, "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_SYSTEM": "/dev/null"}
        for args in (["init", "-q"], ["-c", "user.name=t", "-c", "user.email=t@example.invalid", "add", "-A"],
                     ["-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-q", "--allow-empty", "-m", "seed"]):
            subprocess.run(["git", "-C", str(corpus), *args], check=True, env=env, timeout=30)
        rc, out, calls = self.run_sync()
        equal((rc, calls), (0, []))
        equal("skip_corpus=T" in out.splitlines()[0] and "corpus: skipped" in out, True)
        equal(json.loads((self.exp / sync.MANIFEST_RELPATH).read_text(encoding="utf-8"))["dirty_files"]["aletheia-corpus"], 0)
        rc, out, calls = self.run_sync("--force-corpus")
        equal((rc, len(calls)), (0, 4))
        equal(json.loads((self.exp / sync.MANIFEST_RELPATH).read_text(encoding="utf-8"))["dirty_files"]["aletheia-corpus"], 1)

    def test_planted_full_verify_failure_holds_the_push_and_the_digest(self) -> None:
        with patch.object(sync, "push_corpus", side_effect=AssertionError("pushed a corpus that failed verification")):
            rc, out, _ = self.run_sync("--full-verify", "--push", fail_on="--full-verify")
        equal(rc, 1)
        for part in ("full=FAIL(rc=5)", "push=HELD(gates)"):
            if part not in out:
                raise AssertionError(out)
        equal("last_corpus_sha" in json.loads(self.watermark.read_text(encoding="utf-8")), False)


class RepoTests(TempCase):
    def test_active_repos_are_tracked_and_missing_ones_skipped(self) -> None:
        labels = {row[0] for row in sync.REPOS}
        equal({"weft", "kernels", "quotient-lp-bounds", "ramanujan", "math0", "exact-obstructions", "counterfactual-harness", "continuum",
               "aletheia-s168-velocity-engine"} - labels, set())
        equal(len(labels), len(sync.REPOS))
        projects = self.root / "projects"
        (projects / "math0").mkdir()  # A folder that is not a checkout must not hide the real one.
        repo = projects / "expedition" / "repos" / "math0"
        repo.mkdir(parents=True)
        env = {**os.environ, "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_SYSTEM": "/dev/null"}
        for args in (["init", "-q"], ["-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-q", "--allow-empty", "-m", "bound tightened"]):
            subprocess.run(["git", "-C", str(repo), *args], check=True, env=env, timeout=30)
        commits, unpushed, total = sync.collect_commits(projects, time.time() - 3600)
        equal((total, unpushed["math0"], commits["math0"][0].endswith("bound tightened")), (1, {"head": 1, "branches": {}, "gone": 0}, True))
        equal({label for label, row in unpushed.items() if row is None}, labels - {"math0"})
        equal([label for label, rows in commits.items() if rows], ["math0"])
        equal(sync.collect_dirty(projects), {**dict.fromkeys(labels), "math0": 0})  # Clean is 0, a missing checkout None.
        (repo / "new dir").mkdir()
        for name in ("a.txt", "new dir/b.txt", "new dir/c.txt"):
            (repo / name).write_text("x", encoding="utf-8")
        equal(sync.collect_dirty(projects)["math0"], 2)
        manifest = sync.build_manifest(self.exp, self.root / "brain", projects, "2026-12-24T00:00:00Z", ("2026-12-24T00:00:00Z", 0.0, "override"), 0, True)
        equal((manifest["dirty_files"]["math0"], manifest["dirty_files"]["weft"], manifest["counts"]["dirty_files"]), (2, None, 2))


class UnpushedTests(TempCase):
    """HEAD and the other local branches are counted apart: a pushed HEAD is 0 however many old branches remain."""

    def setUp(self) -> None:
        super().setUp()
        self.projects = self.root / "projects"
        self.repo = self.projects / "math0"
        self.git("init", "-q", "--bare", str(self.root / "origin.git"), cwd=self.root)
        self.git("init", "-q", "-b", "main", str(self.repo), cwd=self.root)
        self.git("remote", "add", "origin", str(self.root / "origin.git"))
        self.commit("base")
        self.git("push", "-q", "-u", "origin", "main")

    def git(self, *args: str, cwd: Path | None = None) -> str:
        env = {**os.environ, "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_CONFIG_SYSTEM": "/dev/null"}
        return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", *args], cwd=cwd or self.repo,
                              check=True, env=env, timeout=30, capture_output=True, text=True).stdout.strip()

    def commit(self, message: str) -> None:
        self.git("commit", "-q", "--allow-empty", "-m", message)

    def expect(self, head: int, branches: dict[str, int], gone: int) -> None:
        equal(sync.collect_unpushed(self.repo), {"head": head, "branches": branches, "gone": gone})
        equal(self.git("rev-list", "--count", "HEAD", "--not", "--remotes"), str(head))

    def squash_merged_branch(self, name: str, commits: int) -> None:
        self.git("checkout", "-q", "-b", name, "main")
        self.git("push", "-q", "-u", "origin", name)
        for n in range(commits):
            self.commit(f"{name} {n}")
        self.git("push", "-q", "origin", "--delete", name)
        self.git("checkout", "-q", "main")

    def test_old_branches_do_not_count_against_a_pushed_head(self) -> None:
        self.expect(0, {}, 0)
        self.squash_merged_branch("old-a", 2)
        self.squash_merged_branch("feat/old-b", 1)
        self.expect(0, {"feat/old-b": 1, "old-a": 2}, 3)
        self.git("checkout", "-q", "-b", "live")
        self.commit("not pushed")
        self.git("checkout", "-q", "main")
        self.expect(0, {"feat/old-b": 1, "live": 1, "old-a": 2}, 3)

    def test_a_commit_is_counted_once(self) -> None:
        self.commit("on main")
        self.git("branch", "same-tip")
        self.expect(1, {}, 0)
        self.git("checkout", "-q", "-b", "ahead")
        self.commit("only on ahead")
        self.expect(2, {}, 0)
        self.git("checkout", "-q", "main")
        self.expect(1, {"ahead": 1}, 0)

    def test_detached_head_and_stash(self) -> None:
        self.git("checkout", "-q", "--detach")
        self.commit("detached")
        self.expect(1, {}, 0)
        self.git("checkout", "-q", "main")
        (self.repo / "f").write_text("x", encoding="utf-8")
        self.git("add", "f")
        self.git("stash")
        self.expect(0, {}, 0)

    def test_failures_are_unknown_not_zero(self) -> None:
        equal(sync.collect_unpushed(self.root), None)
        empty = self.root / "empty"
        self.git("init", "-q", str(empty), cwd=self.root)
        equal(sync.collect_unpushed(empty), None)

    def test_manifest_and_receipt(self) -> None:
        self.squash_merged_branch("old", 8)
        since = ("2026-12-24T00:00:00Z", 0.0, "override")
        manifest = sync.build_manifest(self.exp, self.root / "brain", self.projects, since[0], since, 0, True)
        equal([manifest[key]["math0"] for key in ("head_unpushed", "local_branch_unpushed", "local_branch_unpushed_gone")], [0, 8, 8])
        equal((manifest["unpushed_branches"], manifest["head_unpushed"]["weft"]), ({"math0": {"old": 8}}, None))
        equal("unpushed_commits" in manifest, False)
        ns = sync.argparse.Namespace(dry_run=True, skip_corpus=True, push=False, full_verify=False, no_net=True)
        checks = dict.fromkeys(("epistemic", "crystal", "diagnose", "autopeel"), "ok")
        out = sync.render_receipt(ns, since[0], manifest, "x", checks, "fresh", None, None, "x", "1s")
        row = next(ln for ln in out.splitlines() if ln.startswith("github:"))
        equal(row.endswith("head_unpushed=0 local_branch_unpushed=8(gone=8) unpushed_checkouts=0(0 commits)"), True)


class WatermarkTests(TempCase):
    OTHER = {"last_compaction_utc": "2026-12-24T14:10:19Z", "last_board_seq": 8195, "last_corpus_sha": "f9adfef9e091",
             "delta_manifest_path": "cartography/kaizen_delta_manifest.json"}

    def scan(self, advance: bool, during=lambda: None) -> dict:
        def procs() -> list:
            during()
            return []

        for name in ("audits", "shm", "snaps"):
            (self.root / name).mkdir(exist_ok=True)
        return scanner.run_scan(watermark_file=self.watermark, audit_dir=self.root / "audits", shm_dir=self.root / "shm",
                                snap_cache_dir=self.root / "snaps", runaway_procs_fn=procs, advance=advance)

    def read(self) -> dict:
        return json.loads(self.watermark.read_text(encoding="utf-8"))

    def test_advance_keeps_the_fields_of_the_sync(self) -> None:
        equal(self.scan(True)["advanced"], True)  # No watermark yet.
        equal(sync.pin_watermark(self.exp, self.OTHER), True)
        for count in (2, 3):
            report = self.scan(True)
            after = self.read()
            equal((after["scan_count"], {k: after.get(k) for k in self.OTHER}), (count, self.OTHER))
            equal(report["watermark"], after)
        equal(sync.resolve_since(self.exp, after, None)[::2], (self.OTHER["last_compaction_utc"], "last_compaction_utc"))
        frozen = self.watermark.read_bytes()
        self.scan(False)
        equal(self.watermark.read_bytes(), frozen)

    def test_a_pin_made_during_the_scan_is_kept(self) -> None:
        self.scan(True)
        sync.pin_watermark(self.exp, self.OTHER)
        calls: list[bool] = []
        self.scan(True, during=lambda: calls.append(sync.pin_watermark(self.exp, {"last_compaction_utc": "2026-12-25T00:00:00Z"})))
        if not calls or not all(calls):
            raise AssertionError("the pin did not run during the scan")
        equal((self.read()["last_compaction_utc"], self.read()["scan_count"]), ("2026-12-25T00:00:00Z", 2))


if __name__ == "__main__":
    unittest.main()
