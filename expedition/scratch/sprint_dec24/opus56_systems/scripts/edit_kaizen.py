import os
from pathlib import Path
P = Path(os.path.expanduser("~/.gemini/config/plugins/aletheia-research"))
def sub(rel, pairs):
    p = P / rel; t = p.read_text(encoding="utf-8")
    for a, b in pairs:
        if t.count(a) != 1: raise SystemExit(f"{rel}: {t.count(a)} matches: {a[:80]!r}")
        t = t.replace(a, b)
    tmp = p.with_name("." + p.name + ".tmp"); tmp.write_text(t, encoding="utf-8"); os.chmod(tmp, p.stat().st_mode); os.replace(tmp, p)
sub("scripts/kaizen_mechanical_sync.py", [
('''def collect_commits(projects_dir: Path, since_epoch: float) -> tuple[dict[str, list[str]], dict[str, int | None], int]:
    """Commits on any local branch since the watermark, and commits no remote-tracking ref has (None = repo missing)."""
''', '''def collect_unpushed(repo: Path) -> dict[str, Any] | None:
    """Commits that no remote-tracking ref has, split so that no commit counts twice (None = git failed).

    `head` is what the checked-out commit holds, detached or not. `branches` maps every other local branch to the
    commits only it adds. `gone` is the part of those on branches whose upstream was deleted, which is what a
    squash-merged pull request leaves behind.
    """
    env = _git_env()
    base = ["git", "-C", str(repo), "-c", "core.fsmonitor=false"]
    rc, out, _dur = _run([*base, "rev-list", "--count", "HEAD", "--not", "--remotes"], TIMEOUT_GIT, env=env)
    rc2, refs, _dur2 = _run([*base, "log", "--no-color", "--format=%S", "--branches", "--not", "HEAD", "--remotes"], TIMEOUT_GIT, env=env)
    rc3, tracks, _dur3 = _run([*base, "for-each-ref", "--format=%(refname) %(upstream:track)", "refs/heads"], TIMEOUT_GIT, env=env)
    if rc != 0 or rc2 != 0 or rc3 != 0 or not out.strip().isdigit():
        return None
    gone = {ln.split(" ", 1)[0] for ln in tracks.splitlines() if ln.endswith(" [gone]")}
    counts = Counter(ln.strip() for ln in refs.splitlines() if ln.strip())
    return {
        "head": int(out),
        "branches": {ref.removeprefix("refs/heads/"): n for ref, n in sorted(counts.items())},
        "gone": sum(n for ref, n in counts.items() if ref in gone),
    }


def collect_commits(projects_dir: Path, since_epoch: float) -> tuple[dict[str, list[str]], dict[str, dict[str, Any] | None], int]:
    """Commits on any local branch since the watermark, and `collect_unpushed` per repo (None = repo missing)."""
'''),
('''    def one(rels: tuple[str, ...]) -> tuple[list[str], int | None, int]:
''', '''    def one(rels: tuple[str, ...]) -> tuple[list[str], dict[str, Any] | None, int]:
'''),
('''        rc2, out2, _dur2 = _run([*base, "rev-list", "--count", "--branches", "--not", "--remotes"], TIMEOUT_GIT, env=env)
        ahead = int(out2) if rc2 == 0 and out2.strip().isdigit() else None
        return rows[:MAX_COMMITS], ahead, len(rows)
''', '''        return rows[:MAX_COMMITS], collect_unpushed(repo), len(rows)
'''),
('''        "unpushed_commits": unpushed,
''', '''        "head_unpushed": {label: row["head"] if row else None for label, row in unpushed.items()},
        "local_branch_unpushed": {label: sum(row["branches"].values()) if row else None for label, row in unpushed.items()},
        "local_branch_unpushed_gone": {label: row["gone"] if row else None for label, row in unpushed.items()},
        "unpushed_branches": {label: row["branches"] for label, row in unpushed.items() if row and row["branches"]},
'''),
('''    unpushed = sum(n or 0 for n in manifest["unpushed_commits"].values()) + sum(row["unpushed"] for row in manifest["unpushed_checkouts"])
''', '''    def total(key: str) -> int:
        return sum(n or 0 for n in manifest[key].values())

    checkouts = manifest["unpushed_checkouts"]
'''),
('''open_prs={shown(counts['open_prs'])} unpushed_commits={unpushed} "
        f"unpushed_checkouts={len(manifest['unpushed_checkouts'])}",
''', '''open_prs={shown(counts['open_prs'])} head_unpushed={total('head_unpushed')} "
        f"local_branch_unpushed={total('local_branch_unpushed')}(gone={total('local_branch_unpushed_gone')}) "
        f"unpushed_checkouts={len(checkouts)}({sum(row['unpushed'] for row in checkouts)} commits)",
'''),
])
sub("tests/test_kaizen_sync_and_scanner.py", [
('''        equal((total, unpushed["math0"], commits["math0"][0].endswith("bound tightened")), (1, 1, True))
        equal({label for label, count in unpushed.items() if count is None}, labels - {"math0"})
''', '''        equal((total, unpushed["math0"], commits["math0"][0].endswith("bound tightened")), (1, {"head": 1, "branches": {}, "gone": 0}, True))
        equal({label for label, row in unpushed.items() if row is None}, labels - {"math0"})
'''),
('''class WatermarkTests(TempCase):
''', '''class UnpushedTests(TempCase):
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
'''),
])
sub("profiles/kaizen-ephemeral.md", [
("`new_commits`, `unpushed_commits`, `unpushed_checkouts`", "`new_commits`, `head_unpushed` (checked-out commit), `local_branch_unpushed` (other local branches, by name in `unpushed_branches`; `local_branch_unpushed_gone` = upstream deleted, usually already merged), `unpushed_checkouts`"),
])
