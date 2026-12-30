"""One local, disposable worktree for independently applied QEC Challenge patches."""

import sys, shutil, subprocess, tempfile, csv, json
from pathlib import Path

upstream = Path(sys.argv[1] if len(sys.argv) > 1 else ".work/stage").resolve()
base = subprocess.check_output(
    ["git", "-C", upstream, "rev-parse", "HEAD"], text=True
).strip()
sys.path.insert(0, str(upstream / "verify"))
from family_rules import contradictions

out = Path("results/staging")
out.mkdir(exist_ok=True)
Path("patches").mkdir(exist_ok=True)


def git(*args):
    return subprocess.check_output(
        [
            "git",
            "-C",
            repo,
            "-c",
            "core.hooksPath=/dev/null",
            "-c",
            "pack.threads=1",
            "-c",
            "gc.auto=0",
            "-c",
            "user.name=Local validation",
            "-c",
            "user.email=local@invalid.example",
            *args,
        ]
    )


def add(s):
    root = Path("candidates") / s
    paths = [f"codes/{s}.json", f"notes/{s}.md", f"certs/{s}.json"]
    for rel in paths:
        if (repo / rel).exists():
            raise ValueError(rel)
        shutil.copyfile(root / rel, repo / rel)
    git("add", "--", *paths)


def checker(name, *args):
    cmd = [sys.executable, upstream / "verify" / f"{name}.py", "--root", repo, *args]
    r = subprocess.run(cmd, capture_output=True)
    (out / f"{s}.{name}.txt").write_bytes(r.stdout + r.stderr)
    if r.returncode:
        print(name, s, r.returncode, r.stdout[-500:], r.stderr[-500:], flush=True)
    return r.returncode


with tempfile.TemporaryDirectory(dir=".work") as tmp:
    repo = (Path(tmp) / "tree").resolve()
    subprocess.run(
        ["git", "-c", "checkout.workers=1", "clone", "-q", "--shared", upstream, repo],
        check=True,
    )
    git("remote", "set-url", "--push", "origin", "disabled://local")
    git("switch", "-q", "--detach", base)
    failures = 0
    with (out / "status.csv").open("w") as f:
        wr = csv.writer(f, lineterminator="\n")
        wr.writerow(
            [
                "slug",
                "base",
                "prose_rc",
                "scope_rc",
                "authorship_rc",
                "blobs_rc",
                "apply_rc",
            ]
        )
        for root in sorted(Path("candidates").iterdir()):
            s = root.name
            add(s)
            git(
                "commit",
                "--no-gpg-sign",
                "-qm",
                (root / "TITLE.txt").read_text().strip(),
            )
            patch = Path("patches") / f"{s}.patch"
            patch.write_bytes(git("diff", "--binary", base, "HEAD"))
            flags = ["--base", base]
            codes = [
                checker(
                    "check_prose",
                    *flags,
                    "--body-file",
                    root / "PR.md",
                    "--pr-author",
                    "ahrazzle",
                ),
                checker("check_submission_scope", *flags),
                checker("check_authorship", *flags, "--author", "ahrazzle"),
                checker("check_added_blobs", *flags),
            ]
            git("switch", "-q", "--detach", base)
            git("apply", "--check", patch.resolve())
            wr.writerow([s, base, *codes, 0])
            f.flush()
            failures += sum(codes)
            print(s, codes, flush=True)
    for root in sorted(Path("candidates").iterdir()):
        add(root.name)
    git("commit", "--no-gpg-sign", "-qm", "Combined local validation")
    s = "combined"
    for name in ["check_size_budget", "check_tree_consistency", "check_orphans"]:
        failures += checker(name)
    failures += checker("check_frontier", "--base", base, "--enforce")
    with (out / "family.txt").open("w") as log:
        for path in sorted(Path("candidates").glob("*/codes/*.json")):
            issues = contradictions(path.stem, json.loads(path.read_bytes()))
            if issues:
                raise ValueError(issues)
            print(path.stem, "OK", file=log)
    if failures:
        raise SystemExit(1)
