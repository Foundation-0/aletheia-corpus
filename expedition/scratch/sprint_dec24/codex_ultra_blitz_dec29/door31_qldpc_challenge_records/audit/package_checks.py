"""Verify only the local patch payloads. Use a disposable index for current HEAD."""

from pathlib import Path
import ast
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import zipfile

root = Path(__file__).resolve().parent.parent
os.chdir(root)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return Path(path).read_text().strip()


def git(repo, *args, env=None):
    return subprocess.check_output(["git", "-C", repo, *args], env=env)


def require(test, label):
    if not test:
        raise ValueError(label)


pin = read("audit/pin.txt")
tag = sys.argv[1]
top = read(f"audit/{tag}/head.txt")
repo = "upstream_qldpc_challenge"
require(git(repo, "rev-parse", "HEAD").decode().strip() == pin, "pin")
require(
    git(repo, "rev-parse", "--is-shallow-repository").strip() == b"true", "clone depth"
)
require(not git(repo, "status", "--porcelain"), "modified checkout")
names = (
    git(
        repo,
        "ls-files",
        "-z",
        "verify",
        "cli",
        "schema",
        ".github/workflows",
        "run_tests.py",
        "CONTRIBUTING.md",
        "SUBMIT.md",
        "TRACKS.md",
        "uv.lock",
        "pyproject.toml",
        "Makefile",
        "conftest.py",
    )
    .decode()
    .strip("\0")
    .split("\0")
)
with open("audit/pinned-files.sha256", "w") as f:
    for name in names:
        path = Path(repo, name)
        print(digest(path.read_bytes()), " " + str(path), file=f)
print(f"Untouched shallow pin {pin}, {len(names)} hashed paths")
needed = set()
for p in sorted(Path("patches").glob("*.patch")):
    slug = p.stem
    sub = Path(".runs", slug)
    files = [f"codes/{slug}.json", f"certs/{slug}.json", f"notes/{slug}.md"] + [
        f"circuits/{slug}/memory_{s}.stim" for s in "xz"
    ]
    require(git(sub, "rev-parse", "HEAD^").decode().strip() == pin, "parent")
    require(
        git(sub, "rev-parse", "HEAD").decode().strip()
        == read(f"receipts/{slug}/local_commit.txt"),
        "candidate head",
    )
    require(
        sorted(git(sub, "diff", "--name-only", "HEAD^", "HEAD").decode().splitlines())
        == sorted(files),
        "scope",
    )
    require(
        git(sub, "diff", "--full-index", "--binary", "HEAD^", "HEAD") == p.read_bytes(),
        "patch bytes",
    )
    git(sub, "diff", "--check", "HEAD^", "HEAD")
    git(repo, "apply", "--check", str(p.resolve()))
    with tempfile.TemporaryDirectory(dir=root) as temp:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(temp) / "index"))
        git("official", "read-tree", top, env=env)
        git("official", "apply", "--check", "--cached", str(p.resolve()), env=env)
    for name in files:
        path = Path("pr_staging", name)
        needed.add(path)
        require(
            path.read_bytes()
            == (sub / name).read_bytes()
            == git(sub, "show", f"HEAD:{name}"),
            str(path),
        )
    print(
        f"{slug} | 5 files | clean application to pin and {top} | {digest(p.read_bytes())}"
    )
require(
    needed == {p for p in Path("pr_staging").rglob("*") if p.is_file()}
    and len(needed) == 30,
    "pack",
)
bundle = sorted(
    p
    for sub in ("pr_staging", "patches", "drafts")
    for p in Path(sub).rglob("*")
    if p.is_file()
)
require(len(bundle) == 48, "bundle")
for path in bundle:
    data = path.read_bytes().lower()
    for pat in (
        b"/home/",
        b"expedition/",
        b"door31",
        b"blitz_dec",
        b"ultra",
        b"astra_",
        b"local32",
        b"sprint_dec",
        b"local36",
        b"research/candidates/",
        bytes.fromhex("636c61756465"),
    ):
        require(pat not in data, str(path))
for name in (
    "verify_door31_qldpc.py",
    "audit/embedding.py",
    "audit/replay_drat.py",
    "audit/replay_witnesses.py",
    "audit/package_checks.py",
    "audit/comparison.py",
):
    require(
        not any(
            isinstance(t, ast.Assert)
            for t in ast.walk(ast.parse(Path(name).read_bytes()))
        ),
        name,
    )
print("Clean payload, zero bare assertions in local verifiers")
with open("SUBMISSION_SHA256SUMS", "w") as f:
    for p in bundle:
        print(digest(p.read_bytes()), " " + str(p), file=f)
with zipfile.ZipFile("submission_pack.zip", "w") as z:
    for p in bundle + [Path("SUBMISSION_SHA256SUMS")]:
        entry = zipfile.ZipInfo(str(p), date_time=(2026, 12, 29, 0, 0, 0))
        entry.external_attr = 0o100644 << 16
        z.writestr(
            entry, p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9
        )
with zipfile.ZipFile("submission_pack.zip") as z:
    require(z.testzip() is None and len(z.namelist()) == 49, "ZIP test")
    for p in bundle:
        require(z.read(str(p)) == p.read_bytes(), "ZIP bytes")
print("ZIP round trip verified", digest(Path("submission_pack.zip").read_bytes()))
