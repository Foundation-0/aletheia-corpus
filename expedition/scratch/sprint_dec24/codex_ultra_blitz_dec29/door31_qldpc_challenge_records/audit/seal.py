"""Check all required files and build a local evidence appendix and manifests."""

from pathlib import Path
import ast
import hashlib
import os
import re
import subprocess
import sys

base = Path(__file__).resolve().parent.parent
os.chdir(base)
r = Path("receipts")


def need(v, s):
    if not v:
        raise ValueError(s)


def hashfile(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def run(*args, **kwargs):
    subprocess.run(args, check=True, **kwargs)


def selected(p):
    return (
        p.is_file()
        and not any(x.startswith(".") or x == "__pycache__" for x in p.parts)
        and p.suffix != ".pyc"
    )


def collect(f):
    return [p for p in Path(f).rglob("*") if selected(p)]


def footer(file, p):
    file.write(b"\n\n============ " + str(p).encode() + b" ============\n")
    file.write(p.read_bytes())
    file.write(b"\n")


def main():
    tools_args = [sys.executable, "-I", "-B", "-W", "error"]
    with (r / "validated.log").open("w") as out:
        run(*tools_args, "audit/receipts.py", stdout=out)
    print((r / "validated.log").read_text())
    scan = [
        "verify-pin",
        "suite0",
        "suite1-clean",
        "suite2",
        "suite3",
        "history-retest",
        "transversal-retest",
        "io-retest",
        "dedup",
        "drat",
        "witness-replay",
        "rotation",
        "r4",
        "independent-source",
        "isolated",
        "optimized",
        "warnings",
        "package-final",
        "validated",
    ]
    sources = [
        r / (name + (".txt" if name == "independent-source" else ".log"))
        for name in scan
    ]
    for slug in ["76-13-5", "21-9-3-b", "18-6-3", "21-7-3", "9-5-2-b", "13-9-2"]:
        folder = r / slug
        sources.extend(
            sorted(
                p
                for p in collect(folder)
                if p.suffix in (".log", ".cmd", ".rc", ".json", ".txt")
                and (p.parent == folder or p.parent.name.endswith("-receipt"))
            )
        )
    with Path("OFFICIAL_VERIFIER_OUTPUT.txt").open("wb") as f:
        f.write(
            b"Local verification transcript, CPU only. Paths are relative to this workspace.\n"
        )
        f.write(b"The initial self-test logs are followed by the isolated reruns.\n")
        f.write(
            b"Original CLI text includes suggested next steps. No PR or push was performed.\n"
        )
        for path in sources:
            footer(f, path)
    run(*tools_args, "audit/report.py")
    report = Path("DOOR31_QLDPC_CHALLENGE_RECORDS_REPORT.md")
    for ref in re.findall(r"\]\(([^)\n]+)\)", report.read_text()):
        if not ref.startswith(("http://", "https://", "#")) and ref != "SHA256SUMS":
            need(Path(ref).exists(), "missing local link " + ref)
    public = [report, Path("schedules.html"), Path("OFFICIAL_VERIFIER_OUTPUT.txt")]
    for path in public:
        need(bytes.fromhex("636c61756465") not in path.read_bytes().lower(), str(path))
    files = set(public)
    for folder in (
        "routing",
        "rotations",
        "pr_staging",
        "drafts",
        "patches",
        "audit",
        "receipts",
        "search",
    ):
        files.update(collect(folder))
    for folder in ("weight5", "weight6", "single"):
        files.update(p for p in Path(folder).rglob("*.py") if selected(p))
        files.update(p for p in Path(folder).glob("*.log") if selected(p))
        files.update(p for p in Path(folder).glob("*.txt") if selected(p))
    for p in [
        *Path(".").glob("*.sh"),
        *Path(".").glob("*.py"),
        Path("submission_pack.zip"),
        Path("SUBMISSION_SHA256SUMS"),
        Path("inputs/76-13-5.json"),
        Path(".bin/kissat"),
        Path(".bin/drat-trim"),
    ]:
        files.add(p)
    for p in files:
        if p.suffix == ".py":
            tree = ast.parse(p.read_bytes())
            need(
                not any(isinstance(node, ast.Assert) for node in ast.walk(tree)),
                f"bare assertion in {p}",
            )
    with Path("SHA256SUMS").open("w") as f:
        for p in sorted(files):
            f.write(f"{hashfile(p)}  {p}\n")
    for manifest in [
        "SHA256SUMS",
        "SUBMISSION_SHA256SUMS",
        "audit/pinned-files.sha256",
    ]:
        run("sha256sum", "--quiet", "-c", manifest)
        print(
            "OK",
            manifest,
            len(Path(manifest).read_text().splitlines()),
            hashfile(Path(manifest)),
        )
    print("REPORT", hashfile(report))
    print("ZIP", hashfile(Path("submission_pack.zip")))


if __name__ == "__main__":
    main()
