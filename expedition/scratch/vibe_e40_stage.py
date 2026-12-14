import hashlib
import json
import os
import shutil
import stat
import subprocess
from pathlib import Path

SNAP = Path.home() / ".cache" / "aletheia-snaps" / "tubeguard_pr182_audit"
SCRATCH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch")

pr182 = json.loads((SCRATCH / "vibe_e40_pr182.json").read_text(encoding="utf-8"))
pr16 = json.loads((SCRATCH / "vibe_e40_pr16.json").read_text(encoding="utf-8"))
pr182_files = json.loads((SCRATCH / "vibe_e40_pr182_files.json").read_text(encoding="utf-8"))
pr16_files = json.loads((SCRATCH / "vibe_e40_pr16_files.json").read_text(encoding="utf-8"))

print("PR#182:", pr182["state"], "draft=", pr182["isDraft"], "mergeable=", pr182["mergeable"],
      "base=", pr182["baseRefName"], pr182["baseRefOid"][:12],
      "head=", pr182["headRefName"], pr182["headRefOid"],
      "commits=", len(pr182["commits"]), "files=", len(pr182["files"]),
      f"+{pr182['additions']}/-{pr182['deletions']}")
print("PR#16:", pr16["state"], "draft=", pr16["isDraft"], "mergeable=", pr16["mergeable"],
      "base=", pr16["baseRefName"], pr16["baseRefOid"][:12],
      "head=", pr16["headRefName"], pr16["headRefOid"],
      "commits=", len(pr16["commits"]), "files=", len(pr16["files"]),
      f"+{pr16['additions']}/-{pr16['deletions']}")

if SNAP.exists():
    for root, dirs, files in os.walk(SNAP):
        os.chmod(root, 0o700)
        for f in files:
            os.chmod(Path(root) / f, 0o600)
    shutil.rmtree(SNAP)
SNAP.mkdir(parents=True, exist_ok=True)


def git_blob_sha1(data: bytes) -> str:
    hdr = f"blob {len(data)}\0".encode("ascii")
    return hashlib.sha1(hdr + data).hexdigest()


def export_repo_pr(repo_path: Path, commit: str, subdir_name: str, api_files: list):
    manifest = []
    mismatches = 0
    for item in api_files:
        rel = item["filename"]
        api_sha = item["sha"]
        # Fetch exact mode and blob sha from local git commit
        ls = subprocess.check_output(
            ["git", "-C", str(repo_path), "ls-tree", commit, "--", rel],
            text=True,
        ).strip()
        parts = ls.split()
        mode, obj_type, git_sha = parts[0], parts[1], parts[2]
        assert obj_type == "blob"
        data = subprocess.check_output(
            ["git", "-C", str(repo_path), "cat-file", "blob", git_sha]
        )
        calc_sha1 = git_blob_sha1(data)
        if not (git_sha == api_sha == calc_sha1):
            mismatches += 1
        dst = SNAP / subdir_name / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
        if mode == "100755":
            dst.chmod(0o755)
        else:
            dst.chmod(0o644)
        lines = data.count(b"\n") + (1 if data and not data.endswith(b"\n") else 0)
        manifest.append({
            "repo": subdir_name,
            "path": f"{subdir_name}/{rel}",
            "rel": rel,
            "mode": mode,
            "lines": lines,
            "bytes": len(data),
            "git_sha1": git_sha,
            "api_sha1": api_sha,
            "sha256": hashlib.sha256(data).hexdigest(),
        })
    return manifest, mismatches


m182, mm182 = export_repo_pr(Path("[REDACTED_SECRET:unix_home_path]/Projects/siliquant"), pr182["headRefOid"], "siliquant", pr182_files)
m16, mm16 = export_repo_pr(Path("[REDACTED_SECRET:unix_home_path]/Projects/transverse-interp"), pr16["headRefOid"], "transverse-interp", pr16_files)

# Also write PR body files (with title + body) for prose consistency verification
for fname, pr_obj in [("PR_182_BODY.md", pr182), ("PR_16_BODY.md", pr16)]:
    txt = f"# {pr_obj['title']}\n\n{pr_obj['body']}\n"
    data = txt.encode("utf-8")
    p = SNAP / fname
    p.write_bytes(data)
    p.chmod(0o444)
    print(f"Wrote {fname}: {len(data)} B, sha256={hashlib.sha256(data).hexdigest()[:16]}")

print(f"Blob mismatches: PR#182={mm182}, PR#16={mm16}")

# Verify SHA256SUMS inside staged siliquant study dir
study_dir = SNAP / "siliquant" / "studies" / "wilkinson-tubeguard-unification"
chk = subprocess.run(["sha256sum", "-c", "SHA256SUMS"], cwd=study_dir, capture_output=True, text=True)
print("sha256sum -c SHA256SUMS rc=", chk.returncode)
print(chk.stdout.strip())
if chk.stderr:
    print("STDERR:", chk.stderr.strip())

# Save manifest JSON
(SCRATCH / "vibe_e40_manifest.json").write_text(
    json.dumps({"pr182": m182, "pr16": m16, "mismatches": {"pr182": mm182, "pr16": mm16}}, indent=2),
    encoding="utf-8",
)
print(f"Total staged PR files: {len(m182) + len(m16)} (+ 2 PR body files = {len(m182) + len(m16) + 2})")
