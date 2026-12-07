#!/usr/bin/env python3
"""Gate, commit and push the ground0 ledger. Refuses to push on any failed gate."""
import hashlib, json, re, subprocess, sys
from pathlib import Path

BUILD = Path("[REDACTED_SECRET:unix_home_path]/.cache/ground0-build")
NOREPLY = "38987266+ahrazzle@users.noreply.github.com"
REPO = "Foundation-0/ground0"
OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/publish_result.json")


def run(cmd, cwd=BUILD, **kw):
    return subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, **kw)


res = {"repo": REPO}

# ---- gate 1: verifier in three isolated modes, byte-identical, zero warnings ----
modes = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
outs = []
for m in modes:
    p = run([sys.executable, *m, "scripts/verify_ground0.py"])
    outs.append(p.stdout)
    res["verify_" + "_".join(x.strip("-") for x in m)] = {
        "rc": p.returncode, "stderr": p.stderr, "stdout": p.stdout}
    if p.returncode != 0 or p.stderr.strip():
        print("GATE1_FAIL", m, p.returncode, p.stdout, p.stderr); sys.exit(1)
if not (outs[0] == outs[1] == outs[2]):
    print("GATE1_FAIL non-identical isolated output"); sys.exit(1)
v = dict(re.findall(r"^(checks_run|entries|topics|theorems_indexed|findings): (\d+)$",
                    outs[0], re.M))
res["verifier"] = {k: int(x) for k, x in v.items()}
res["verifier"]["verdict"] = "PASS" if "VERDICT: PASS" in outs[0] else "FAIL"
if res["verifier"]["findings"] != 0 or res["verifier"]["verdict"] != "PASS":
    print("GATE1_FAIL findings", outs[0]); sys.exit(1)
print("GATE1_OK", res["verifier"], flush=True)

# ---- gate 2: checksums ----
p = run(["sha256sum", "-c", "SHA256SUMS"])
res["sha256sum_c"] = {"rc": p.returncode,
                      "ok_lines": p.stdout.count(": OK"),
                      "failed": [l for l in p.stdout.splitlines() if not l.endswith(": OK")]}
if p.returncode != 0:
    print("GATE2_FAIL", p.stdout, p.stderr); sys.exit(1)
print("GATE2_OK", res["sha256sum_c"]["ok_lines"], "files OK", flush=True)

# ---- gate 3: leak scan ----
pats = {
    "TrackS": r"Track\s+S[0-9]", "track-s": r"track-s[0-9]", "EXP-Q": r"\bEXP-Q[0-9]",
    "KG": r"\bKG-[0-9]", "SOP": r"\bSOP-[0-9]", "CS": r"\bCS-[0-9]",
    "AUDIT": r"\bAUDIT-[0-9]", "STRIKE": r"\bSTRIKE-[0-9]", "LOCK-C": r"\bLOCK-C[0-9]",
    "session": r"\bS2[4-9][0-9]\b", "home": r"/home/[A-Za-z0-9._-]+",
    "Users": r"/Users/[A-Za-z0-9._-]+", "root": r"/root/[A-Za-z0-9._-]+",
    "tilde": r"(?:^|[\s(`\"'])~/[A-Za-z0-9._-]+",
    "ghp": r"ghp_[A-Za-z0-9]{20,}", "gho": r"gho_[A-Za-z0-9]{20,}",
    "ghpat": r"github_pat_[A-Za-z0-9_]{20,}", "aws": r"AKIA[0-9A-Z]{16}",
    "privkey": r"-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----",
    "localhost": r"localhost", "loopback": r"127\.0\.0\.1",
    "zeros": r"\b0\.0\.0\.0\b", "fileurl": r"file://",
    "personal_email": r"[A-Za-z0-9._%+-]+@askaconsult\.com",
}
files = sorted(p.relative_to(BUILD).as_posix() for p in BUILD.rglob("*")
               if p.is_file() and not p.relative_to(BUILD).as_posix().startswith(".git/"))
hits = []
for rel in files:
    t = (BUILD / rel).read_text(encoding="utf-8")
    for k, rx in pats.items():
        for m in re.finditer(rx, t):
            hits.append({"file": rel, "kind": k, "match": m.group(0)})
res["leak_scan"] = {"files_scanned": len(files), "hits": hits}
if hits:
    print("GATE3_FAIL", json.dumps(hits[:10])); sys.exit(1)
print("GATE3_OK", len(files), "files, 0 hits", flush=True)

# ---- gate 4: identity ----
name = run(["git", "config", "user.name"]).stdout.strip()
mail = run(["git", "config", "user.email"]).stdout.strip()
res["git_identity"] = {"name": name, "email": mail}
if mail != NOREPLY:
    print("GATE4_FAIL identity", mail); sys.exit(1)
print("GATE4_OK", name, mail, flush=True)

# ---- commit ----
run(["git", "add", "-A"])
staged = run(["git", "diff", "--cached", "--name-only"]).stdout.split()
res["staged_files"] = len(staged)
msg = ("Ground Zero: public provenance ledger of %d verified results "
       "(%s pure-Init Lean 4.36.0 theorems) across %d topics\n\n"
       "Every entry pins the exact originating public commit that first published "
       "the result, with an annotated preserve/ground0/* tag, dual ISO-8601 UTC "
       "author/committer timestamps, and key-file permalinks resolved against the "
       "full 40-character SHA. All four theorem packages are squash-merged to main "
       "in their originating repositories.\n\n"
       "Deterministic stdlib-only verifier passes in three isolated modes "
       "(-I -B, -I -O -B, -I -B -W error) with zero findings and zero warnings; "
       "SHA256SUMS covers every tracked file."
       % (res["verifier"]["entries"], format(res["verifier"]["theorems_indexed"], ","),
          res["verifier"]["topics"]))
p = run(["git", "commit", "-q", "-m", msg])
if p.returncode != 0:
    print("COMMIT_FAIL", p.stdout, p.stderr); sys.exit(1)
head = run(["git", "rev-parse", "HEAD"]).stdout.strip()
fmt = run(["git", "show", "-s", "--format=%an%n%ae%n%cn%n%ce%n%aI%n%cI", "HEAD"]).stdout.splitlines()
res["commit"] = {"sha": head, "author_name": fmt[0], "author_email": fmt[1],
                 "committer_name": fmt[2], "committer_email": fmt[3],
                 "author_date": fmt[4], "committer_date": fmt[5]}
if fmt[1] != NOREPLY or fmt[3] != NOREPLY:
    print("COMMIT_IDENTITY_FAIL", res["commit"]); sys.exit(1)
print("COMMIT_OK", head, flush=True)

# ---- push ----
r = run(["git", "remote", "get-url", "origin"])
if r.returncode != 0:
    run(["git", "remote", "add", "origin", "https://github.com/%s.git" % REPO])
res["remote_url"] = run(["git", "remote", "get-url", "origin"]).stdout.strip()
p = run(["git", "push", "-u", "origin", "main"])
res["push"] = {"rc": p.returncode, "stdout": p.stdout.strip(), "stderr": p.stderr.strip()}
if p.returncode != 0:
    print("PUSH_FAIL", p.stdout, p.stderr); sys.exit(1)
print("PUSH_OK", flush=True)

# ---- verify remote ----
p = run(["gh", "api", "repos/%s/git/ref/heads/main" % REPO])
remote_sha = json.loads(p.stdout)["object"]["sha"]
res["remote_main_sha"] = remote_sha
res["remote_matches_local"] = remote_sha == head
p = run(["gh", "api", "repos/%s/commits/%s" % (REPO, head), "--jq",
         "{author:.commit.author,committer:.commit.committer,files:[.files[].filename]}"])
d = json.loads(p.stdout)
res["remote_commit"] = {"author": d["author"], "committer": d["committer"],
                        "file_count": len(d["files"])}
res["sums_digest"] = hashlib.sha256((BUILD / "SHA256SUMS").read_bytes()).hexdigest()
OUT.write_text(json.dumps(res, indent=1) + "\n")
print(json.dumps({k: res[k] for k in ("remote_main_sha", "remote_matches_local",
                                      "remote_commit", "sums_digest", "verifier")}, indent=1))
print("PUBLISH_VERIFIED" if res["remote_matches_local"] else "REMOTE_MISMATCH")
