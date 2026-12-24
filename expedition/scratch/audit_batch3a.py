#!/usr/bin/env python3
"""Read-only audit of Batch 3A target repositories."""
import os
import re
import subprocess
from pathlib import Path

TARGETS = [
    ("Foundation-0/galois-certs", "[REDACTED_SECRET:unix_home_path]/Projects/astra-w5a-galois-certs"),
    ("Foundation-0/elliptic-certs", "[REDACTED_SECRET:unix_home_path]/Projects/astra-w4w-elliptic-certs"),
    ("Foundation-0/modular-certs", "[REDACTED_SECRET:unix_home_path]/Projects/astra-w5c-modular-certs"),
    ("Foundation-0/polytope-certs", "[REDACTED_SECRET:unix_home_path]/Projects/astra-w5d-polytope-certs"),
    ("Foundation-0/control-certs", "[REDACTED_SECRET:unix_home_path]/Projects/astra-w5e-control-certs"),
    ("Foundation-0/p-adic-certs", "[REDACTED_SECRET:unix_home_path]/Projects/astra-w5g-p-adic-certs"),
    ("Moissanite-Labs/sub2bit-mix", "[REDACTED_SECRET:unix_home_path]/Projects/astra-w4h-sub2bit-mix"),
    ("Foundation-0/clifford-stabilizer-certs", "[REDACTED_SECRET:unix_home_path]/Projects/astra-w5j-clifford-stabilizer-certs"),
]

BINARY_EXTS = {".bin", ".pt", ".safetensors", ".gguf", ".pth", ".onnx", ".ckpt"}
INTERNAL_RE = re.compile(
    r"(/home/|Track S\d+|Wave \d+|EXP-Q\d+|SOP-\d+|CS-\d+|LPI-\d+|AUDIT-\d+|#75\d\d|"
    r"\b(?:anthropic|claude|openai|gpt-4|gpt-5|gemini|grok|qwen|llama|mistral|deepseek)\b)",
    re.IGNORECASE,
)
SECRET_RE = re.compile(r"(ghp_|gho_|github_pat_|sk-[A-Za-z0-9]{20,}|hf_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16})")

def run(cmd, cwd=None):
    return subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)

for slug, path_str in TARGETS:
    p = Path(path_str)
    print(f"=== {slug} ({path_str}) ===")
    if not p.exists():
        print("  ERROR: directory missing!")
        continue
    # git checks
    st = run(["git", "status", "--short"], cwd=p)
    br = run(["git", "branch", "--show-current"], cwd=p)
    sha = run(["git", "rev-parse", "HEAD"], cwd=p)
    rem = run(["git", "remote", "-v"], cwd=p)
    log = run(["git", "log", "-n", "3", "--oneline"], cwd=p)
    print(f"  branch={br.stdout.strip()} sha={sha.stdout.strip()}")
    print(f"  status={repr(st.stdout.strip())}")
    print(f"  remotes={repr(rem.stdout.strip())}")
    print(f"  log={log.stdout.strip().replace(chr(10), ' | ')}")

    # top-level files + workflows + pycache
    top = sorted(x.name for x in p.iterdir())
    print(f"  top={top}")
    wf = list((p / ".github" / "workflows").glob("*")) if (p / ".github" / "workflows").exists() else []
    print(f"  workflows={[x.name for x in wf]}")

    # tracked files scan
    ls_files = run(["git", "ls-files"], cwd=p).stdout.splitlines()
    print(f"  tracked_count={len(ls_files)}")
    pycaches = [str(x.relative_to(p)) for x in p.rglob("__pycache__")]
    if pycaches:
        print(f"  PYCACHE_DIRS={pycaches[:10]}")

    bins = [f for f in ls_files if Path(f).suffix.lower() in BINARY_EXTS]
    leaks = []
    secrets = []
    for f in ls_files:
        fp = p / f
        if not fp.is_file():
            continue
        try:
            txt = fp.read_text(encoding="utf-8", errors="ignore")
        except Exception as e:
            leaks.append((f, f"read_err:{e}"))
            continue
        for i, line in enumerate(txt.splitlines(), 1):
            m = INTERNAL_RE.search(line)
            if m:
                leaks.append((f, i, m.group(0), line.strip()[:120]))
            s = SECRET_RE.search(line)
            if s:
                secrets.append((f, i, s.group(0)[:12]))
    print(f"  binary_blobs={bins} secrets={secrets}")
    print(f"  hygiene_matches({len(leaks)}):")
    for item in leaks[:20]:
        print(f"    {item}")

    # SHA256SUMS
    if (p / "SHA256SUMS").exists():
        sc = run(["sha256sum", "-c", "--quiet", "SHA256SUMS"], cwd=p)
        lines = len((p / "SHA256SUMS").read_text().splitlines())
        print(f"  SHA256SUMS lines={lines} rc={sc.returncode} err={repr(sc.stderr.strip()[:200])}")
    else:
        print("  SHA256SUMS: MISSING")

    # aletheia audit-check
    al = run([os.path.expanduser("~/.local/bin/aletheia"), "audit-check", "--safety-scan", "--include-host-hygiene", str(p)])
    print(f"  aletheia_audit_safety rc={al.returncode}")
    for line in (al.stdout + al.stderr).splitlines():
        if line.strip():
            print(f"    {line}")

    # gh repo view
    gv = run(["gh", "repo", "view", slug, "--json", "name,isPrivate,url"])
    print(f"  gh_repo_view rc={gv.returncode} out={gv.stdout.strip()} err={gv.stderr.strip()}")
