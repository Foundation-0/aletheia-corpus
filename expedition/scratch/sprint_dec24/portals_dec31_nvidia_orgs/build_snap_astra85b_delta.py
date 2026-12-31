#!/usr/bin/env python3
import hashlib, os, pathlib, re, shutil, stat, subprocess, sys

SRC = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/astra85_nvidia_quant_rl_ssm")
PRIOR = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nvidia_orgs/AUDIT_ASTRA85_VERDICT.md")
SNAP = pathlib.Path.home() / ".cache" / "aletheia-snaps" / "nvidia_quant_rl_ssm_delta_audit"

def sha256(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main() -> int:
    if SNAP.exists():
        for root, dirs, files in os.walk(SNAP):
            os.chmod(root, 0o700)
            for f in files:
                os.chmod(os.path.join(root, f), 0o600)
        shutil.rmtree(SNAP)
    SNAP.mkdir(parents=True, exist_ok=True)

    manifest_lines = [ln.strip() for ln in (SRC / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines() if ln.strip()]
    copied = []
    for ln in manifest_lines:
        digest, fname = ln.split(None, 1)
        src_f = SRC / fname
        if sha256(src_f) != digest:
            print(f"SRC_SHA_MISMATCH: {fname}", file=sys.stderr)
            return 2
        shutil.copy2(src_f, SNAP / fname)
        copied.append(fname)
    shutil.copy2(SRC / "SHA256SUMS.txt", SNAP / "SHA256SUMS.txt")

    # Include scrubbed prior verdict reference (strip model/codename identifiers if any)
    prior_txt = PRIOR.read_text(encoding="utf-8")
    prior_txt = re.sub(r"\b(ASTRA[-_ ]?85B?|OPUS[-_ ]?\d+|LPI[-_ ]?446|VIBE[-_ ]?[A-Z0-9_-]*|claude|codex|mistral|gemini|gpt[-_ ]?6\.3[-_ ]?astra|shahid)\b", "[REDACTED]", prior_txt, flags=re.I)
    prior_txt = re.sub(r"/home/[A-Za-z0-9._-]+/", "/workspace/", prior_txt)
    (SNAP / "PRIOR_AUDIT_REFERENCE.md").write_text(prior_txt, encoding="utf-8")

    # Verify blinding cleanliness across the entire snapshot
    pat = re.compile(r"\b(astra|lpi[-_ ]?446|opus|claude|codex|gemini|mistral|shahid|ahrazzle)\b|/home/[A-Za-z0-9._-]+/", re.I)
    leaks = 0
    for f in sorted(SNAP.iterdir()):
        if f.is_file():
            txt = f.read_text(encoding="utf-8", errors="replace")
            for idx, line in enumerate(txt.splitlines(), 1):
                if pat.search(line):
                    print(f"BLIND_LEAK: {f.name}:{idx}: {line[:120]}", file=sys.stderr)
                    leaks += 1
    if leaks:
        print(f"BLIND_LEAKS={leaks}", file=sys.stderr)
        return 6

    # Verify sha256sum -c inside snapshot before locking RO
    rc = subprocess.run(["sha256sum", "-c", "SHA256SUMS.txt"], cwd=SNAP, capture_output=True, text=True)
    if rc.returncode != 0:
        print(rc.stdout, rc.stderr, file=sys.stderr)
        return 3

    # Lock read-only
    for f in SNAP.iterdir():
        os.chmod(f, stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)
    os.chmod(SNAP, stat.S_IRUSR | stat.S_IXUSR | stat.S_IRGRP | stat.S_IXGRP | stat.S_IROTH | stat.S_IXOTH)

    print(f"SHA_CHECK_OK files={len(copied)}")
    print("BLIND_LEAKS=0")
    print(f"SNAP_READY={SNAP}")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
