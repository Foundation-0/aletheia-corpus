#!/usr/bin/env python3
"""Build model-neutral RO delta-2 audit snapshot for erdos36_min_overlap."""
import hashlib
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

SRC = Path(__file__).resolve().parent
SNAP_ROOT = Path.home() / ".cache" / "aletheia-snaps"
SNAP = SNAP_ROOT / "erdos36_min_overlap_delta3_audit"
PRIOR_OUT = SNAP_ROOT / "erdos36_min_overlap_delta3_prior_verdict.md"
REPAIR_OUT = SNAP_ROOT / "erdos36_min_overlap_delta3_repair_summary.md"
VERDICT_OUT = SNAP_ROOT / "erdos36_min_overlap_delta3_verdict.md"
BRIEF = SRC / "BRIEF_AUDIT_DELTA3_OPUS71E.md"

CERT_SHA = "84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401"

LEAK_RE = re.compile(
    r"(astra|opus|claude|codex|gemini|mistral|vibe|openai|anthropic|"
    r"lpi-\d+|exp-\w*\d|sop-\d+|aletheia|/home/|prereg-|audit_log|audit_opus)",
    re.IGNORECASE,
)


def scrub_text(text: str) -> str:
    text = text.replace("OPUS71_ERDOS36_REPORT.md", "STUDY_REPORT.md")
    text = text.replace("AUDIT_OPUS71D_DELTA2_VERDICT.md", "PRIOR_DELTA_VERDICT.md")
    text = text.replace("AUDIT_OPUS71_VERDICT.md", "PRIOR_VERDICT.md")
    text = text.replace("REPAIR_OPUS71E_RECEIPT.md", "REPAIR_SUMMARY.md")
    text = text.replace("REPAIR_OPUS71C_RECEIPT.md", "PRIOR_REPAIR_SUMMARY.md")
    text = re.sub(r"/home/[^\s`\"')>]+", "<redacted-path>", text)
    text = re.sub(r"/tmp/[^\s`\"')>]+", "<redacted-tmp-path>", text)
    text = re.sub(r"\bLPI-[0-9]+[A-Z]?\b", "<redacted-id>", text, flags=re.IGNORECASE)
    text = re.sub(r"\bEXP-[A-Z0-9_-]*\b", "<redacted-id>", text, flags=re.IGNORECASE)
    text = re.sub(r"\bSOP-[0-9]+[A-Z]?\b", "<redacted-id>", text, flags=re.IGNORECASE)
    text = re.sub(r"\bOPUS[-_]?[0-9]+[A-Za-z0-9_-]*\b", "<redacted-id>", text, flags=re.IGNORECASE)
    text = re.sub(r"\bASTRA[-_]?[0-9]+[A-Za-z0-9_-]*\b", "<redacted-id>", text, flags=re.IGNORECASE)
    text = re.sub(r"\bAUDIT[-_]?[A-Z0-9_-]*\b", "<redacted-id>", text, flags=re.IGNORECASE)
    text = re.sub(r"\b(astra|opus|claude|codex|gemini|mistral|vibe|openai|anthropic)\b", "<redacted-token>", text, flags=re.IGNORECASE)
    text = re.sub(r"aletheia", "<redacted-token>", text, flags=re.IGNORECASE)
    text = re.sub(r"prereg-", "<redacted-token>-", text, flags=re.IGNORECASE)
    return text


def make_writable(path: Path) -> None:
    if not path.exists():
        return
    if path.is_file():
        os.chmod(path, 0o644)
        return
    for root, dirs, files in os.walk(path):
        os.chmod(root, 0o755)
        for d in dirs:
            os.chmod(os.path.join(root, d), 0o755)
        for f in files:
            os.chmod(os.path.join(root, f), 0o644)


def make_readonly(path: Path) -> None:
    if path.is_file():
        os.chmod(path, path.stat().st_mode & ~0o222)
        return
    for root, dirs, files in os.walk(path, topdown=False):
        for f in files:
            p = Path(root) / f
            os.chmod(p, p.stat().st_mode & ~0o222)
        for d in dirs:
            p = Path(root) / d
            os.chmod(p, p.stat().st_mode & ~0o222)
    os.chmod(path, path.stat().st_mode & ~0o222)


def main() -> int:
    if SNAP.exists():
        make_writable(SNAP)
        shutil.rmtree(SNAP)
    for aux in (PRIOR_OUT, REPAIR_OUT, VERDICT_OUT):
        if aux.exists():
            make_writable(aux)
            aux.unlink()
    SNAP.mkdir(parents=True, exist_ok=True)

    sha_lines = (SRC / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines()
    for line in sha_lines:
        parts = line.strip().split()
        if len(parts) < 2:
            continue
        fname = parts[1]
        if fname == "R4_RECEIPT.json":
            continue
        dst_name = "STUDY_REPORT.md" if fname == "OPUS71_ERDOS36_REPORT.md" else fname
        shutil.copy2(SRC / fname, SNAP / dst_name)

    PRIOR_OUT.write_text(
        scrub_text((SRC / "AUDIT_OPUS71D_DELTA2_VERDICT.md").read_text(encoding="utf-8")),
        encoding="utf-8",
    )
    REPAIR_OUT.write_text(
        scrub_text((SRC / "REPAIR_OPUS71E_RECEIPT.md").read_text(encoding="utf-8")),
        encoding="utf-8",
    )

    env = dict(os.environ, CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1", LC_ALL="C")
    for flag in ("--write", "--check"):
        proc = subprocess.run(
            [sys.executable, "-I", "-B", "run_r4.py", flag, "--jobs", "2"],
            cwd=str(SNAP), env=env, capture_output=True, text=True, check=False,
        )
        print(f"RUN_R4_{flag[2:].upper()}_RC={proc.returncode} {proc.stdout.strip()} {proc.stderr.strip()}")
        if proc.returncode != 0:
            return proc.returncode

    sha_proc = subprocess.run(
        ["sha256sum", "-c", "SHA256SUMS.txt"],
        cwd=str(SNAP), env=env, capture_output=True, text=True, check=False,
    )
    ok_count = sum(1 for ln in sha_proc.stdout.splitlines() if ln.endswith(": OK"))
    if sha_proc.returncode != 0 or ok_count != 7:
        print(f"SHA_FAIL rc={sha_proc.returncode} ok={ok_count}")
        return 3

    actual_cert = hashlib.sha256((SNAP / "erdos36_certificates.json").read_bytes()).hexdigest()
    if actual_cert != CERT_SHA:
        print(f"CERT_CUSTODY_MISMATCH got={actual_cert} expected={CERT_SHA}")
        return 4

    pycache = list(SNAP.rglob("__pycache__")) + list(SNAP.rglob("*.pyc"))
    if pycache:
        print(f"PYCACHE_NONZERO={len(pycache)}")
        return 5

    leaks = []
    scan_targets = list(sorted(SNAP.rglob("*"))) + [PRIOR_OUT, REPAIR_OUT, BRIEF]
    for p in scan_targets:
        if not p.is_file():
            continue
        if p.parent == SNAP and LEAK_RE.search(p.name):
            leaks.append(f"name:{p.name}")
        if p.suffix.lower() in {".md", ".py", ".json", ".txt"}:
            txt = p.read_text(encoding="utf-8", errors="ignore")
            for m in LEAK_RE.finditer(txt):
                leaks.append(f"{p.name}:{m.group(0)}")
                if len(leaks) >= 20:
                    break

    if leaks:
        print(f"BLIND_LEAKS={len(leaks)} sample={leaks[:10]}")
        return 6

    make_readonly(SNAP)
    make_readonly(PRIOR_OUT)
    make_readonly(REPAIR_OUT)
    print(f"SNAP71_DELTA2_OK SHA_OK={ok_count}/7 CERT_CUSTODY=OK PYCACHE=0 BLIND_LEAKS=0")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
