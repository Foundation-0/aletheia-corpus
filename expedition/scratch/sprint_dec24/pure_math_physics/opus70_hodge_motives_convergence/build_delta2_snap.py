#!/usr/bin/env python3
"""Build model-neutral RO delta-2 audit snapshot for Hodge & Motives bridge."""
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

SRC = Path(__file__).resolve().parent
SNAP_ROOT = Path.home() / ".cache" / "aletheia-snaps"
SNAP = SNAP_ROOT / "hodge_motives_bridge_delta2_audit"
PRIOR_OUT = SNAP_ROOT / "hodge_motives_bridge_delta2_prior_verdict.md"
REPAIR_OUT = SNAP_ROOT / "hodge_motives_bridge_delta2_repair_summary.md"
VERDICT_OUT = SNAP_ROOT / "hodge_motives_bridge_delta2_audit_verdict.md"
BRIEF = SRC / "BRIEF_AUDIT_DELTA2_HODGE_MOTIVES.md"

COPY_MAP = {
    "MANUSCRIPT.md": "MANUSCRIPT.md",
    "OPUS70_HODGE_MOTIVES_REPORT.md": "STUDY_REPORT.md",
    "verify_hodge_motives_bridge.py": "verify_hodge_motives_bridge.py",
    "mutate_hodge_motives_bridge.py": "mutate_hodge_motives_bridge.py",
    "run_r4.py": "run_r4.py",
}

LEAK_SNAP_RE = re.compile(
    r"(astra|opus|claude|codex|gemini|mistral|vibe|openai|anthropic|"
    r"lpi-\d+|exp-\w*\d|sop-\d+|aletheia|/home/|prereg-|audit_log|audit_opus)",
    re.IGNORECASE,
)
LEAK_BRIEF_RE = re.compile(
    r"(astra|opus|claude|codex|gemini|mistral|vibe|openai|anthropic|"
    r"lpi-\d+|exp-\w*\d|sop-\d+|prereg-|audit_log|audit_opus)",
    re.IGNORECASE,
)


def scrub_text(text: str) -> str:
    text = text.replace("OPUS70_HODGE_MOTIVES_REPORT.md", "STUDY_REPORT.md")
    text = text.replace("AUDIT_OPUS70B_DELTA_VERDICT.md", "PRIOR_DELTA_VERDICT.md")
    text = text.replace("AUDIT_OPUS70_VERDICT.md", "PRIOR_VERDICT.md")
    text = re.sub(r"/home/[^\s`\"')>]+", "<redacted-path>", text)
    text = re.sub(r"\bLPI-[0-9]+[A-Z]?\b", "Study", text, flags=re.IGNORECASE)
    text = re.sub(r"\bOPUS[-_]?[0-9]+[A-Z]?\b", "Study", text, flags=re.IGNORECASE)
    text = re.sub(r"\bASTRA[-_]?[0-9]+[A-Z]?\b", "Study", text, flags=re.IGNORECASE)
    text = re.sub(r"\bAUDIT[-_]?[A-Z0-9_-]*\b", "PRIOR_AUDIT", text)
    text = re.sub(r"aletheia", "prior", text, flags=re.IGNORECASE)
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
    for src_name, dst_name in COPY_MAP.items():
        data = (SRC / src_name).read_text(encoding="utf-8")
        if src_name == "run_r4.py":
            data = data.replace("OPUS70_HODGE_MOTIVES_REPORT.md", "STUDY_REPORT.md")
        else:
            data = scrub_text(data)
        (SNAP / dst_name).write_text(data, encoding="utf-8")

    PRIOR_OUT.write_text(scrub_text((SRC / "AUDIT_OPUS70B_DELTA_VERDICT.md").read_text(encoding="utf-8")), encoding="utf-8")
    REPAIR_OUT.write_text(scrub_text((SRC / "REPAIR_OPUS70C_RECEIPT.md").read_text(encoding="utf-8")), encoding="utf-8")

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
    if sha_proc.returncode != 0 or ok_count != 6:
        print(f"SHA_FAIL rc={sha_proc.returncode} ok={ok_count}")
        return 3

    pycache = list(SNAP.rglob("__pycache__")) + list(SNAP.rglob("*.pyc"))
    leaks = []
    for p in list(sorted(SNAP.rglob("*"))) + [PRIOR_OUT, REPAIR_OUT]:
        if not p.is_file():
            continue
        if LEAK_SNAP_RE.search(p.name) and p.parent == SNAP:
            leaks.append(f"FNAME:{p.name}")
        txt = p.read_text(encoding="utf-8", errors="ignore")
        for m in LEAK_SNAP_RE.finditer(txt):
            leaks.append(f"{p.name}:{m.group(0)}")
            if len(leaks) >= 15:
                break
    for m in LEAK_BRIEF_RE.finditer(BRIEF.read_text(encoding="utf-8")):
        leaks.append(f"BRIEF:{m.group(0)}")
        if len(leaks) >= 20:
            break

    if leaks or pycache:
        print(f"BLIND_LEAKS={len(leaks)} PYCACHE={len(pycache)}")
        for lk in leaks[:12]:
            print("  LEAK:", lk)
        return 4

    make_readonly(SNAP)
    make_readonly(PRIOR_OUT)
    make_readonly(REPAIR_OUT)
    print(f"SNAP70_DELTA2_OK sha_ok={ok_count} PYCACHE=0 BLIND_LEAKS=0 path={SNAP}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
