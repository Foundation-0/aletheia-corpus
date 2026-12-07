#!/usr/bin/env python3
"""Live Pure-Init Lean 4.36.0 + Hygiene + Internal-ID verifier for all 5 staged Wave A packages."""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

EXP = Path.home() / "Projects" / "expedition"
CONT = EXP / "publish" / "continuum-wave-a"
MATH0 = EXP / "publish" / "math0-wave-a"

PACKAGES = [
    ("series-parallel-resistance-lean", MATH0 / "packages" / "series-parallel-resistance-lean", "SeriesParallelResistance", 31, []),
    ("wall-breaker-adelic", CONT / "packages" / "wall-breaker-adelic", "WallBreakerA", 228, []),
    ("trig-creal", CONT / "packages" / "trig-creal", "TrigCReal", 702, []),
    ("coxeter-pi-dichotomy-nonade", CONT / "packages" / "coxeter-pi-dichotomy-nonade", "CoxeterPiDichotomy", 255, ["TrigCReal", "PiDichotomy"]),
    ("transverse-dag-theory", CONT / "packages" / "transverse-dag-theory", "TransverseDAG", 191, []),
]

FORBIDDEN_PAT = re.compile(
    r"Track\s+S[0-9]|track-s[0-9]|\bS2[4-9][0-9]\b|\bSTRIKE-[0-9]|\bEXP-Q[0-9]|"
    r"\bKG-[0-9]|\bKG_[0-9A-Za-z_]+|\bSOP-[0-9]|\bCS-[0-9]|\bAUDIT-[0-9]|"
    r"#[45][0-9]{3}|\bLOCK-C[0-9]|/ho" + r"me/|/Us" + r"ers/|/ro" + r"ot/|PREREG|expedition/track-"
)

ALLOWED_AXIOMS = {"propext", "Quot.sound"}


def check_hygiene_and_ids(pkg_dir: Path) -> list[str]:
    errs = []
    for p in sorted(pkg_dir.rglob("*")):
        rel = p.relative_to(pkg_dir).as_posix()
        if ".lake" in p.parts or "__pycache__" in p.parts or p.suffix in {".pyc", ".olean"}:
            errs.append(f"artifact_present:{rel}")
            continue
        if not p.is_file():
            continue
        raw = p.read_bytes()
        if b"\r" in raw:
            errs.append(f"crlf:{rel}")
        if raw.startswith(b"\x7fELF"):
            errs.append(f"elf:{rel}")
        txt = raw.decode("utf-8")
        for m in FORBIDDEN_PAT.finditer(txt):
            errs.append(f"forbidden_id:{rel}:{m.group(0)}")
    return errs


def verify_axioms_output(stdout: str, verify_lean: Path, expected_count: int) -> dict:
    listed = re.findall(r"#print axioms\s+(\S+)", verify_lean.read_text(encoding="utf-8"))
    if len(listed) != expected_count or len(set(listed)) != expected_count:
        raise RuntimeError(f"listed mismatch: {len(listed)} unique={len(set(listed))} want={expected_count}")
    seen = {}
    ax_counts = {"zero": 0, "propext": 0, "quot": 0, "both": 0}
    all_axioms = set()
    # Normalize Lean pretty-printer line wraps inside axiom lists
    joined_lines = []
    for raw_line in stdout.splitlines():
        if not raw_line.strip():
            continue
        if raw_line.startswith("'") or not joined_lines:
            joined_lines.append(raw_line.strip())
        else:
            joined_lines[-1] = joined_lines[-1] + " " + raw_line.strip()
    for line in joined_lines:
        m = re.match(r"^'([^']+)' (does not depend on any axioms|depends on axioms: \[(.*)\])$", line)
        if not m:
            raise RuntimeError(f"unparsed VerifyAxioms line: {line}")
        name = m.group(1)
        axs = set() if m.group(3) is None else {a.strip() for a in m.group(3).split(",") if a.strip()}
        if not (axs <= ALLOWED_AXIOMS):
            raise RuntimeError(f"DISALLOWED AXIOMS for {name}: {axs}")
        all_axioms |= axs
        seen[name] = axs
        if not axs:
            ax_counts["zero"] += 1
        elif axs == {"propext"}:
            ax_counts["propext"] += 1
        elif axs == {"Quot.sound"}:
            ax_counts["quot"] += 1
        else:
            ax_counts["both"] += 1
    if set(seen) != set(listed):
        raise RuntimeError(f"decl mismatch: seen={len(seen)} listed={len(listed)}")
    return {"count": len(seen), "axioms": sorted(all_axioms), "breakdown": ax_counts}


def main() -> None:
    tmp_root = Path(tempfile.mkdtemp(prefix="wave_a_live_"))
    try:
        # Copy sibling PiDichotomy for CoxeterPiDichotomy
        shutil.copytree(CONT / "packages" / "pi-packing-covering-dichotomy", tmp_root / "pi-packing-covering-dichotomy")
        for slug, src, lib, want_n, deps in PACKAGES:
            errs = check_hygiene_and_ids(src)
            if errs:
                raise RuntimeError(f"[{slug}] hygiene/ID errors: {errs[:10]}")
            shutil.copytree(src, tmp_root / slug)

        # Build PiDichotomy first (needed by coxeter-pi-dichotomy-nonade)
        print("Building sibling pi-packing-covering-dichotomy...", flush=True)
        r = subprocess.run(["lake", "build"], cwd=tmp_root / "pi-packing-covering-dichotomy", capture_output=True, text=True, timeout=300)
        if r.returncode != 0:
            raise RuntimeError(f"PiDichotomy build failed:\n{r.stdout}\n{r.stderr}")

        for slug, src, lib, want_n, deps in PACKAGES:
            pkg_tmp = tmp_root / slug
            env = dict(os.environ)
            env["CUDA_VISIBLE_DEVICES"] = ""
            env["PYTHONDONTWRITEBYTECODE"] = "1"

            print(f"Building {slug} ({lib})...", flush=True)
            b = subprocess.run(["lake", "build"], cwd=pkg_tmp, env=env, capture_output=True, text=True, timeout=600)
            if b.returncode != 0:
                raise RuntimeError(f"[{slug}] lake build FAILED (rc={b.returncode}):\n{b.stdout}\n{b.stderr}")
            if "warning:" in (b.stdout + b.stderr).lower():
                raise RuntimeError(f"[{slug}] WARNINGS in build:\n{b.stdout}\n{b.stderr}")

            v = subprocess.run(["lake", "env", "lean", "VerifyAxioms.lean"], cwd=pkg_tmp, env=env, capture_output=True, text=True, timeout=600)
            if v.returncode != 0:
                raise RuntimeError(f"[{slug}] VerifyAxioms FAILED (rc={v.returncode}):\n{v.stdout}\n{v.stderr}")
            if v.stderr.strip():
                raise RuntimeError(f"[{slug}] VerifyAxioms stderr: {v.stderr.strip()[:200]}")

            info = verify_axioms_output(v.stdout, pkg_tmp / "VerifyAxioms.lean", want_n)
            print(f"  PASS {slug}: {info['count']}/{want_n} decls, axioms={info['axioms']}, breakdown={info['breakdown']}", flush=True)

        # Also run S256 Python 3-mode test suite
        spr_test = MATH0 / "packages" / "series-parallel-resistance-lean" / "test_series_parallel_resistance.py"
        print("Running test_series_parallel_resistance.py in 3x isolated modes...", flush=True)
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            t = subprocess.run([sys.executable] + flags + [str(spr_test)], capture_output=True, text=True, timeout=300)
            if t.returncode != 0:
                raise RuntimeError(f"test_series_parallel_resistance.py {flags} FAILED:\n{t.stdout}\n{t.stderr}")
        print("  PASS test_series_parallel_resistance.py (3/3 isolated modes)", flush=True)
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)
    print("ALL 5 WAVE A PACKAGES VERIFIED LIVE ON PURE-INIT LEAN 4.36.0!")


if __name__ == "__main__":
    main()
