#!/usr/bin/env python3
import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

SNAP_DIR = Path.home() / ".cache" / "aletheia-snaps" / "sq177_audit"
TMP_COPY = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sq177_verify_tmp")

def run_cmd(cmd, cwd, env):
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    return p.returncode, p.stdout, p.stderr

def main():
    if TMP_COPY.exists():
        shutil.rmtree(TMP_COPY)
    shutil.copytree(SNAP_DIR, TMP_COPY)

    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["HF_HUB_OFFLINE"] = "1"

    study_dir = TMP_COPY / "studies" / "silinkling-3-0-compound"
    out = {}

    # 1. Run check.sh
    rc, so, se = run_cmd(["bash", "check.sh"], cwd=study_dir, env=env)
    out["check_sh"] = {"rc": rc, "stdout": so, "stderr": se}

    # 2. Explicit 3-mode parity on verify_silinkling3_receipts.py and test_mutants.py
    modes = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
    for script in ["python/verify_silinkling3_receipts.py", "python/test_mutants.py"]:
        outs = []
        errs = []
        rcs = []
        for m in modes:
            r, s, e = run_cmd(["python3"] + m + [script], cwd=study_dir, env=env)
            rcs.append(r)
            outs.append(s)
            errs.append(e)
        out[f"parity_{Path(script).stem}"] = {
            "rcs": rcs,
            "byte_identical": (outs[0] == outs[1] == outs[2]),
            "stdout_bytes": len(outs[0].encode("utf-8")),
            "stderr_bytes": [len(e.encode("utf-8")) for e in errs],
            "stdout_preview": outs[0],
        }

    # 3. Check SHA256SUMS coverage vs all files in study_dir
    sums_lines = [l.strip() for l in (study_dir / "SHA256SUMS").read_text().splitlines() if l.strip()]
    covered = set()
    for l in sums_lines:
        parts = l.split()
        covered.add(parts[-1].lstrip("./"))
    all_study_files = sorted(str(p.relative_to(study_dir)) for p in study_dir.rglob("*") if p.is_file())
    uncovered = sorted(set(all_study_files) - covered)
    out["sha256sums_coverage"] = {
        "entries": len(sums_lines),
        "all_study_files": all_study_files,
        "uncovered_in_study_dir": uncovered,
    }

    # 4. WEIGHTS=0 and __pycache__=0 check
    weight_exts = {".safetensors", ".bin", ".pt", ".pth", ".slqw", ".gguf", ".ckpt", ".onnx", ".npy", ".npz"}
    weight_files = [str(p.relative_to(TMP_COPY)) for p in TMP_COPY.rglob("*") if p.is_file() and p.suffix.lower() in weight_exts]
    pycache = [str(p.relative_to(TMP_COPY)) for p in TMP_COPY.rglob("*") if p.name == "__pycache__" or p.suffix == ".pyc"]
    out["weights_and_bytecode"] = {"weight_files": weight_files, "pycache": pycache}

    # 5. AST bare asserts across ALL .py files
    ast_res = {}
    for pf in sorted(TMP_COPY.rglob("*.py")):
        src = pf.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(pf))
        asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        ast_res[str(pf.relative_to(TMP_COPY))] = {"lines": len(src.splitlines()), "bare_asserts": asserts}
    out["ast_asserts"] = ast_res

    # 6. Hygiene & leak scan across ALL 18 snapshot files
    patterns = {
        "internal_ids": re.compile(r"\b(Track\s+S\d+|EXP-[A-Z0-9_-]+|LPI-[A-Z0-9_-]+|SOP-\d+|CS-\d+|AUDIT-[A-Z0-9_-]+|KG-[A-Z0-9_-]+|VIBE-E\d+)\b|#(45\d\d|7\d\d\d)\b"),
        "host_paths": re.compile(r"(/home/|/Users/|shahid|aletheia-snaps)", re.IGNORECASE),
        "secrets": re.compile(r"(ghp_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]+|hf_[A-Za-z0-9]{20,}|sk-[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|BEGIN [A-Z ]*PRIVATE KEY)"),
        "ai_vendors_clis": re.compile(r"\b(openai|anthropic|claude|gemini|mistral|codex|devin|opencode|commandcode|hermes|kaizen|swarm|aletheia|vibe)\b", re.IGNORECASE),
        "wc_priv": re.compile(r"(WC_PRIV|HOLD_PRIVATE_TOS)"),
        "todo_markers": re.compile(r"\b(TODO|FIXME|XXX|HACK)\b"),
    }
    hygiene_hits = {k: [] for k in patterns}
    for f in sorted(TMP_COPY.rglob("*")):
        if not f.is_file():
            continue
        rel = str(f.relative_to(TMP_COPY))
        txt = f.read_text(encoding="utf-8", errors="replace")
        for lineno, line in enumerate(txt.splitlines(), 1):
            for k, rx in patterns.items():
                for m in rx.finditer(line):
                    hygiene_hits[k].append(f"{rel}:{lineno}: {m.group(0)} | {line.strip()[:120]}")
    out["hygiene_hits"] = hygiene_hits

    # 7. NVML + PUE / Energy disclaimer scan across ALL files
    nvml_rx = re.compile(r"(nvml|energy_j_per_tok|energy_tok_per_j|energy_wh|power_w|watt|pue|uncontrollable variables|ambient temperature|fan curve|thermal state)", re.IGNORECASE)
    nvml_hits = []
    for f in sorted(TMP_COPY.rglob("*")):
        if not f.is_file():
            continue
        rel = str(f.relative_to(TMP_COPY))
        txt = f.read_text(encoding="utf-8", errors="replace")
        for lineno, line in enumerate(txt.splitlines(), 1):
            if nvml_rx.search(line):
                nvml_hits.append(f"{rel}:{lineno}: {line.strip()[:140]}")
    out["nvml_and_disclaimer_hits"] = nvml_hits

    # 8. Inspect receipt top-level keys and key metrics
    rdir = study_dir / "receipts"
    receipts_summary = {}
    for rf in sorted(rdir.glob("*.json")):
        d = json.loads(rf.read_text(encoding="utf-8"))
        receipts_summary[rf.name] = {
            "top_keys": sorted(d.keys()),
            "bytes": rf.stat().st_size,
        }
        # check nested telemetry/nvml keys anywhere in JSON
        def find_keys(obj, prefix=""):
            found = []
            if isinstance(obj, dict):
                for k, v in obj.items():
                    if any(t in k.lower() for t in ("nvml", "energy", "power", "watt", "temp", "disclaim", "pue", "gpu", "hardware", "device", "spend", "cost", "time", "wall")):
                        found.append((f"{prefix}.{k}" if prefix else k, v if not isinstance(v, (dict, list)) else type(v).__name__))
                    if isinstance(v, (dict, list)):
                        found.extend(find_keys(v, f"{prefix}.{k}" if prefix else k))
            elif isinstance(obj, list):
                for i, v in enumerate(obj[:3]):
                    found.extend(find_keys(v, f"{prefix}[{i}]"))
            return found
        receipts_summary[rf.name]["telemetry_like_keys"] = find_keys(d)
    out["receipts_summary"] = receipts_summary

    # Cleanup temp copy
    shutil.rmtree(TMP_COPY)
    print(json.dumps(out, indent=2))

if __name__ == "__main__":
    main()
