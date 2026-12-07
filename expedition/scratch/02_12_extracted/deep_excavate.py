#!/usr/bin/env python3
"""Deep extractor for Mritunjay PDF text, NeuroStimEnv zip metadata, and isp-hilbert-spaces Lean audit."""
from __future__ import annotations

import json
import os
import re
import urllib.request
import zipfile
from pathlib import Path

DATA_DIR = Path("[REDACTED_SECRET:unix_home_path]/Documents/aletheia/02-12")
OUT_DIR = Path(os.environ["HOME"]) / "Projects/expedition/scratch/02_12_extracted"


def analyze_mritunjay() -> None:
    txt = (OUT_DIR / "Mritunjay_princeton_0181D_15427.txt").read_text(encoding="utf-8", errors="replace")
    lines = txt.splitlines()
    # Extract URLs / GitHub / Zenodo / DOI / arXiv references
    urls = sorted(set(re.findall(r"https?://[^\s\)\]>\"']+", txt)))
    githubs = sorted(set(re.findall(r"github\.com/[A-Za-z0-9_.\-/]+", txt, re.I)))
    dois = sorted(set(re.findall(r"10\.\d{4,9}/[^\s\)\],;\"']+", txt)))
    # Find Chapter headings and major sections
    chap_lines = []
    for idx, ln in enumerate(lines, 1):
        s = ln.strip()
        if re.match(r"^(Chapter\s+\d+|Appendix\s+[A-Z]|Abstract|Acknowledgements|Contents|Bibliography|References|\d+\.\d+\s+[A-Z])", s):
            chap_lines.append((idx, s[:140]))
    # Search for mathematical / ML / physics keywords
    kw_counts = {}
    for kw in (
        "Riemann", "zeta", "theta", "Hilbert", "invariant subspace", "MIND", "3D-MIND",
        "electrode", "MEA", "neuromorphic", "organoid", "neuron", "synap", "spike",
        "reservoir", "CMOS", "microfluid", "impedance", "MEMS", "silicon", "graph",
        "connectome", "STDP", "Hodgkin", "Hebbian", "Lean", "theorem", "lemma",
    ):
        kw_counts[kw] = len(re.findall(re.escape(kw), txt, re.I))
    summary = {
        "total_lines": len(lines),
        "total_chars": len(txt),
        "urls": urls[:50],
        "github_refs": githubs[:30],
        "doi_count": len(dois),
        "keyword_counts": kw_counts,
        "structure_markers": chap_lines[:150],
    }
    (OUT_DIR / "mritunjay_analysis.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print("MRITUNJAY_OK lines=", len(lines), "markers=", len(chap_lines), "urls=", len(urls))


def analyze_zip_metadata() -> None:
    zpath = DATA_DIR / "neurostimenv-casestudy-data.zip"
    previews = {}
    with zipfile.ZipFile(zpath, "r") as zf:
        infos = zf.infolist()
        # Group all non-csv small files
        non_csv = [i for i in infos if not i.is_dir() and Path(i.filename).suffix.lower() in {".yaml", ".txt", ".log", ".opt", ".geo"}]
        for i in non_csv[:30]:
            try:
                raw = zf.read(i.filename).decode("utf-8", errors="replace")
                previews[i.filename] = {"size": i.file_size, "head": raw[:1500]}
            except Exception as exc:
                previews[i.filename] = {"size": i.file_size, "error": str(exc)}
        # Sample 1 csv from each subfolder
        seen_folders = set()
        csv_samples = {}
        for i in infos:
            if not i.is_dir() and i.filename.endswith(".csv"):
                folder = str(Path(i.filename).parent)
                if folder not in seen_folders:
                    seen_folders.add(folder)
                    with zf.open(i.filename) as f:
                        head = f.read(1200).decode("utf-8", errors="replace")
                    csv_samples[i.filename] = {"size": i.file_size, "head": head}
        # List all files under data/pre-calculated and data/simnibs_ts_calculations top level
        precalc = [(i.filename, i.file_size) for i in infos if i.filename.startswith("data/pre-calculated/")]
        sim_dirs = sorted(set("/".join(i.filename.split("/")[:3]) for i in infos if i.filename.startswith("data/simnibs_ts_calculations/")))
        bandit_dirs = sorted(set("/".join(i.filename.split("/")[:3]) for i in infos if i.filename.startswith("data/bandit/")))
    out = {
        "pre_calculated_files": precalc,
        "simnibs_subfolders": sim_dirs,
        "bandit_subfolders": bandit_dirs,
        "csv_folder_samples": csv_samples,
        "text_meta_previews": previews,
    }
    (OUT_DIR / "neurostimenv_metadata_details.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("ZIP_META_OK precalc=", len(precalc), "sim_dirs=", len(sim_dirs), "csv_folders=", len(csv_samples))


def fetch_and_audit_isp() -> None:
    isp_dir = OUT_DIR / "isp_hilbert_spaces"
    isp_dir.mkdir(parents=True, exist_ok=True)
    files = [
        "Challenge.lean",
        "DEVIATIONS.md",
        "Minimal.lean",
        "Minimal/Blocks.lean",
        "Minimal/Construction.lean",
        "Minimal/Lemma1.lean",
        "Minimal/Lemma2.lean",
        "Minimal/Lemma2Reach.lean",
        "Minimal/Lemma2Setup.lean",
        "Minimal/Lemma2Split.lean",
        "Minimal/Limit.lean",
        "Minimal/Main.lean",
        "Minimal/Slots.lean",
        "Minimal/Tower.lean",
        "NOTICE",
        "Solution.lean",
        "Statement.lean",
        "comparator.json",
        "lake-manifest.json",
        "lakefile.toml",
        "lean-toolchain",
        "paper.tex",
        "scripts/PrintAxioms.lean",
    ]
    base = "https://raw.githubusercontent.com/anthropics/formal-math/main/isp-hilbert-spaces/"
    lean_audit = {}
    total_lean_lines = 0
    for rel in files:
        dest = isp_dir / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists():
            req = urllib.request.Request(base + rel, headers={"User-Agent": "aletheia-excavator"})
            with urllib.request.urlopen(req, timeout=20) as resp:
                dest.write_bytes(resp.read())
        if rel.endswith(".lean"):
            src = dest.read_text(encoding="utf-8", errors="replace")
            lines = src.splitlines()
            total_lean_lines += len(lines)
            # Strip line comments (-- ...) and simple block comments for rough audit
            no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
            code_lines = [re.sub(r"--.*$", "", ln) for ln in no_block.splitlines()]
            code = "\n".join(code_lines)
            imports = [ln.strip() for ln in lines if ln.strip().startswith("import ")]
            decls = re.findall(r"^\s*(?:private\s+|protected\s+)?(theorem|lemma|def|abbrev|structure|class|inductive|axiom|opaque)\s+([A-Za-z0-9_.'₀-₉ℓ]+)", code, re.M)
            hits = {
                "sorry": len(re.findall(r"\bsorry\b", code)),
                "admit": len(re.findall(r"\badmit\b", code)),
                "axiom": len(re.findall(r"^\s*axiom\b", code, re.M)),
                "native_decide": len(re.findall(r"\bnative_decide\b", code)),
                "unsafe": len(re.findall(r"\bunsafe\b", code)),
                "implemented_by": len(re.findall(r"implemented_by", code)),
                "Classical": len(re.findall(r"\bClassical\b", code)),
                "choice": len(re.findall(r"\bchoice\b|\bchoose\b", code)),
            }
            lean_audit[rel] = {
                "lines": len(lines),
                "bytes": len(src),
                "imports": imports,
                "decl_count": len(decls),
                "top_decls": [f"{k} {n}" for k, n in decls[:30]],
                "audit_hits": hits,
            }
    summary = {
        "total_lean_files": len(lean_audit),
        "total_lean_lines": total_lean_lines,
        "files": lean_audit,
    }
    (OUT_DIR / "isp_lean_audit.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print("ISP_AUDIT_OK files=", len(lean_audit), "total_lean_lines=", total_lean_lines)


if __name__ == "__main__":
    analyze_mritunjay()
    analyze_zip_metadata()
    fetch_and_audit_isp()
