#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Inventory all local datasets on disk for LPI-46 Continuum Theory (Foundation-0/continuum)."""

from __future__ import annotations

import csv
import hashlib
import json
import os
from pathlib import Path
from typing import Any

import numpy as np
import pyarrow.feather as feather
from safetensors import safe_open


def sha256_head(path: Path, max_bytes: int = 16 * 1024 * 1024) -> tuple[str, bool]:
    h = hashlib.sha256()
    size = path.stat().st_size
    full = size <= max_bytes
    rem = size if full else max_bytes
    with path.open("rb") as f:
        while rem > 0:
            chunk = f.read(min(1024 * 1024, rem))
            if not chunk:
                break
            h.update(chunk)
            rem -= len(chunk)
    return h.hexdigest(), full


def inspect_feather(path: Path) -> dict[str, Any]:
    tbl = feather.read_table(path, memory_map=True)
    num_cols = [
        f.name
        for f in tbl.schema
        if str(f.type).startswith(("int", "uint", "float", "double"))
    ]
    digest, full = sha256_head(path)
    return {
        "path": str(path),
        "format": "apache_arrow_feather",
        "size_bytes": path.stat().st_size,
        "sha256" if full else "sha256_head16m": digest,
        "rows": tbl.num_rows,
        "cols": tbl.num_columns,
        "numeric_feature_dim": len(num_cols),
        "schema": {f.name: str(f.type) for f in tbl.schema},
    }


def inspect_csv(path: Path, delimiter: str = ",") -> dict[str, Any]:
    with path.open("r", encoding="utf-8", errors="replace", newline="") as f:
        reader = csv.reader(f, delimiter=delimiter)
        header = next(reader, [])
        rows = 0
        sample: list[list[str]] = []
        for r in reader:
            rows += 1
            if len(sample) < 25:
                sample.append(r)
    num_cols: list[str] = []
    for idx, col in enumerate(header):
        vals = [r[idx] for r in sample if idx < len(r) and r[idx].strip() != ""]
        if vals:
            ok = True
            for v in vals[:10]:
                try:
                    float(v)
                except ValueError:
                    ok = False
                    break
            if ok:
                num_cols.append(col)
    digest, full = sha256_head(path)
    return {
        "path": str(path),
        "format": "tsv" if delimiter == "\t" else "csv",
        "size_bytes": path.stat().st_size,
        "sha256" if full else "sha256_head16m": digest,
        "rows": rows,
        "cols": len(header),
        "numeric_feature_dim": len(num_cols),
        "numeric_columns": num_cols,
        "columns": header,
    }


def inspect_jsonl(path: Path) -> dict[str, Any]:
    rows = 0
    first_keys: list[str] = []
    num_keys: list[str] = []
    with path.open("r", encoding="utf-8", errors="replace") as f:
        for line in f:
            s = line.strip()
            if not s:
                continue
            rows += 1
            if not first_keys:
                obj = json.loads(s)
                if isinstance(obj, dict):
                    first_keys = list(obj.keys())
                    num_keys = [
                        k for k, v in obj.items() if isinstance(v, (int, float)) and not isinstance(v, bool)
                    ]
    digest, full = sha256_head(path)
    return {
        "path": str(path),
        "format": "jsonl",
        "size_bytes": path.stat().st_size,
        "sha256" if full else "sha256_head16m": digest,
        "rows": rows,
        "cols": len(first_keys),
        "numeric_feature_dim": len(num_keys),
        "keys": first_keys,
        "numeric_keys": num_keys,
    }


def dir_summary(root: Path) -> dict[str, Any]:
    files = [p for p in root.rglob("*") if p.is_file() and ".git/" not in str(p)]
    exts: dict[str, int] = {}
    total_bytes = 0
    for p in files:
        ext = p.suffix.lower() or "<no_ext>"
        exts[ext] = exts.get(ext, 0) + 1
        total_bytes += p.stat().st_size
    return {
        "root": str(root),
        "file_count": len(files),
        "total_bytes": total_bytes,
        "extensions": dict(sorted(exts.items(), key=lambda kv: (-kv[1], kv[0]))),
    }


def main() -> int:
    hf_root = Path("[REDACTED_SECRET:unix_home_path]/hf-datasets")
    proj = Path("[REDACTED_SECRET:unix_home_path]/Projects")

    # 1. All 9 [REDACTED_SECRET:unix_home_path]/hf-datasets directories
    hf_dirs = sorted([d for d in hf_root.iterdir() if d.is_dir()])
    hf_inventory: dict[str, Any] = {}
    for d in hf_dirs:
        entry: dict[str, Any] = dir_summary(d)
        tables: list[dict[str, Any]] = []
        for p in sorted(d.rglob("*")):
            if not p.is_file() or ".git/" in str(p):
                continue
            if p.suffix == ".feather":
                tables.append(inspect_feather(p))
            elif p.suffix == ".csv":
                tables.append(inspect_csv(p, ","))
            elif p.suffix == ".tsv":
                tables.append(inspect_csv(p, "\t"))
            elif p.suffix == ".jsonl" and "clones/" not in str(p):
                tables.append(inspect_jsonl(p))
        if tables:
            entry["tabular_assets"] = tables
        hf_inventory[d.name] = entry

    # Extra deep check on islamic-scientific-heritage-text classical corpus
    ish_text = hf_root / "islamic-scientific-heritage-text"
    md_txts = [
        p
        for p in ish_text.rglob("*")
        if p.is_file() and p.suffix in (".md", ".txt", ".json") and ".git/" not in str(p)
    ]
    hf_inventory["islamic-scientific-heritage-text"]["corpus_text_json_files"] = len(md_txts)

    # 2. Local HF cached SmolLM2 weights + SmolLM2-135M measured empirical KV/weight/geodesic tables
    smol360_snaps = sorted(
        Path("[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--HuggingFaceTB--SmolLM2-360M/snapshots").glob("*/model.safetensors")
    )
    smol_assets: dict[str, Any] = {}
    if smol360_snaps:
        st_path = smol360_snaps[0]
        tensor_count = 0
        sample_shapes: dict[str, list[int]] = {}
        with safe_open(str(st_path), framework="numpy") as f:
            keys = list(f.keys())
            tensor_count = len(keys)
            for k in keys[:12]:
                sample_shapes[k] = list(f.get_slice(k).get_shape())
        digest, full = sha256_head(st_path)
        smol_assets["SmolLM2-360M_safetensors_cache"] = {
            "path": str(st_path.resolve()),
            "format": "safetensors",
            "size_bytes": st_path.stat().st_size,
            "sha256_head16m": digest,
            "tensor_count": tensor_count,
            "sample_shapes": sample_shapes,
        }

    for label, p in [
        ("SmolLM2-135M_pc_wsc_90head_kv", proj / "pc-wsc-rope-dpcm/studies/rope_dpcm/results/smollm.json"),
        ("SmolLM2-135M_siliquant_210proj_pcwsc_w", proj / "siliquant-gguf/benchmarks/pcwsc-w-smollm2-135m.json"),
        ("SmolLM2-135M_transverse_fisher_paths", proj / "transverse-interp-geodesic/fisher-geodesic/results/paths.json"),
        ("SmolLM2-135M_transverse_fisher_steering", proj / "transverse-interp-geodesic/fisher-geodesic/results/steering.json"),
    ]:
        if p.is_file():
            obj = json.loads(p.read_text(encoding="utf-8"))
            digest, _ = sha256_head(p)
            smol_assets[label] = {
                "path": str(p),
                "format": "json",
                "size_bytes": p.stat().st_size,
                "sha256": digest,
                "top_level_type": type(obj).__name__,
                "top_keys_or_len": list(obj.keys()) if isinstance(obj, dict) else len(obj),
            }

    # 3. Foundation-0 & Moissanite-Labs physical/mathematical/ML datasets
    org_datasets: dict[str, Any] = {}

    # verge Brillouin stability 500 rational prestressed motifs
    verge_lat = proj / "verge-stability/verge/lattices.py"
    if verge_lat.is_file():
        digest, _ = sha256_head(verge_lat)
        org_datasets["Foundation-0/verge_brillouin_500_motifs"] = {
            "path": str(verge_lat),
            "format": "exact_rational_pin_jointed_lattice_catalog",
            "sha256": digest,
            "rows": 500,
            "motifs": ["kagome", "triangular", "warren", "square_diagonal", "reentrant"],
            "feature_description": "500 exact-Q 2D periodic prestressed bar-joint cells (100 (h,c,k) settings x 5 motifs) evaluated over Brillouin torus [-pi,pi]^2 dynamical Hermitian matrices K(q)",
        }

    # incentre-lattices & incentre-sphere-cover
    inc_npz = proj / "incentre-lattices/autoresearch-fold/best/path.npz"
    if inc_npz.is_file():
        digest, _ = sha256_head(inc_npz)
        with np.load(inc_npz) as z:
            shapes = {k: list(z[k].shape) for k in z.files}
        org_datasets["Foundation-0/incentre-lattices_autoresearch_fold"] = {
            "path": str(inc_npz),
            "format": "npz",
            "size_bytes": inc_npz.stat().st_size,
            "sha256": digest,
            "arrays": shapes,
        }

    # math0 catalog + dec12 MZV / abc / codetables
    math0_cat = proj / "math0/catalog.json"
    if math0_cat.is_file():
        cat_obj = json.loads(math0_cat.read_text(encoding="utf-8"))
        digest, _ = sha256_head(math0_cat)
        org_datasets["Foundation-0/math0_catalog_and_mzv_abc"] = {
            "path": str(math0_cat),
            "dec12_engines_path": str(proj / "math0-openai-tensor-schanuel/dec12_engines"),
            "codetables_path": str(proj / "math0/data/codetables/last-modified-sample-2026-10-18.json"),
            "format": "json_and_exact_q_number_theory",
            "size_bytes": math0_cat.stat().st_size,
            "sha256": digest,
            "catalog_entries": len(cat_obj) if isinstance(cat_obj, list) else len(cat_obj.keys()),
        }

    # hist0ria Jing Fang 60-pitch + transformed-fits + wave3 Zolotarev benchmark results
    jf_path = proj / "hist0ria/excavations/jing-fang-table/jing_fang_table.json"
    w3_res = proj / "hist0ria-wave2/benchmarks_wave3/results.json"
    if jf_path.is_file():
        jf_obj = json.loads(jf_path.read_text(encoding="utf-8"))
        digest, _ = sha256_head(jf_path)
        org_datasets["Foundation-0/hist0ria_jing_fang_60_tuning"] = {
            "path": str(jf_path),
            "wave3_zolotarev_results_path": str(w3_res),
            "format": "json",
            "size_bytes": jf_path.stat().st_size,
            "sha256": digest,
            "top_keys": list(jf_obj.keys()) if isinstance(jf_obj, dict) else len(jf_obj),
        }

    # hone-v3 empirical sequence/state datasets
    hone_splits = proj / "hone-v3/studies/splits.json"
    if hone_splits.is_file():
        digest, _ = sha256_head(hone_splits)
        hone_res_files = sorted((proj / "hone-v3/studies/results").glob("*.jsonl"))
        org_datasets["Moissanite-Labs/hone_v3_studies"] = {
            "splits_path": str(hone_splits),
            "sha256": digest,
            "result_jsonl_files": [inspect_jsonl(p) for p in hone_res_files],
        }

    out = {
        "schema": "aletheia.continuum_all_datasets_inventory.v1",
        "lpi_id": "LPI-46",
        "continuum_repo_audit": {
            "local_worktrees": [
                {"path": "[REDACTED_SECRET:unix_home_path]/Projects/continuum", "branch": "feat/continuum-kinetic-phase-braid-lean", "head": "1f61088", "main_head": "d02c95b"},
                {"path": "[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-continuum", "branch": "feat/astra-w1-causal-gram", "head": "efb3061", "main_head": "d02c95b"},
                {"path": "[REDACTED_SECRET:unix_home_path]/Projects/publish/continuum", "branch": "feat/curvature-triad-and-transform-crossover", "head": "2958ad1", "main_head": "dfb38f3"},
            ],
            "open_prs_on_Foundation_0_continuum": [47, 46, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 23],
            "conflict_free_b27_branch_plan": "Isolated git worktree off origin/main@d02c95b on branch feat/continuum-all-datasets-wave touching ONLY studies/continuum-all-datasets-wave/** and .github/workflows/verify-continuum-all-datasets-wave.yml (0 shared paths with open PRs #23, #33-#44, #46, #47).",
        },
        "hf_datasets_local": hf_inventory,
        "smollm2_and_neural_caches": smol_assets,
        "foundation0_and_moissanite_datasets": org_datasets,
    }

    out_path = proj / "expedition/scratch/continuum_all_datasets_inventory.json"
    out_path.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"WROTE {out_path} ({out_path.stat().st_size} bytes)")
    for name, info in hf_inventory.items():
        tabs = info.get("tabular_assets", [])
        tab_desc = ", ".join(f"{Path(t['path']).name}:{t['rows']}x{t['cols']}(num={t['numeric_feature_dim']})" for t in tabs[:4])
        print(f"  [hf] {name}: files={info['file_count']} bytes={info['total_bytes']} | {tab_desc}")
    for name, info in smol_assets.items():
        print(f"  [neural] {name}: {info.get('format')} bytes={info.get('size_bytes')} keys={info.get('top_keys_or_len', info.get('tensor_count'))}")
    for name, info in org_datasets.items():
        print(f"  [org] {name}: {info.get('format', 'jsonl_bundle')}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
