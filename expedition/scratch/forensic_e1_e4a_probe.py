#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Forensic probe of E1 5% gap, 2-WL vs 4-node critical-pair diamond, and E4a=0.1083."""

from __future__ import annotations

import json
import os
from pathlib import Path
import sys

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["HF_HUB_OFFLINE"] = "1"

CAELIS_V1_DIR = Path.home() / "Projects" / "expedition" / "studies" / "caelis-v1"
sys.path.insert(0, str(CAELIS_V1_DIR))

import numpy as np
import torch
from caelis.benchmarks import (
    CaelisBenchmarkWrapper,
    E1_POOLS,
    generate_task_dataset,
    magma_classify_exact,
    set_all_seeds,
    train_and_eval_model,
)
from caelis.configuration_caelis import CaelisConfig
from caelis.modeling_caelis import CaelisModel


def wl_color_refinement_2wl(tbl: tuple[tuple[int, ...], ...], n_rounds: int = 3) -> tuple[int, ...]:
    """Compute exact 2-WL (3-body triangle) canonical signature on the 16-triple relational graph."""
    triples = [(i, j, tbl[i][j]) for i in range(4) for j in range(4)]
    n = 16
    # Edge color for (t, u): 9-bit mask of st[a_i] == su[b_i] + diagonal bit
    colors: dict[tuple[int, int], object] = {}
    for t in range(n):
        for u in range(n):
            mask = tuple(1 if triples[t][a] == triples[u][b] else 0 for a in range(3) for b in range(3))
            colors[(t, u)] = (1 if t == u else 0, mask)
    palette = {c: idx for idx, c in enumerate(sorted(set(colors.values())))}
    cmat = [[palette[colors[(t, u)]] for u in range(n)] for t in range(n)]

    for _ in range(n_rounds):
        nxt: dict[tuple[int, int], object] = {}
        for t in range(n):
            for u in range(n):
                tri_multiset = tuple(sorted((cmat[t][k], cmat[k][u], cmat[u][k], cmat[k][t]) for k in range(n)))
                nxt[(t, u)] = (cmat[t][u], tri_multiset)
        pal = {c: idx for idx, c in enumerate(sorted(set(nxt.values())))}
        cmat = [[pal[nxt[(t, u)]] for u in range(n)] for t in range(n)]
    # Wait: canonicalize palette across graphs! Instead return actual nested structure at depth 1 & 2!
    return ()


def depth_k_wl_signature(tbl: tuple[tuple[int, ...], ...], depth: int) -> object:
    """Graph-independent canonical 2-WL tree multiset signature at exact depth."""
    triples = [(i, j, tbl[i][j]) for i in range(4) for j in range(4)]
    n = 16
    cur: list[list[object]] = []
    for t in range(n):
        row: list[object] = []
        for u in range(n):
            mask = tuple(1 if triples[t][a] == triples[u][b] else 0 for a in range(3) for b in range(3))
            row.append((1 if t == u else 0, mask))
        cur.append(row)
    for _ in range(depth):
        nxt: list[list[object]] = []
        for t in range(n):
            row = []
            for u in range(n):
                ms = tuple(sorted((cur[t][k], cur[k][u], cur[k][t], cur[u][k]) for k in range(n)))
                row.append((cur[t][u], ms))
            nxt.append(row)
        cur = nxt
    return tuple(sorted(cur[t][u] for t in range(n) for u in range(n)))


def depth1_1wl_signature(tbl: tuple[tuple[int, ...], ...], depth: int = 2) -> object:
    """Graph-independent 1-WL (pairwise node message passing) signature."""
    triples = [(i, j, tbl[i][j]) for i in range(4) for j in range(4)]
    n = 16
    edge = [[tuple(1 if triples[t][a] == triples[u][b] else 0 for a in range(3) for b in range(3)) for u in range(n)] for t in range(n)]
    node = [tuple(1 if triples[t][a] == triples[t][b] else 0 for a, b in ((0, 1), (0, 2), (1, 2))) for t in range(n)]
    for _ in range(depth):
        node = [tuple(sorted((edge[t][u], node[u]) for u in range(n))) for t in range(n)]
    return tuple(sorted(node))


def check_wl_collisions() -> dict[str, object]:
    pool_sizes = {str(c): len(E1_POOLS[c]) for c in range(4)}
    sig_1wl: dict[object, set[int]] = {}
    sig_2wl_d1: dict[object, set[int]] = {}
    sig_2wl_d2: dict[object, set[int]] = {}
    for cls in range(4):
        for tbl in E1_POOLS[cls]:
            s1 = depth1_1wl_signature(tbl, depth=2)
            sig_1wl.setdefault(s1, set()).add(cls)
            sd1 = depth_k_wl_signature(tbl, depth=1)
            sig_2wl_d1.setdefault(sd1, set()).add(cls)
            sd2 = depth_k_wl_signature(tbl, depth=2)
            sig_2wl_d2.setdefault(sd2, set()).add(cls)
    return {
        "pool_sizes": pool_sizes,
        "1wl_d2_cross_class_collisions": sum(1 for v in sig_1wl.values() if len(v) > 1),
        "1wl_d2_unique_sigs": len(sig_1wl),
        "2wl_d1_cross_class_collisions": sum(1 for v in sig_2wl_d1.values() if len(v) > 1),
        "2wl_d1_unique_sigs": len(sig_2wl_d1),
        "2wl_d2_cross_class_collisions": sum(1 for v in sig_2wl_d2.values() if len(v) > 1),
        "2wl_d2_unique_sigs": len(sig_2wl_d2),
    }


def check_single_2hop_without_cancellativity() -> dict[str, object]:
    """Check whether 1-step existential 2-hop (as in Layer 0) has cross-class collisions on ALL 4^16 or pool magmas."""
    # Also check explicit non-cancellative pair for 1-step triangle without 2nd hop!
    sig_1hop_tri: dict[object, list[tuple[int, tuple[tuple[int, ...], ...]]]] = {}
    for cls in range(4):
        for tbl in E1_POOLS[cls]:
            # Only outgoing + shs + sht boolean existential (saturated) 2-hop!
            triples = [(i, j, tbl[i][j]) for i in range(4) for j in range(4)]
            n = 16
            e = np.zeros((n, n, 9), dtype=np.int32)
            for t in range(n):
                for u in range(n):
                    idx = 0
                    for a in range(3):
                        for b in range(3):
                            if triples[t][a] == triples[u][b]:
                                e[t, u, idx] = 1
                            idx += 1
            # Boolean existential 2-hop: exists k s.t. e[t,k,p] & e[k,u,q]
            e_flat = e.reshape(n, n, 9)
            c_out = (np.einsum("tkp,kuq->tupq", e_flat, e_flat) > 0).astype(np.int32).reshape(n, n, 81)
            c_shs = (np.einsum("ktp,kuq->tupq", e_flat, e_flat) > 0).astype(np.int32).reshape(n, n, 81)
            c_sht = (np.einsum("tkp,ukq->tupq", e_flat, e_flat) > 0).astype(np.int32).reshape(n, n, 81)
            full = np.concatenate([e_flat, c_out, c_shs, c_sht], axis=-1)
            # Global pooled mean + max over pairs (like readout without 2nd hop!)
            pooled_sig = (tuple(full.sum(axis=(0, 1)).tolist()), tuple(full.max(axis=(0, 1)).tolist()))
            sig_1hop_tri.setdefault(pooled_sig, []).append((cls, tbl))
    collisions = {
        k: set(c for c, _ in v)
        for k, v in sig_1hop_tri.items()
        if len(set(c for c, _ in v)) > 1
    }
    examples = []
    for k, v in sig_1hop_tri.items():
        classes = sorted(set(c for c, _ in v))
        if len(classes) > 1 and len(examples) < 3:
            by_c = {}
            for c, tbl in v:
                if c not in by_c:
                    by_c[c] = tbl
            examples.append({"classes": classes, "tables": {str(c): by_c[c] for c in classes}})
    return {
        "boolean_ex2hop_pooled_collisions": len(collisions),
        "collision_examples": examples,
    }


def check_e4a_cluster_derangement() -> dict[str, object]:
    """Reproduce E4a=0.10833333 on CPU smoke config and inspect contingency table across shuffle seeds."""
    # Look at cpu_smoke_results.json: E1 ood_acc = 0.95 = 38/40 or 114/120, E4a ood_acc = 0.10833333 = 13/120, val_id_acc = 0.08333333 = 4/48!
    # Check n_train=240, n_val=48, n_ood=120 on E2 or E3 or E1!
    cfg = CaelisConfig(d_model=64, d_edge=32, n_layers=2, n_heads=4, d_ff=128)
    found: dict[str, object] = {}
    for task in ("E2", "E3", "E1"):
        for n_tr in (160, 192, 240, 256, 320):
            ds = generate_task_dataset(task, n_train=n_tr, n_val=48, n_ood=120, data_seed=202612)
            set_all_seeds(101)
            y_true = ds["train"]["y"].clone()
            # In train_and_eval_model: set_all_seeds(seed) is called, then model.to(dev), AdamW, scheduler, then perm_lbl = torch.randperm(n_train)!
            m_tmp = CaelisBenchmarkWrapper(CaelisModel(cfg))
            set_all_seeds(101)
            _ = torch.optim.AdamW(m_tmp.parameters(), lr=3e-3)
            perm_lbl = torch.randperm(n_tr)
            y_shuf = y_true[perm_lbl]
            mat = [[int(((y_true == c) & (y_shuf == l)).sum().item()) for l in range(4)] for c in range(4)]
            diag_winners = sum(1 for c in range(4) if int(np.argmax(mat[c])) == c)
            found[f"{task}_ntr{n_tr}"] = {"contingency": mat, "argmax_per_true_class": [int(np.argmax(mat[c])) for c in range(4)], "fixed_points": diag_winners}

    # Run actual fast E4a across 8 shuffle seeds on E2 (n_train=240, n_val=48, n_ood=120, epochs=15)
    ds_e2 = generate_task_dataset("E2", n_train=240, n_val=48, n_ood=120, data_seed=202612)
    seed_accs = []
    for s in (101, 102, 103, 104, 105, 106, 107, 108):
        set_all_seeds(s)
        cm = CaelisBenchmarkWrapper(CaelisModel(cfg))
        r = train_and_eval_model(cm, ds_e2, epochs=15, batch_size=32, lr=3e-3, use_orbit_reg=True, seed=s, device="cpu", shuffle_train_labels=True)
        seed_accs.append({"seed": s, "ood_acc": round(r["ood_acc"], 6), "val_id_acc": round(r["val_id_acc"], 6)})
    mean_null = float(np.mean([x["ood_acc"] for x in seed_accs]))
    min_null = float(np.min([x["ood_acc"] for x in seed_accs]))
    max_null = float(np.max([x["ood_acc"] for x in seed_accs]))
    return {
        "contingencies_seed101": found,
        "e2_8seed_shuffled_null": seed_accs,
        "mean_ood_null_8seed": round(mean_null, 6),
        "min_ood_null_8seed": round(min_null, 6),
        "max_ood_null_8seed": round(max_null, 6),
    }


if __name__ == "__main__":
    out = {
        "wl_analysis": check_wl_collisions(),
        "ex2hop_pooled_analysis": check_single_2hop_without_cancellativity(),
        "e4a_analysis": check_e4a_cluster_derangement(),
    }
    print(json.dumps(out, indent=2, sort_keys=True))
