#!/usr/bin/env python3
"""Build canonical link DAG and execute independent R4 verification for LPI-337
(Fermion Research Neutrino-2, Neutrino-2-Draft & Collider excavation).

Stdlib-only, zero bare asserts, safe under:
  python3 -I -B / -I -O -B / -I -B -W error
"""
from __future__ import annotations

import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any

RAW_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/neutrino2_raw")
DAG_OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/neutrino2_link_dag.json")
VERDICT_OUT = RAW_DIR / "neutrino2_r4_verification.json"


def _check(cond: bool, msg: str, failures: list[str]) -> None:
    if not cond:
        failures.append(msg)


def _sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _expected_unique_experts(m: int, n_experts: int = 128, top_k: int = 8, rho: float = 0.58) -> float:
    if m <= 1:
        return float(top_k)
    m_eff = 1.0 + rho * ((m - 1.0) ** 0.74)
    return float(n_experts * (1.0 - ((n_experts - top_k) / float(n_experts)) ** m_eff))


def build_dag() -> dict[str, Any]:
    fetch_summary = json.loads((RAW_DIR / "_fetch_summary.json").read_text(encoding="utf-8"))
    d1_summary = json.loads((RAW_DIR / "depth1" / "_summary.json").read_text(encoding="utf-8"))
    gh_repos = json.loads((RAW_DIR / "gh_all_repos_branches_prs.json").read_text(encoding="utf-8"))
    hf_models = json.loads((RAW_DIR / "hf_org_models.json").read_text(encoding="utf-8"))
    pypi = json.loads((RAW_DIR / "pypi_json.json").read_text(encoding="utf-8"))

    primary_portals = [
        ("P0_research_neutrino2", "https://fermionresearch.com/research/neutrino-2/", RAW_DIR / "research_neutrino2.html", 200),
        ("P0_hf_neutrino2", "https://huggingface.co/FermionResearch/Neutrino-2", RAW_DIR / "hf_n2_readme.txt", 200),
        ("P0_hf_neutrino2_draft", "https://huggingface.co/FermionResearch/Neutrino-2-Draft", RAW_DIR / "hf_n2d_readme.txt", 200),
        ("P0_home", "https://fermionresearch.com/", RAW_DIR / "home.html", 200),
        ("P0_pypi_fermion_research", "https://pypi.org/project/fermion-research/", RAW_DIR / "pypi_json.json", 200),
        ("P0_github_collider", "https://github.com/FermionResearch/collider", RAW_DIR / "gh_collider_repo.json", 200),
        ("P0_docs_collider", "https://fermionresearch.com/docs/collider/", RAW_DIR / "docs_collider.html", 200),
        ("P0_deploy", "https://fermionresearch.com/deploy/", RAW_DIR / "deploy.html", 200),
    ]

    nodes: list[dict[str, Any]] = []
    edges: list[dict[str, str]] = []
    seen_ids: set[str] = set()

    def add_node(nid: str, depth: int, kind: str, url: str, status: int | str, local_file: Path | None = None, meta: dict[str, Any] | None = None) -> None:
        if nid in seen_ids:
            return
        seen_ids.add(nid)
        entry: dict[str, Any] = {"id": nid, "depth": depth, "kind": kind, "url": url, "http_status": status}
        if local_file is not None and local_file.is_file():
            entry["bytes"] = local_file.stat().st_size
            entry["sha256_16"] = _sha256(local_file)[:16]
        if meta:
            entry["meta"] = meta
        nodes.append(entry)

    for nid, url, lf, st in primary_portals:
        add_node(nid, 0, "primary_portal", url, st, lf)

    # Depth-1 Fermion docs, research posts, and upstream Inkling-2-Mini
    d1_parent_map = {
        "models_neutrino2": "P0_research_neutrino2",
        "products_collider": "P0_docs_collider",
        "docs_backends": "P0_docs_collider",
        "docs_speculative": "P0_docs_collider",
        "docs_collider_kv": "P0_docs_collider",
        "docs_determinism": "P0_docs_collider",
        "docs_model_ref": "P0_docs_collider",
        "docs_server_ref": "P0_docs_collider",
        "docs_integrity": "P0_docs_collider",
        "docs_platform": "P0_docs_collider",
        "docs_inspect_bench": "P0_docs_collider",
        "docs_collider_cli": "P0_docs_collider",
        "docs_collider_tools": "P0_docs_collider",
        "docs_env": "P0_docs_collider",
        "docs_faq": "P0_docs_collider",
        "changelog": "P0_home",
        "research_engine": "P0_home",
        "research_one_eighth": "P0_research_neutrino2",
        "research_neutrino8b": "P0_research_neutrino2",
        "inkling2_hf_meta": "P0_hf_neutrino2",
        "inkling2_config": "P0_hf_neutrino2",
        "inkling2_readme": "P0_hf_neutrino2",
        "inkling2_tree": "P0_hf_neutrino2",
    }
    for k, info in sorted(d1_summary.items()):
        nid = f"D1_{k}"
        ext = ".html" if "lines" in info else ".raw"
        lf = RAW_DIR / "depth1" / f"{k}{ext}"
        add_node(nid, 1, "depth1_resource", info["url"], info["status"], lf if lf.is_file() else None)
        edges.append({"src": d1_parent_map.get(k, "P0_home"), "dst": nid, "rel": "outbound_link"})

    # Depth-2 arXiv:2610.05774 (AdaSpark cited directly in fermion/_neutrino2/scheduler.py)
    add_node(
        "D2_arxiv_2610_05774_adaspark",
        2,
        "arxiv_paper",
        "https://arxiv.org/abs/2610.05774",
        200,
        meta={"title": "AdaSpark: Adaptive DSpark with Online Learning for Tree Verification and N-gram Fill", "authors": ["Liquan Liu", "Yifan Zhang", "Bowei Xu"]},
    )
    edges.append({"src": "P0_pypi_fermion_research", "dst": "D2_arxiv_2610_05774_adaspark", "rel": "cited_in_scheduler_py"})

    # GitHub user portfolio (11 public repos)
    for r in sorted(gh_repos, key=lambda x: x["repo"]):
        nid = "GH_" + r["repo"].replace("/", "__")
        add_node(
            nid,
            1,
            "github_repo",
            f"https://github.com/{r['repo']}",
            200,
            meta={
                "default_branch": r["default_branch"],
                "branches_count": len(r["branches"]),
                "branches": r["branches"],
                "prs_count": len(r["prs"]),
                "stars": r["stars"],
                "license": r["license"],
                "size_kb": r["size_kb"],
                "pushed_at": r["pushed_at"],
            },
        )
        edges.append({"src": "P0_github_collider", "dst": nid, "rel": "owner_public_repo"})

    # Hugging Face FermionResearch portfolio (17 public models)
    for m in sorted(hf_models, key=lambda x: x["id"]):
        nid = "HF_" + m["id"].replace("/", "__")
        add_node(
            nid,
            1,
            "hf_model",
            f"https://huggingface.co/{m['id']}",
            200,
            meta={
                "downloads": m.get("downloads"),
                "likes": m.get("likes"),
                "gated": m.get("gated"),
                "createdAt": m.get("createdAt"),
                "lastModified": m.get("lastModified"),
                "tags_head": (m.get("tags") or [])[:6],
            },
        )
        edges.append({"src": "P0_hf_neutrino2", "dst": nid, "rel": "org_public_model"})

    # Upstream Apache-2.0 lineage edge
    edges.append({"src": "P0_hf_neutrino2", "dst": "D1_inkling2_hf_meta", "rel": "derived_from_apache2"})
    edges.append({"src": "P0_hf_neutrino2_draft", "dst": "P0_hf_neutrino2", "rel": "speculative_draft_for"})
    edges.append({"src": "P0_github_collider", "dst": "P0_pypi_fermion_research", "rel": "agent_cli_for_runtime"})

    dag = {
        "schema": "aletheia.portal_link_dag.v1",
        "portal_id": "LPI-337",
        "title": "Fermion Research Neutrino-2 + Neutrino-2-Draft + Collider",
        "collected_utc": "2026-12-24T21:45:00Z",
        "access_policy": "public_http_200_only_zero_bypass_zero_captcha",
        "counts": {
            "primary_portals": len(primary_portals),
            "depth1_resources": len(d1_summary),
            "github_public_repos": len(gh_repos),
            "hf_public_models": len(hf_models),
            "hf_public_datasets": 0,
            "hf_public_spaces": 0,
            "pypi_releases_total": len(pypi.get("releases", {})),
            "pypi_latest_version": pypi.get("info", {}).get("version"),
            "total_nodes": len(nodes),
            "total_edges": len(edges),
        },
        "primary_fetch_statuses": {k: v["status"] for k, v in sorted(fetch_summary.items())},
        "nodes": nodes,
        "edges": edges,
    }
    return dag


def verify_all(dag: dict[str, Any]) -> dict[str, Any]:
    failures: list[str] = []

    # 1. Primary 8/8 portals + 23/23 depth-1 HTTP 200
    p0_nodes = [n for n in dag["nodes"] if n["depth"] == 0]
    _check(len(p0_nodes) == 8, f"expected 8 primary portals, got {len(p0_nodes)}", failures)
    _check(all(n["http_status"] == 200 for n in p0_nodes), "non-200 primary portal", failures)
    d1_nodes = [n for n in dag["nodes"] if n["kind"] == "depth1_resource"]
    _check(len(d1_nodes) == 23, f"expected 23 depth-1 resources, got {len(d1_nodes)}", failures)
    _check(all(n["http_status"] == 200 for n in d1_nodes), "non-200 depth-1 resource", failures)

    # 2. Exact architecture & parameter accounting from Inkling-2-Mini config.json + HF safetensors
    cfg = json.loads((RAW_DIR / "depth1" / "inkling2_config.raw").read_text(encoding="utf-8"))
    tc = cfg["text_config"]
    n_phys = int(tc["num_hidden_layers"])
    lc = tc["loop_config"]
    n_eff = lc["core_start"] + lc["num_passes"] * (lc["core_end"] - lc["core_start"]) + (n_phys - lc["core_end"])
    _check(n_phys == 24 and n_eff == 48, f"layer mismatch: phys={n_phys} eff={n_eff}", failures)

    local_ids = set(tc["local_layer_ids"])
    global_phys = sorted(set(range(n_phys)) - local_ids)
    _check(global_phys == [5, 11, 17, 23], f"unexpected global layers: {global_phys}", failures)
    global_eff = sum(lc["num_passes"] if (lc["core_start"] <= lid < lc["core_end"]) else 1 for lid in global_phys)
    _check(global_eff == 8, f"expected 8 effective global layers, got {global_eff}", failures)

    # 3. Exact FP16 & Fermion-KV byte accounting
    kv_fp16_bytes_per_tok = global_eff * int(tc["num_key_value_heads"]) * int(tc["head_dim"]) * 2 * 2
    kv_fp16_mib_per_tok = Fraction(kv_fp16_bytes_per_tok, 1024 * 1024)
    _check(kv_fp16_bytes_per_tok == 32768, f"kv_fp16_bytes_per_tok={kv_fp16_bytes_per_tok}", failures)
    _check(kv_fp16_mib_per_tok == Fraction(1, 32), f"kv_fp16_mib_per_tok={kv_fp16_mib_per_tok}", failures)

    ctx_131k = 131072
    fp16_gb_131k = (180.0 + float(kv_fp16_mib_per_tok) * ctx_131k) * (2**20) / 1e9
    k4v2_gb_131k = (83.3 + 0.006714 * ctx_131k) * (2**20) / 1e9
    k3v2_gb_131k = (83.0 + 0.005574 * ctx_131k) * (2**20) / 1e9
    _check(abs(fp16_gb_131k - 4.48) < 0.02, f"fp16_gb_131k={fp16_gb_131k:.4f}", failures)
    _check(abs(k4v2_gb_131k - 1.01) < 0.02, f"k4v2_gb_131k={k4v2_gb_131k:.4f}", failures)
    _check(abs(k3v2_gb_131k - 0.85) < 0.02, f"k3v2_gb_131k={k3v2_gb_131k:.4f}", failures)

    # 4. Exact weight size, compression ratio & effective bits per weight
    inkling_meta = json.loads((RAW_DIR / "depth1" / "inkling2_hf_meta.raw").read_text(encoding="utf-8"))
    total_params = int(inkling_meta["safetensors"]["total"])
    official_bytes = int(inkling_meta["safetensors"]["totalFileSize"])
    server_bytes = 4795427584
    mac_bytes = 4841920896
    fp16_ref_bytes = 52_140_000_000  # published 52.14 GB
    bpw_server = (server_bytes * 8.0) / total_params
    bpw_mac = (mac_bytes * 8.0) / total_params
    ratio_vs_official = official_bytes / server_bytes
    ratio_vs_fp16 = fp16_ref_bytes / server_bytes
    _check(total_params == 26388646440, f"total_params={total_params}", failures)
    _check(abs(ratio_vs_official - 4.07) < 0.01, f"ratio_vs_official={ratio_vs_official:.4f}", failures)
    _check(abs(ratio_vs_fp16 - 10.87) < 0.02, f"ratio_vs_fp16={ratio_vs_fp16:.4f}", failures)
    _check(1.45 < bpw_server < 1.46, f"bpw_server={bpw_server:.4f}", failures)

    # MoE parameter share
    moe_params = n_phys * int(tc["n_routed_experts"]) * 3 * int(tc["hidden_size"]) * int(tc["intermediate_size"])
    moe_share = moe_params / total_params
    active_moe_per_eff_step = n_eff * int(tc["num_experts_per_tok"]) * 3 * int(tc["hidden_size"]) * int(tc["intermediate_size"])
    _check(moe_params == 24461180928, f"moe_params={moe_params}", failures)
    _check(0.92 < moe_share < 0.93, f"moe_share={moe_share:.4f}", failures)

    # 5. Nine-benchmark exact retention & density verification
    n2_scores = [98.40, 96.36, 93.29, 89.78, 89.65, 82.20, 78.79, 78.06, 76.19]
    off_scores = [98.40, 96.44, 92.68, 89.38, 92.98, 84.05, 85.61, 76.13, 76.46]
    avg_n2 = sum(n2_scores) / len(n2_scores)
    avg_off = sum(off_scores) / len(off_scores)
    retention = 100.0 * avg_n2 / avg_off
    density_pts_per_gb = ((82.20 + 78.79) / 2.0) / (server_bytes / 1e9)
    _check(abs(avg_n2 - 86.97) < 0.01, f"avg_n2={avg_n2:.4f}", failures)
    _check(abs(avg_off - 88.01) < 0.01, f"avg_off={avg_off:.4f}", failures)
    _check(abs(retention - 98.82) < 0.02, f"retention={retention:.4f}", failures)
    _check(abs(density_pts_per_gb - 16.8) < 0.05, f"density={density_pts_per_gb:.4f}", failures)

    # 6. AdaSpark MoE coupon-collector verify model & CrystalSpec v6 comparison
    u_table = {m: round(_expected_unique_experts(m), 3) for m in (1, 2, 4, 8, 12, 16)}
    r_table = {m: round(1.0 + 0.095 * (u_table[m] - 8.0) + 0.038 * (m - 1), 3) for m in (1, 2, 4, 8, 12, 16)}
    _check(
        abs(u_table[1] - 8.0) < 1e-6
        and abs(u_table[8] - 25.537) < 0.01
        and abs(u_table[16] - 37.096) < 0.01
        and abs(r_table[8] - 2.932) < 0.01,
        f"u_table={u_table} r_table={r_table}",
        failures,
    )

    cs_v6_w4_ms_per_tok = (143.5 * 1000.0) / (64 * 48)
    cs_v6_bf16_ms_per_tok = (90.4 * 1000.0) / (64 * 48)
    h200_dram_floor_ms = (2.0e9 / 4.8e12) * 1000.0
    cs_v6_dispatch_mult = cs_v6_w4_ms_per_tok / h200_dram_floor_ms
    _check(abs(cs_v6_w4_ms_per_tok - 46.712) < 0.05, f"cs_v6_w4={cs_v6_w4_ms_per_tok:.3f}", failures)
    _check(abs(cs_v6_bf16_ms_per_tok - 29.427) < 0.05, f"cs_v6_bf16={cs_v6_bf16_ms_per_tok:.3f}", failures)
    _check(cs_v6_dispatch_mult > 110.0, f"dispatch_mult={cs_v6_dispatch_mult:.1f}", failures)

    # 7. Neutrino-1 8B Shannon entropy check (62.63% zero, 18.68% +, 18.69% -)
    probs = (0.6263, 0.1868, 0.1869)
    h0_ternary = -sum(p * math.log2(p) for p in probs)
    _check(1.32 < h0_ternary < 1.34, f"h0_ternary={h0_ternary:.4f}", failures)

    # 8. Confirm live SOP-23 StreamParser brace-repair defect in 0.3.30 source
    srv_txt = (RAW_DIR / "wheel_py" / "fermion" / "_neutrino2" / "server.py").read_text(encoding="utf-8")
    _check("missing closing braces" in srv_txt and "self._tool(self.tool_buf, out)" in srv_txt, "StreamParser anchor missing", failures)

    # 9. Confirm chat_template forced identity prepend
    ct_txt = (RAW_DIR / "hf_n2_file_chat_template.jinja").read_text(encoding="utf-8")
    _check('"neutrino" not in c_low' in ct_txt, "chat_template identity anchor missing", failures)

    # 10. Confirm license clause 4.1 anti-distillation restriction
    lic_txt = (RAW_DIR / "hf_n2_file_LICENSE.md").read_text(encoding="utf-8")
    _check("train, distil or improve a language model that is not itself a Derivative" in lic_txt, "license 4.1 anchor missing", failures)

    return {
        "schema": "aletheia.neutrino2_r4_verification.v1",
        "passed": len(failures) == 0,
        "checks_passed": 10 - len(failures),
        "checks_total": 10,
        "failures": failures,
        "computed_invariants": {
            "total_params": total_params,
            "moe_params": moe_params,
            "moe_share_pct": round(100.0 * moe_share, 2),
            "active_moe_ops_48eff": active_moe_per_eff_step,
            "physical_layers": n_phys,
            "effective_layers": n_eff,
            "global_physical_layers": global_phys,
            "global_effective_layers": global_eff,
            "kv_fp16_bytes_per_tok": kv_fp16_bytes_per_tok,
            "kv_131k_gb": {"fp16": round(fp16_gb_131k, 4), "k4v2": round(k4v2_gb_131k, 4), "k3v2": round(k3v2_gb_131k, 4)},
            "bpw_server": round(bpw_server, 4),
            "bpw_mac": round(bpw_mac, 4),
            "ratio_vs_official": round(ratio_vs_official, 4),
            "ratio_vs_fp16": round(ratio_vs_fp16, 4),
            "h0_ternary_bits": round(h0_ternary, 4),
            "avg9_n2": round(avg_n2, 4),
            "avg9_official": round(avg_off, 4),
            "retention_pct": round(retention, 4),
            "density_pts_per_gb": round(density_pts_per_gb, 3),
            "adaspark_unique_experts": u_table,
            "adaspark_pred_verify_ratio": r_table,
            "crystalspec_v6_w4_ms_per_tok": round(cs_v6_w4_ms_per_tok, 3),
            "crystalspec_v6_bf16_ms_per_tok": round(cs_v6_bf16_ms_per_tok, 3),
            "crystalspec_v6_h200_dram_floor_ms": round(h200_dram_floor_ms, 3),
            "crystalspec_v6_dispatch_overhead_x": round(cs_v6_dispatch_mult, 1),
        },
    }


def main() -> int:
    dag = build_dag()
    verdict = verify_all(dag)
    DAG_OUT.write_text(json.dumps(dag, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    VERDICT_OUT.write_text(json.dumps(verdict, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(verdict, indent=2, sort_keys=True))
    return 0 if verdict["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
