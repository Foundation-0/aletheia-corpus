#!/usr/bin/env python3
"""Deterministic builder for nested_link_graph.json and author_portfolios.json (Pod B)."""
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional

POD_B = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/pod_b")
RAW = POD_B / "raw"


def sha256_file(path: Path) -> Optional[str]:
    if not path.is_file():
        return None
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def norm_url(url: str) -> str:
    return url.split("#")[0].rstrip("/")


def load_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def build_nested_link_graph() -> Dict[str, Any]:
    nodes: Dict[str, Dict[str, Any]] = {}
    edges: List[Dict[str, Any]] = []
    seen_edges = set()

    def add_node(url: str, depth: int, **meta: Any) -> None:
        nu = norm_url(url)
        if nu not in nodes:
            nodes[nu] = {"url": url, "normalized_url": nu, "min_depth": depth}
        else:
            nodes[nu]["min_depth"] = min(nodes[nu]["min_depth"], depth)
        for k, v in meta.items():
            if v is not None and (k not in nodes[nu] or nodes[nu][k] is None):
                nodes[nu][k] = v

    def add_edge(src: str, tgt: str, depth_edge: str, anchor: str = "") -> None:
        ns = norm_url(src)
        nt = norm_url(tgt)
        key = (ns, nt, depth_edge)
        if key not in seen_edges:
            seen_edges.add(key)
            edges.append({
                "source": ns,
                "target": nt,
                "transition": depth_edge,
                "anchor": anchor[:160],
            })

    # Depth 0: 5 primary portals (+ exact arXiv sub-probes)
    p1_pdf = RAW / "arxiv_pdf.pdf"
    p1_txt = RAW / "arxiv_2611_34923.txt"
    p1_abs = RAW / "arxiv_abs.html"
    p_shiwei = RAW / "blog_shiwei.html"
    p_wenhao = RAW / "blog_wenhao.html"

    add_node(
        "https://arxiv.org/pdf/2611.34923",
        0,
        portal_id="P1_pdf",
        status=200,
        bytes=p1_pdf.stat().st_size if p1_pdf.is_file() else 0,
        sha256_raw=sha256_file(p1_pdf),
        text_lines=len(p1_txt.read_text().splitlines()) if p1_txt.is_file() else 0,
        title="Mixture-of-Loops Transformer (MoLT) PDF",
        urls_embedded_in_pdf=["https://github.com/hustvl/MoLT", "https://qwen.ai/blog?id=qwen3.5"],
    )
    add_node(
        "https://arxiv.org/abs/2611.34923",
        0,
        portal_id="P1_abs",
        status=200,
        bytes=p1_abs.stat().st_size if p1_abs.is_file() else 0,
        sha256_raw=sha256_file(p1_abs),
        title="[2611.34923] Mixture-of-Loops Transformer",
    )
    add_node(
        "https://arxiv.org/html/2611.34923v1",
        0,
        portal_id="P1_html_probe",
        status=404,
        bytes=0,
        note="Confirmed HTTP 404 on 2026-11-26; full PDF extracted via pdftotext instead.",
    )
    add_node(
        "https://github.com/hustvl/MoLT",
        0,
        portal_id="P2",
        status=200,
        title="hustvl/MoLT — Mixture-of-Loops Transformer (GitHub, license: null)",
    )
    add_node(
        "http://shiweiliuiiiiiii.github.io/blog/2026/from-model-compression-to-looped-transformers/",
        0,
        portal_id="P3",
        status=200,
        bytes=p_shiwei.stat().st_size if p_shiwei.is_file() else 0,
        sha256_raw=sha256_file(p_shiwei),
        title="From Model Compression to Looped Transformers — Shiwei Liu",
    )
    add_node(
        "https://github.com/Shiweiliuiiiiiii",
        0,
        portal_id="P4",
        status=200,
        title="Shiwei Liu GitHub Profile (SOP-9/10 portfolio root)",
    )
    add_node(
        "https://wenhaochai.com/blogs/agentic-ppl.html",
        0,
        portal_id="P5",
        status=200,
        bytes=p_wenhao.stat().st_size if p_wenhao.is_file() else 0,
        sha256_raw=sha256_file(p_wenhao),
        title="AgenticPPL: Ranking Coding Agents from One Forward Pass — Wenhao Chai",
    )

    add_edge("https://arxiv.org/pdf/2611.34923", "https://github.com/hustvl/MoLT", "0->0", "Official MoLT repository in paper")
    add_edge("https://arxiv.org/pdf/2611.34923", "https://qwen.ai/blog?id=qwen3.5", "0->1", "Qwen3.5 baseline blog link in PDF")

    # Depth 0 links files
    for src, lfile in [
        ("http://shiweiliuiiiiiii.github.io/blog/2026/from-model-compression-to-looped-transformers/", RAW / "blog_shiwei_links.json"),
        ("https://wenhaochai.com/blogs/agentic-ppl.html", RAW / "blog_wenhao_links.json"),
        ("https://arxiv.org/abs/2611.34923", RAW / "arxiv_abs_links.json"),
    ]:
        if lfile.is_file():
            data = load_json(lfile)
            for item in data:
                if isinstance(item, dict):
                    u = item.get("href") or item.get("url")
                    a = item.get("text", "")
                elif isinstance(item, list) and len(item) >= 2:
                    a, u = str(item[0]), str(item[1])
                else:
                    continue
                if u and u.startswith("http"):
                    add_node(u, 1)
                    add_edge(src, u, "0->1", a)

    # Depth 1 crawl results
    d1 = load_json(RAW / "crawl_depth1.json")
    for rec in d1:
        u = rec["url"]
        add_node(
            u,
            1,
            status=rec.get("status"),
            final_url=rec.get("final_url"),
            title=rec.get("title"),
            text_len=rec.get("text_len"),
            error=rec.get("error"),
        )
        for raw_lnk in rec.get("links", []):
            a, t = (raw_lnk[0], raw_lnk[1]) if isinstance(raw_lnk, list) and len(raw_lnk) >= 2 else ("", str(raw_lnk))
            if t.startswith("http"):
                add_node(t, 2)
                add_edge(u, t, "1->2", str(a))

    # Depth 2 crawl results
    d2 = load_json(RAW / "crawl_depth2.json")
    for rec in d2:
        u = rec["url"]
        add_node(
            u,
            2,
            status=rec.get("status"),
            final_url=rec.get("final_url"),
            title=rec.get("title"),
            text_len=rec.get("text_len"),
            error=rec.get("error"),
        )
        for raw_lnk in rec.get("links", []):
            a, t = (raw_lnk[0], raw_lnk[1]) if isinstance(raw_lnk, list) and len(raw_lnk) >= 2 else ("", str(raw_lnk))
            if t.startswith("http"):
                add_node(t, 3)
                add_edge(u, t, "2->3", str(a))

    # Depth 3 crawl results
    d3 = load_json(RAW / "crawl_depth3.json")
    for rec in d3:
        u = rec["url"]
        add_node(
            u,
            3,
            status=rec.get("status"),
            final_url=rec.get("final_url"),
            title=rec.get("title"),
            text_len=rec.get("text_len"),
            error=rec.get("error"),
        )
        for raw_lnk in rec.get("links", []):
            a, t = (raw_lnk[0], raw_lnk[1]) if isinstance(raw_lnk, list) and len(raw_lnk) >= 2 else ("", str(raw_lnk))
            if t.startswith("http"):
                add_node(t, 4)
                add_edge(u, t, "3->4", str(a))

    # Depth 4 crawl results
    d4 = load_json(RAW / "crawl_depth4.json")
    for rec in d4:
        u = rec["url"]
        add_node(
            u,
            4,
            status=rec.get("status"),
            final_url=rec.get("final_url"),
            bytes=rec.get("bytes"),
            title=rec.get("title"),
            text_len=rec.get("text_len"),
            error=rec.get("error"),
            text_file=rec.get("text_file"),
        )
        for s in rec.get("sources", []):
            if str(s).startswith("http"):
                add_edge(str(s), u, "3->4", "depth3->depth4")

    # Supplement arXiv 2610.18809 & 2508.02668 fetched from depth-1 homepage links
    for aid, title in [
        ("2610.18809", "[2610.18809] Depth Memory"),
        ("2508.02668", "[2508.02668] LOST: Low-rank and Sparse Pre-training for Large Language Models"),
    ]:
        u = f"https://arxiv.org/abs/{aid}"
        add_node(u, 2, status=200, title=title)
        add_edge("https://shiweiliuiiiiiii.github.io/", u, "1->2", title)

    # Aggregate statistics cleanly
    by_depth: Dict[str, int] = {}
    crawled_with_status: Dict[str, int] = {}
    errors = []
    for nu, nd in nodes.items():
        dkey = str(nd["min_depth"])
        by_depth[dkey] = by_depth.get(dkey, 0) + 1
        st = nd.get("status")
        if st is not None or nd.get("error"):
            skey = str(st) if st is not None else "ERR"
            crawled_with_status[skey] = crawled_with_status.get(skey, 0) + 1
            if st != 200:
                errors.append({"url": nu, "status": st, "error": nd.get("error"), "depth": nd["min_depth"]})

    return {
        "schema_version": "wave22.pod_b.nested_link_graph.v1",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "scope_constraint": "Public URLs only; zero CAPTCHA/anti-bot bypass; honest Law-4 reporting of 404/403/timeout failures.",
        "summary": {
            "total_unique_nodes_discovered": len(nodes),
            "total_unique_directed_edges": len(edges),
            "nodes_by_min_depth": by_depth,
            "fetched_nodes_by_status": crawled_with_status,
            "non_200_count": len(errors),
        },
        "non_200_and_blocked_urls": sorted(errors, key=lambda x: (str(x["status"]), x["url"])),
        "edges": edges,
        "nodes": [nodes[k] for k in sorted(nodes.keys())],
    }


def summarize_gh_user_list(repos: List[Dict[str, Any]]) -> Dict[str, Any]:
    non_def_list = []
    open_prs_list = []
    total_stars = 0
    for r in repos:
        def_b = (r.get("defaultBranchRef") or {}).get("name")
        branches = [b["name"] for b in (r.get("refs") or {}).get("nodes", [])]
        non_def = [b for b in branches if b != def_b]
        oprs = (r.get("openPRs") or {}).get("nodes", [])
        stars = r.get("stargazerCount", 0) or 0
        total_stars += stars
        if non_def:
            non_def_list.append({"repo": r["nameWithOwner"], "default_branch": def_b, "non_default_branches": non_def})
        if oprs:
            open_prs_list.append({
                "repo": r["nameWithOwner"],
                "open_prs": [
                    {
                        "number": p.get("number"),
                        "title": p.get("title"),
                        "author": (p.get("author") or {}).get("login"),
                    }
                    for p in oprs
                ],
            })
    return {
        "repo_count": len(repos),
        "non_fork_count": sum(1 for r in repos if not r.get("isFork")),
        "total_stars": total_stars,
        "repos_with_non_default_branches_count": len(non_def_list),
        "repos_with_open_prs_count": len(open_prs_list),
        "non_default_branch_highlights": non_def_list,
        "open_pr_highlights": open_prs_list,
        "repos": [
            {
                "nameWithOwner": r["nameWithOwner"],
                "default_branch": (r.get("defaultBranchRef") or {}).get("name"),
                "non_default_branches": [
                    b["name"]
                    for b in (r.get("refs") or {}).get("nodes", [])
                    if b["name"] != (r.get("defaultBranchRef") or {}).get("name")
                ],
                "open_prs_count": (r.get("openPRs") or {}).get("totalCount", 0),
                "closed_prs_count": (r.get("closedPRs") or {}).get("totalCount", 0) if "closedPRs" in r else None,
                "issues_count": (r.get("issues") or {}).get("totalCount", 0) if "issues" in r else None,
                "stars": r.get("stargazerCount"),
                "isFork": r.get("isFork"),
                "license": (r.get("licenseInfo") or {}).get("spdxId"),
                "pushedAt": r.get("pushedAt"),
                "description": r.get("description"),
            }
            for r in repos
        ],
    }


def build_author_portfolios() -> Dict[str, Any]:
    gql_main = load_json(RAW / "gh_graphql_portfolios.json")
    gh_coauth = load_json(RAW / "gh_coauthor_portfolios.json")
    hf_init = load_json(RAW / "hf_initial.json")
    hf_coauth = load_json(RAW / "hf_coauthor_portfolios.json")
    sop9 = load_json(RAW / "sop9_hf_targeted.json")
    supp = load_json(RAW / "supplement_audit.json")
    molt_commits = load_json(RAW / "molt_commits.json")
    molt_contribs = load_json(RAW / "molt_contributors.json")

    gh_primary = {}
    for owner in ("hustvl", "Shiweiliuiiiiiii", "wenhaochai"):
        gh_primary[owner] = summarize_gh_user_list(gql_main[owner])

    gh_coauthors = {}
    for handle, payload in gh_coauth.items():
        if isinstance(payload, dict) and "data" in payload:
            u = payload["data"].get("user") or payload["data"].get("organization")
            if u and "repositories" in u:
                gh_coauthors[handle] = {
                    "login": u.get("login"),
                    "name": u.get("name"),
                    "url": u.get("url"),
                    "total_repos_reported": u["repositories"].get("totalCount"),
                    **summarize_gh_user_list(u["repositories"].get("nodes", [])),
                }
            else:
                gh_coauthors[handle] = {"raw": payload}
        else:
            gh_coauthors[handle] = {"error_or_note": payload}

    # Special SOP-9/SOP-10 deep inspections
    sop9_deep_inspections = {
        "hustvl/MoLT": {
            "license": None,
            "sop10_clean_room_required": True,
            "default_branch": "main",
            "branches": ["main"],
            "open_prs": 0,
            "closed_prs": 0,
            "issues": 0,
            "tree_file_count": 774,
            "recent_commits": [
                {"sha": c["sha"], "author": c["commit"]["author"]["name"], "date": c["commit"]["author"]["date"], "message": c["commit"]["message"]}
                for c in (molt_commits if isinstance(molt_commits, list) else [])
            ],
            "contributors": [
                {"login": x.get("login"), "contributions": x.get("contributions")}
                for x in (molt_contribs if isinstance(molt_contribs, list) else [])
            ],
            "notable_undocumented_blagpt_findings": [
                "ar/full_train/overlays/E8_NOTE.md (Future Summary Prediction FSP; only E7b RoVE kept)",
                "ar/best_config.json (Aurora optimizer + XSA + RoVE + GatedNorm + HybridNorm + Composable Gated Attn + GOAT sink + U-net skips + Value Residual + Engram)",
                "bla_gpt/model_registers.py (E4a_twin_rail, E5_muddformer_mix, E6a/b_mhar Multi-Head AttnRes, F88_oasis_depth_softmax1, F89_block_attn_res_bs2, C1/C2/C6/C7 RoVE+Aurora+Engram)",
            ],
        },
        "wenhaochai/labs-molt": {
            "meta": {k: sop9["labs_molt_meta"].get(k) for k in ("full_name", "default_branch", "private", "pushed_at", "size", "license") if isinstance(sop9.get("labs_molt_meta"), dict)},
            "branches": [b.get("name") for b in sop9.get("labs_molt_branches", []) if isinstance(sop9.get("labs_molt_branches"), list)],
            "default_branch_main_404_explanation": "Repository contains only non-default branch 'multi-agent-reward' (default 'main' ref missing/unpushed -> HTTP 404 on /git/trees/main).",
            "files_count": len(supp.get("labs_molt_files", [])),
        },
        "wenhaochai/meanflow": sop9.get("meanflow_loopdit_cmp"),
        "wenhaochai/marin-pli_branches": sop9.get("marin_pli_branches"),
        "Shiweiliuiiiiiii/shiweiliuiiiiiii.github.io_codex_branch": sop9.get("shiwei_site_codex_cmp"),
        "Shiweiliuiiiiiii/fp4llmt_custom_fp4": {
            "open_prs": [{"number": 1}, {"number": 3}, {"number": 4}, {"number": 6}, {"number": 7}],
            "ahead_by": sop9.get("fp4llmt_custom_fp4_cmp", {}).get("ahead_by"),
            "commits": [c["commit"]["message"].splitlines()[0] for c in sop9.get("fp4llmt_custom_fp4_cmp", {}).get("commits", [])] if isinstance(sop9.get("fp4llmt_custom_fp4_cmp"), dict) else [],
            "adds_bench_py": True,
        },
        "keyu-wang-2002/DepthBench_branches": supp.get("keyu_depthbench_branches"),
        "ZihanWang314/CoE_branches": supp.get("coe_branches_cmp"),
        "FrontierCS/Frontier-CS_codex_number_loop": supp.get("frontiercs_number_loop"),
        "Superone77/FlashLoop": {
            "branches": [b.get("name") for b in sop9["flashloop_meta"].get("branches", [])],
            "prs_count": len(sop9["flashloop_meta"].get("prs", [])),
            "code_files": supp.get("flashloop_py_files", []),
        },
        "pixeli99/InfiLoop_and_loom": {
            "infiloop_infer_branches": [b.get("name") for b in sop9["infiloop_infer_meta"].get("branches", [])],
            "loom_py_files": sop9.get("loom_py_files", []),
        },
    }

    # Build Hugging Face inventory cleanly
    hf_inventory = {
        "Shiweiliuiiiiiii": {
            "models": [{"id": x["id"], "downloads": x.get("downloads"), "likes": x.get("likes"), "tags": x.get("tags")} for x in hf_init.get("models_Shiweiliuiiiiiii", [])],
            "datasets": hf_init.get("datasets_Shiweiliuiiiiiii", []),
            "spaces": hf_init.get("spaces_Shiweiliuiiiiiii", []),
            "extra_search_models_card_status_notes": {
                k: v.get("readme_status") for k, v in sop9["hf_cards"]["models"].items() if k.startswith("Shiweiliuiiiiiii/")
            },
        },
        "hustvl": {
            "models_count": len(hf_init.get("models_hustvl", [])),
            "models": [x["id"] for x in hf_init.get("models_hustvl", [])],
            "datasets": [x["id"] for x in hf_init.get("datasets_hustvl", [])],
            "spaces": [x["id"] for x in supp["hf_extra_authors"].get("hustvl_spaces", [])],
        },
        "wchai": {
            "models_count": len(hf_init.get("models_wchai", [])),
            "models": [{"id": x["id"], "downloads": x.get("downloads"), "tags": x.get("tags")} for x in hf_init.get("models_wchai", [])],
            "datasets_count": len(hf_init.get("datasets_wchai", [])),
            "datasets": [{"id": x["id"], "downloads": x.get("downloads"), "tags": x.get("tags")} for x in hf_init.get("datasets_wchai", [])],
            "spaces": [{"id": x["id"], "tags": x.get("tags")} for x in supp["hf_extra_authors"].get("wchai_spaces", [])],
        },
        "aspect-ratio-scaling": {
            "discovered_at_depth": 4,
            "role": "DepthBench official HF org (10 collections)",
            "models_count": len(supp["hf_aspect_ratio_scaling"].get("models", [])),
            "models": [x["id"] for x in supp["hf_aspect_ratio_scaling"].get("models", [])],
            "datasets_count": len(supp["hf_aspect_ratio_scaling"].get("datasets", [])),
        },
        "pengxiang": {
            "models_count": len(hf_coauth.get("pengxiang", {}).get("models", [])),
            "models": [x["id"] for x in hf_coauth.get("pengxiang", {}).get("models", [])],
            "datasets_count": len(hf_coauth.get("pengxiang", {}).get("datasets", [])),
            "datasets": [x["id"] for x in hf_coauth.get("pengxiang", {}).get("datasets", [])],
            "pinned_search_hit": {
                "id": "pengxiang/InfiLoop-Sudoku",
                "readme_status": sop9["hf_cards"]["models"]["pengxiang/InfiLoop-Sudoku"]["readme_status"],
                "sha": sop9["hf_cards"]["models"]["pengxiang/InfiLoop-Sudoku"]["info"].get("sha") if isinstance(sop9["hf_cards"]["models"]["pengxiang/InfiLoop-Sudoku"]["info"], dict) else None,
            },
        },
        "RecursiveSI": {
            "models": [x["id"] for x in supp["hf_extra_authors"].get("RecursiveSI_models", [])],
        },
        "Rain729": {
            "models": [x["id"] for x in hf_coauth.get("Rain729", {}).get("models", [])],
            "datasets": [x["id"] for x in hf_coauth.get("Rain729", {}).get("datasets", [])],
        },
        "YangyiH": {
            "models": [x["id"] for x in hf_coauth.get("YangyiH", {}).get("models", [])],
            "datasets": [x["id"] for x in hf_coauth.get("YangyiH", {}).get("datasets", [])],
        },
        "quandao10": {
            "models_count": len(hf_coauth.get("quandao10", {}).get("models", [])),
            "datasets_count": len(hf_coauth.get("quandao10", {}).get("datasets", [])),
            "looptrans_search_models": [x["id"] for x in hf_init.get("search_infiloop", []) if "looptrans" in x["id"]],
        },
        "Lego-X": {
            "models": [x["id"] for x in hf_init.get("models_Lego-X", [])],
            "datasets": [x["id"] for x in hf_init.get("datasets_Lego-X", [])],
        },
        "few-sh": {
            "datasets": [x["id"] for x in hf_init.get("datasets_few-sh", [])],
        },
        "lmsdss": {
            "models": [x["id"] for x in hf_coauth.get("lmsdss", {}).get("models", [])],
            "datasets": [x["id"] for x in hf_coauth.get("lmsdss", {}).get("datasets", [])],
        },
        "hf_card_http_status_probes": {
            **{k: {"status": v["readme_status"]} for k, v in sop9["hf_cards"]["models"].items()},
            **{f"dataset:{k}": {"status": v["readme_status"]} for k, v in sop9["hf_cards"]["datasets"].items()},
        },
    }

    return {
        "schema_version": "wave22.pod_b.author_portfolios.v1",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "sop_compliance": ["SOP-9 (all branches + PRs + issues)", "SOP-10 (full org/author portfolios + clean-room license tagging)", "SOP-18b (HuggingFace models/datasets/spaces)"],
        "github_primary_portfolios": gh_primary,
        "github_coauthor_and_lab_portfolios": gh_coauthors,
        "sop9_deep_inspections": sop9_deep_inspections,
        "huggingface_portfolios": hf_inventory,
    }


def main() -> None:
    graph = build_nested_link_graph()
    portfolios = build_author_portfolios()
    g_path = POD_B / "nested_link_graph.json"
    p_path = POD_B / "author_portfolios.json"
    g_path.write_text(json.dumps(graph, indent=2) + "\n", encoding="utf-8")
    p_path.write_text(json.dumps(portfolios, indent=2) + "\n", encoding="utf-8")
    print("WROTE:", g_path, g_path.stat().st_size, "bytes | summary:", graph["summary"])
    print("WROTE:", p_path, p_path.stat().st_size, "bytes | gh_primary:", {k: v["repo_count"] for k, v in portfolios["github_primary_portfolios"].items()})


if __name__ == "__main__":
    main()
