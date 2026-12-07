#!/usr/bin/env python3
"""Cycle-safe SOP-18 Nested-Link DAG builder for P537 (Global Workspace) & P538 (Stanford LINQS 2026 Quantum Hardware)."""
from __future__ import annotations

import hashlib
import json
import os
import re
from urllib.parse import urlparse

BASE = os.path.dirname(os.path.abspath(__file__))


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> None:
    p537_links = json.load(open(f"{BASE}/p537_links.json"))
    p537_repo = json.load(open(f"{BASE}/p537/jlens_repo.json"))
    p537_commits = json.load(open(f"{BASE}/p537/jlens_commits.json"))
    p537_tree = json.load(open(f"{BASE}/p537/jlens_tree.json"))
    p538_cat = json.load(open(f"{BASE}/p538/catalog.json"))
    p538_refs_html = open(f"{BASE}/p538/references.html", encoding="utf-8", errors="replace").read()
    p538_ref_urls = sorted(
        u for u in set(re.findall(r'https?://[^\s"\'<>]+', p538_refs_html))
        if "googletagmanager" not in u
    )

    nodes = {}
    edges = []

    def add_node(nid: str, **meta: object) -> None:
        if nid not in nodes:
            nodes[nid] = {"id": nid, **meta}

    def add_edge(src: str, dst: str, rel: str) -> None:
        if src == dst:
            return
        e = {"src": src, "dst": dst, "rel": rel}
        if e not in edges:
            edges.append(e)

    # --- Cluster A: P537 ---
    add_node(
        "P537:root",
        cluster="P537",
        depth=0,
        url="https://www.anthropic.com/research/global-workspace",
        kind="portal_blog",
        http_status=200,
        published="2026-07-06",
        license="ALL_RIGHTS_RESERVED_WEB",
        local_sha256=sha256_file(f"{BASE}/p537_raw.html"),
    )
    add_node(
        "P537:paper",
        cluster="P537",
        depth=1,
        url="https://transformer-circuits.pub/2026/workspace/index.html",
        title="Verbalizable Representations Form a Global Workspace in Language Models",
        authors="Wes Gurnee*, Nicholas Sofroniew*, Adam Pearce, Mateusz Piotrowski, Isaac Kauvar, Runjin Chen, Anna Soligo, Paul Bogdan, Euan Ong, Rowan Wang, T. Ben Thompson, David Abrahams, Subhash Kantamneni, Emmanuel Ameisen, Joshua Batson, Jack Lindsey*+",
        kind="research_paper_html",
        http_status=200,
        published="2026-07-06",
        license="ALL_RIGHTS_RESERVED_WEB",
        local_sha256=sha256_file(f"{BASE}/p537/workspace_paper.html"),
    )
    add_edge("P537:root", "P537:paper", "links_full_paper")

    add_node(
        "P537:repo",
        cluster="P537",
        depth=1,
        url="https://github.com/anthropics/jacobian-lens",
        kind="github_repo",
        http_status=200,
        license=(p537_repo.get("license") or {}).get("spdx_id", "UNKNOWN"),
        stars=p537_repo.get("stargazers_count"),
        default_branch=p537_repo.get("default_branch"),
        head_commit=p537_commits[0]["sha"],
        tree_sha=p537_tree.get("sha"),
        file_count=len(p537_tree.get("tree", [])),
        pushed_at=p537_repo.get("pushed_at"),
    )
    add_edge("P537:root", "P537:repo", "links_code_repo")
    add_edge("P537:paper", "P537:repo", "companion_code")

    add_node(
        "P537:commentaries_pdf",
        cluster="P537",
        depth=1,
        url="https://assets.claude.com/cc4be2488d65e54a6ed06492f8968398ddc18ebe.pdf",
        title="External Commentary (Dehaene & Naccache; Butlin, Shiller, Plunkett & Long; Neel Nanda)",
        kind="commentary_pdf",
        http_status=200,
        license="ALL_RIGHTS_RESERVED_WEB",
        local_sha256=sha256_file(f"{BASE}/p537/commentaries.pdf"),
    )
    add_edge("P537:root", "P537:commentaries_pdf", "links_external_commentary")

    add_node(
        "P537:neuronpedia",
        cluster="P537",
        depth=1,
        url="https://www.neuronpedia.org/jlens",
        kind="interactive_demo",
        http_status=200,
    )
    add_edge("P537:root", "P537:neuronpedia", "links_demo")
    add_edge("P537:paper", "P537:neuronpedia", "links_demo")

    # Key cited external references from P537 blog
    p537_refs = [
        ("P537:ref_baars1988", "https://ccrg.cs.memphis.edu/assets/papers/1988/Baars-A%20Cognitive%20Theory%20of%20Consciousness.pdf", "Baars (1988) Global Workspace"),
        ("P537:ref_dehaene2001", "https://www.unicog.org/publications/DehaeneNaccache_WorkspaceModel_Cognition2001.pdf", "Dehaene & Naccache (2001) GNW"),
        ("P537:ref_mashour2020", "https://www.cell.com/neuron/fulltext/S0896-6273(20)30052-0", "Mashour et al. (2020) Neuron GNW"),
        ("P537:ref_wegner1987", "https://dtg.sites.fas.harvard.edu/DANWEGNER/pub/Wegner,Schneider,Carter,&White%201987.pdf", "Wegner et al. (1987) White Bear"),
        ("P537:ref_nla", "https://www.anthropic.com/research/natural-language-autoencoders", "Anthropic NLA (May 2026)"),
        ("P537:ref_misalign", "https://www.anthropic.com/research/agentic-misalignment", "Anthropic Agentic Misalignment"),
    ]
    for rid, rurl, rtitle in p537_refs:
        add_node(rid, cluster="P537", depth=2, url=rurl, title=rtitle, kind="reference")
        add_edge("P537:root", rid, "cites")

    # Key audited files inside anthropics/jacobian-lens
    for fpath in [
        "README.md", "jlens/fitting.py", "jlens/lens.py", "jlens/hooks.py",
        "jlens/protocol.py", "data/experiments/README.md", "data/evaluations/README.md",
        "tests/test_fitting.py",
    ]:
        nid = f"P537:repo:{fpath}"
        local_p = f"{BASE}/p537/repo/{'test_fitting.py' if fpath == 'tests/test_fitting.py' else fpath}"
        add_node(
            nid,
            cluster="P537",
            depth=2,
            url=f"https://raw.githubusercontent.com/anthropics/jacobian-lens/main/{fpath}",
            kind="repo_source",
            license="Apache-2.0",
            local_sha256=sha256_file(local_p) if os.path.exists(local_p) else None,
        )
        add_edge("P537:repo", nid, "contains_file")

    # --- Cluster B: P538 ---
    add_node(
        "P538:root",
        cluster="P538",
        depth=0,
        url="https://linqs.stanford.edu/EducationalModules/2026_QuantumHardware/",
        title="Stanford LINQS Quantum Hardware (AP203 & AP228)",
        authors="Amir Safavi-Naeini (primary), Marek Pechal (M24-M26); co-taught with Monika Schleier-Smith, Benjamin Lev, Jonathan Simon, David Schuster",
        kind="portal_course_index",
        http_status=200,
        release=p538_cat.get("release", {}).get("label"),
        site_revision=p538_cat.get("revision"),
        last_updated="2026-12-05",
        license="UNDECLARED_ZERO_COPY_QUARANTINE",
        n_modules=p538_cat["n_modules"],
        n_practice_items=p538_cat["n_items"],
        local_sha256=sha256_file(f"{BASE}/p538_raw.html"),
    )

    for aux in ["conventions.html", "symbols.html", "references.html", "notebook.html", "updates.html", "releases.html"]:
        nid = f"P538:aux:{aux}"
        lp = f"{BASE}/p538/{aux}"
        add_node(
            nid,
            cluster="P538",
            depth=1,
            url=f"https://linqs.stanford.edu/EducationalModules/2026_QuantumHardware/{aux}",
            kind="course_auxiliary",
            http_status=200,
            local_sha256=sha256_file(lp) if os.path.exists(lp) else None,
        )
        add_edge("P538:root", nid, "links_auxiliary")

    # Add all 47 modules + verified requires edges (acyclic!)
    deep_audited = {"m13", "m19", "m20", "m22", "m23", "m24", "m25", "m26", "m27", "m28", "m40", "m42", "m44", "m45", "m46", "m47"}
    ap203_ui = {f"m{i}" for i in list(range(1, 19)) + [29, 30, 36]}
    ap228_ui = {f"m{i}" for i in range(19, 48)}
    for m in p538_cat["modules"]:
        mid = m["id"]
        nid = f"P538:{mid}"
        lp = f"{BASE}/p538/{mid}.html"
        add_node(
            nid,
            cluster="P538",
            depth=1,
            url=f"https://linqs.stanford.edu/EducationalModules/2026_QuantumHardware/{mid}.html",
            module_number=m["number"],
            title=m["title"],
            minutes=m["minutes"],
            courses=sorted([c for c, s in [("AP203", ap203_ui), ("AP228", ap228_ui)] if mid in s]),
            destinations=m.get("destinations", []),
            deep_audited=(mid in deep_audited),
            kind="course_module",
            local_sha256=sha256_file(lp) if os.path.exists(lp) else None,
        )
        add_edge("P538:root", nid, "contains_module")
    for m in p538_cat["modules"]:
        for req in m["requires"]:
            add_edge(f"P538:{req}", f"P538:{m['id']}", "prerequisite_requires")

    # External reference domain summary + arXiv / key DOIs (depth 2 from references.html)
    domain_counts = {}
    arxiv_refs = []
    for u in p538_ref_urls:
        dom = urlparse(u).netloc
        domain_counts[dom] = domain_counts.get(dom, 0) + 1
        if "arxiv.org" in dom:
            arxiv_refs.append(u)
    for idx, u in enumerate(arxiv_refs, 1):
        rid = f"P538:arxiv:{idx:02d}"
        add_node(rid, cluster="P538", depth=2, url=u, kind="arxiv_reference")
        add_edge("P538:aux:references.html", rid, "cites_arxiv")

    # Cycle-safety check on the entire DAG (Kahn's algorithm)
    indeg = {k: 0 for k in nodes}
    adj = {k: [] for k in nodes}
    for e in edges:
        adj[e["src"]].append(e["dst"])
        indeg[e["dst"]] += 1
    queue = [k for k, v in indeg.items() if v == 0]
    visited = 0
    while queue:
        u = queue.pop(0)
        visited += 1
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                queue.append(v)
    if visited != len(nodes):
        raise RuntimeError(f"LINK_DAG cycle detected: visited {visited}/{len(nodes)}")

    dag = {
        "schema": "expedition.sop18.link_dag.v1",
        "portals": ["P537", "P538"],
        "cycle_safe_verified": True,
        "node_count": len(nodes),
        "edge_count": len(edges),
        "p538_external_ref_count": len(p538_ref_urls),
        "p538_external_ref_domains": domain_counts,
        "nodes": list(nodes.values()),
        "edges": edges,
    }
    out_path = f"{BASE}/LINK_DAG.json"
    with open(out_path, "w") as f:
        json.dump(dag, f, indent=2, sort_keys=True)
    print(f"Wrote {out_path}: nodes={len(nodes)}, edges={len(edges)}, acyclic=True, sha256={sha256_file(out_path)}")


if __name__ == "__main__":
    main()
