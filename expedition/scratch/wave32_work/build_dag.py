#!/usr/bin/env python3
"""SOP-18 Recursive Nested-Link Excavation DAG builder (Wave-32), cycle-safe via Kahn."""
import json
from collections import deque
from pathlib import Path

OUT = Path.home() / "Projects/expedition/scratch/WAVE32_PORTALS_DAG.json"

# node_id -> metadata. depth 0 = portals, 1 = direct outbound, 2 = nested.
N = {}
def node(nid, depth, kind, title, url, fetched, **extra):
    N[nid] = {"id": nid, "depth": depth, "kind": kind, "title": title,
              "url": url, "fetched": fetched, **extra}

E = []
def edge(src, dst, rel):
    E.append({"src": src, "dst": dst, "rel": rel})

# ---- Depth 0: the three portals ----
node("portal:arxiv-2611.32334v3", 0, "portal",
     "Hadwiger's Covering Conjecture in Three Dimensions (Aiger, Har-Peled, Zuzic)",
     "https://arxiv.org/html/2611.32334v3", True,
     license="CC BY 4.0", date="2026-11-27", sha256_html="598834 bytes")
node("portal:cirg-stmt1", 0, "portal",
     "CIRG Statement 1: Initial Assessment of Anthropic's Findings on Lattice Cryptography",
     "https://cirg.org/statements/1/", True, date="2026-11-30")
node("portal:formal-math-lattices", 0, "portal",
     "anthropics/formal-math lattices: Lean 4 formalization of four lattice papers",
     "https://github.com/anthropics/formal-math/tree/main/lattices", True,
     license="Apache-2.0", head_sha="487d55985d80f85f6b749248c513ec43eae38336",
     lean="v4.34.1", mathlib="d13f23b723b8a846827a245b89c10fc7d3f11612")

# ---- Depth 1 from arxiv Hadwiger ----
node("arxiv:abs-2611.32334", 1, "paper_abs", "arXiv abstract page 2611.32334",
     "https://arxiv.org/abs/2611.32334", True)
node("arxiv:anc-hadwiger-lean", 1, "formal_proof",
     "hadwiger_3d_lean.tar.gz (29 .lean files, 15025 lines, zero sorry, 3 std axioms)",
     "https://arxiv.org/src/2611.32334v3/anc/hadwiger_3d_lean.tar.gz", True,
     lean="v4.33.1", mathlib="v4.33.1", sha256_tar="194099 bytes")
node("arxiv:anc-readme", 1, "doc", "Hadwiger Lean ancillary README.txt",
     "https://arxiv.org/src/2611.32334v3/anc/README.txt", True)
node("doi:10.48550/arXiv.2611.32334", 1, "doi", "arXiv-issued DOI via DataCite",
     "https://doi.org/10.48550/arXiv.2611.32334", False)
node("paper:KL25-slicing", 1, "cited_paper",
     "Klartag-Lehec, Affirmative resolution of Bourgain's slicing problem (GAFA 35(4):1147-1168, 2025)",
     None, False, note="ref [KL25]; citation key only, arXiv ID not verified this session")
node("paper:CvHMT24-hadwiger-slicing", 1, "cited_paper",
     "Campos-van Hintum-Morris-Tiba, Towards Hadwiger's conjecture via Bourgain slicing (IMRN 2024(10):8282-8295)",
     None, False, note="ref [CvHMT24]; citation key only, arXiv ID not verified this session")
node("paper:HSTV22-thin-shell", 1, "cited_paper",
     "Huang-Slomka-Tkocz-Vritsiou, Improved bounds for Hadwiger via thin-shell (JEMS 24(4):1431-1448, 2022)",
     None, False, note="ref [HSTV22]; citation key only, arXiv ID not verified this session")
node("web:sarielhp", 1, "author_page", "Sariel Har-Peled homepage",
     "http://sarielhp.org/", False)
edge("portal:arxiv-2611.32334v3", "arxiv:abs-2611.32334", "abstract_page")
edge("portal:arxiv-2611.32334v3", "arxiv:anc-hadwiger-lean", "lean_ancillary")
edge("portal:arxiv-2611.32334v3", "arxiv:anc-readme", "ancillary_readme")
edge("portal:arxiv-2611.32334v3", "doi:10.48550/arXiv.2611.32334", "doi")
edge("portal:arxiv-2611.32334v3", "paper:KL25-slicing", "cites")
edge("portal:arxiv-2611.32334v3", "paper:CvHMT24-hadwiger-slicing", "cites")
edge("portal:arxiv-2611.32334v3", "paper:HSTV22-thin-shell", "cites")
edge("portal:arxiv-2611.32334v3", "web:sarielhp", "author")

# ---- Depth 1 from CIRG ----
node("web:cirg-home", 1, "portal", "Cryptography Incident Review Group homepage (21 members)",
     "https://cirg.org/", True)
node("web:noahsd", 1, "author_page", "Noah Stephens-Davidowitz homepage (lattice crypto)",
     "https://www.noahsd.com/", False)
node("web:micciancio", 1, "author_page", "Daniele Micciancio homepage (lattice crypto)",
     "https://cseweb.ucsd.edu/~daniele/", False)
node("web:peikert", 1, "author_page", "Chris Peikert homepage (lattice crypto)",
     "https://web.eecs.umich.edu/~cpeikert/", False)
node("web:rrw", 1, "author_page", "Ryan Williams homepage (complexity, ETH)",
     "https://people.csail.mit.edu/rrw/", False)
edge("portal:cirg-stmt1", "web:cirg-home", "parent_org")
edge("portal:cirg-stmt1", "portal:formal-math-lattices", "assesses_results_at")
edge("portal:cirg-stmt1", "web:noahsd", "member")
edge("portal:cirg-stmt1", "web:micciancio", "member")
edge("portal:cirg-stmt1", "web:peikert", "member")
edge("portal:cirg-stmt1", "web:rrw", "member")

# ---- Depth 1 from formal-math/lattices ----
node("repo:anthropics/formal-math", 1, "repo",
     "anthropics/formal-math (5 projects; 14 branches; HEAD 487d559)",
     "https://github.com/anthropics/formal-math", True,
     license="Apache-2.0", private=False, default_branch="main")
node("web:palomar-registry", 1, "registry", "Palomar registry (submission template)",
     "https://palomar-registry.org/", True)
node("repo:leanprover/comparator", 1, "repo", "leanprover/comparator (statement acceptance check)",
     "https://github.com/leanprover/comparator", True, license="Apache-2.0", stars=249,
     pin="d03acab154d269c06e60e4de7e4cc85deebff94b")
node("repo:ammkrn/nanoda_lib", 1, "repo", "ammkrn/nanoda_lib (independent Lean kernel, Rust)",
     "https://github.com/ammkrn/nanoda_lib", True, license="Apache-2.0", stars=281,
     pin="0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929")
node("repo:leanprover-community/mathlib4", 1, "repo", "leanprover-community/mathlib4",
     "https://github.com/leanprover-community/mathlib4", True, license="Apache-2.0", stars=4724,
     pin="d13f23b723b8a846827a245b89c10fc7d3f11612")
node("repo:leanprover/elan", 1, "repo", "leanprover/elan (Lean toolchain manager)",
     "https://github.com/leanprover/elan", False)
node("paper:arxiv-2608.13637", 1, "cited_paper",
     "Alpoge-Furman, More than two thirds of zeta zeros simple on critical line (zeta23)",
     "https://arxiv.org/abs/2608.13637", False)
node("paper:arxiv-2610.06783", 1, "cited_paper",
     "Alman-Vassilevska Williams, Truly Subquadratic 3SUM / Subcubic APSP (3sum-apsp)",
     "https://arxiv.org/abs/2610.06783", False)
node("project:vp-vnp", 1, "sibling_project", "formal-math/vp-vnp: VP != VNP (Claude; excavated Track S82)",
     "https://github.com/anthropics/formal-math/tree/main/vp-vnp", True, lean="v4.33.1")
node("project:eth", 1, "sibling_project", "formal-math/eth: 2^o(n) 3-SAT counting refutes ETH (Claude)",
     "https://github.com/anthropics/formal-math/tree/main/eth", True, lean="v4.33.1")
node("project:zeta23", 1, "sibling_project", "formal-math/zeta23: zeta zeros (Alpoge-Furman)",
     "https://github.com/anthropics/formal-math/tree/main/zeta23", True, lean="v4.33.0-rc2")
node("project:3sum-apsp", 1, "sibling_project", "formal-math/3sum-apsp (Alman-Vassilevska Williams)",
     "https://github.com/anthropics/formal-math/tree/main/3sum-apsp", True, lean="v4.33.1")
edge("portal:formal-math-lattices", "repo:anthropics/formal-math", "contained_in")
edge("portal:formal-math-lattices", "web:palomar-registry", "submission_template")
edge("portal:formal-math-lattices", "repo:leanprover/comparator", "verified_by")
edge("portal:formal-math-lattices", "repo:ammkrn/nanoda_lib", "independent_kernel")
edge("portal:formal-math-lattices", "repo:leanprover-community/mathlib4", "depends_on")
edge("portal:formal-math-lattices", "repo:leanprover/elan", "toolchain_manager")
edge("portal:formal-math-lattices", "project:vp-vnp", "sibling")
edge("portal:formal-math-lattices", "project:eth", "sibling")
edge("portal:formal-math-lattices", "project:zeta23", "sibling")
edge("portal:formal-math-lattices", "project:3sum-apsp", "sibling")

# ---- Depth 2 ----
node("repo:leanprover/lean4export", 2, "repo", "leanprover/lean4export (plain-text declaration export)",
     "https://github.com/leanprover/lean4export", True, license="Apache-2.0", stars=53)
node("repo:PalomarRegistry/PalomarTemplate", 2, "repo", "PalomarRegistry/PalomarTemplate (starter)",
     "https://github.com/PalomarRegistry/PalomarTemplate", True, license="Apache-2.0", stars=7)
node("repo:leanprover-community/batteries", 2, "repo", "mathlib4 dep: batteries",
     "https://github.com/leanprover-community/batteries", False, pin="f2effa3d803fda822b1f97b806c47cf2adfbcbc2")
node("repo:leanprover-community/aesop", 2, "repo", "mathlib4 dep: aesop",
     "https://github.com/leanprover-community/aesop", False, pin="355695d523e41d0554926416cba2a2b3544fbbc9")
node("repo:leanprover-community/quote4", 2, "repo", "mathlib4 dep: Qq",
     "https://github.com/leanprover-community/quote4", False, pin="6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259")
node("repo:leanprover-community/ProofWidgets4", 2, "repo", "mathlib4 dep: ProofWidgets4",
     "https://github.com/leanprover-community/ProofWidgets4", False, pin="106ff4fafc74ef4ac99d81dbf3ab399118f497a5")
node("repo:leanprover/lean4-cli", 2, "repo", "mathlib4 dep: Cli (MIT)",
     "https://github.com/leanprover/lean4-cli", False, pin="e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204")
node("repo:leanprover/lean4", 2, "repo", "Lean 4 core (v4.34.1 / v4.33.1)",
     "https://github.com/leanprover/lean4", False)
edge("repo:leanprover/comparator", "repo:leanprover/lean4export", "uses_export")
edge("repo:leanprover/comparator", "repo:ammkrn/nanoda_lib", "replays_in")
edge("web:palomar-registry", "repo:PalomarRegistry/PalomarTemplate", "template_repo")
edge("repo:PalomarRegistry/PalomarTemplate", "repo:leanprover/comparator", "acceptance_check")
edge("repo:leanprover-community/mathlib4", "repo:leanprover-community/batteries", "dep")
edge("repo:leanprover-community/mathlib4", "repo:leanprover-community/aesop", "dep")
edge("repo:leanprover-community/mathlib4", "repo:leanprover-community/quote4", "dep")
edge("repo:leanprover-community/mathlib4", "repo:leanprover-community/ProofWidgets4", "dep")
edge("repo:leanprover-community/mathlib4", "repo:leanprover/lean4-cli", "dep")
edge("repo:leanprover-community/mathlib4", "repo:leanprover/lean4", "core")
edge("arxiv:anc-hadwiger-lean", "repo:leanprover-community/mathlib4", "depends_on")
edge("arxiv:anc-hadwiger-lean", "repo:leanprover/comparator", "verified_by")
edge("project:zeta23", "paper:arxiv-2608.13637", "formalizes")
edge("project:3sum-apsp", "paper:arxiv-2610.06783", "formalizes")
edge("repo:anthropics/formal-math", "project:vp-vnp", "contains")
edge("repo:anthropics/formal-math", "project:eth", "contains")
edge("repo:anthropics/formal-math", "project:zeta23", "contains")
edge("repo:anthropics/formal-math", "project:3sum-apsp", "contains")

# ---- Kahn topological sort (cycle check) ----
ids = list(N)
indeg = {i: 0 for i in ids}
adj = {i: [] for i in ids}
for e in E:
    if e["src"] not in N or e["dst"] not in N:
        raise SystemExit(f"dangling edge {e}")
    adj[e["src"]].append(e["dst"])
    indeg[e["dst"]] += 1
q = deque(sorted(i for i in ids if indeg[i] == 0))
order = []
while q:
    u = q.popleft()
    order.append(u)
    for v in sorted(adj[u]):
        indeg[v] -= 1
        if indeg[v] == 0:
            q.append(v)
cycle_free = len(order) == len(ids)
remaining = [i for i in ids if indeg[i] > 0]

dag = {
    "schema": "aletheia.sop18_portals_dag.v1",
    "wave": 32,
    "generated_utc": "2026-11-30",
    "method": "SOP-18 recursive nested-link excavation depth 0->1->2, public-only, zero CAPTCHA bypass",
    "node_count": len(N),
    "edge_count": len(E),
    "cycle_free": cycle_free,
    "kahn_topological_order": order,
    "nodes_in_cycle_if_any": remaining,
    "depth_counts": {d: sum(1 for n in N.values() if n["depth"] == d) for d in (0, 1, 2)},
    "fetched_count": sum(1 for n in N.values() if n["fetched"]),
    "cross_portal_links": [e for e in E if e["src"].startswith("portal:") and e["dst"].startswith("portal:")],
    "nodes": [N[i] for i in ids],
    "edges": E,
    "notes": [
        "CIRG statement 1 directly links to formal-math/lattices (cross-portal edge assesses_results_at).",
        "Cited-paper references [KL25],[CvHMT24],[HSTV22] carry citation keys + venue only; arXiv IDs not verified (url=null, fetched=false).",
        "formal-math repo root -> sibling projects edges do NOT point back to lattices portal, keeping the DAG acyclic.",
        "All fetched=true nodes were retrieved over public HTTPS or read-only gh api / shallow clone this session.",
    ],
}
OUT.write_text(json.dumps(dag, indent=2, sort_keys=True))
print(f"nodes={len(N)} edges={len(E)} cycle_free={cycle_free}")
print(f"depth_counts={dag['depth_counts']} fetched={dag['fetched_count']}")
print(f"topo_order_len={len(order)} remaining={remaining}")
print(f"cross_portal_links={dag['cross_portal_links']}")
print(f"written={OUT}")
