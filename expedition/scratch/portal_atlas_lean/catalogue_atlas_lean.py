#!/usr/bin/env python3
"""Catalogue aggregator for facebookresearch/atlas-lean PRs (SOP-9).

Stdlib-only, zero bare asserts, safe under `python3 -I -B`.
Reads open_prs.jsonl + merged_prs.jsonl, clusters by mathematical domain,
contributor velocity and status, and emits CATALOGUE.md plus catalogue.json.
"""
from __future__ import annotations

import json
import re
from collections import Counter, defaultdict
from pathlib import Path

OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean")

DOMAIN_PATTERNS: tuple[tuple[str, str], ...] = (
    ("erdos", r"\berd[oö]s\b|\berdos\b"),
    ("bell_numbers", r"\bbell\b.{0,20}\b(number|polynomial)|\bbell numbers?\b|\btouchard\b|\bdobinski\b"),
    ("number_theory", r"\b(prime|primes|divisor|congruence|modular|mod p\b|p-adic|faulhaber|bernoulli number|zeta|riemann|elliptic curve|diophantine|fermat|euler['’]?s? theorem|carmichael|wilson|legendre|quadratic residue|number theor)"),
    ("algebraic_geometry", r"\b(algebraic geometry|scheme|sheaf|variety|varieties|grothendieck|weil|divisor class|picard|abelian variety|elliptic curve|hasse)\b"),
    ("analysis", r"\b(analysis|banach|hilbert|sobolev|fourier|laplace|integral|derivative|limit|continuity|convex function|lipschitz|holder|measure theor|lebesgue|martingale.{0,10}anal|operator theor|spectral theorem|compact operator)\b"),
    ("pde", r"\b(pde|partial differential|heat equation|wave equation|laplace['’]? equation|poisson equation|navier|stokes|elliptic (?:pde|boundary)|parabolic|harnack)\b"),
    ("probability", r"\b(probabilit|random variable|markov|martingale|brownian|poisson process|coalescent|ewens|percolation|ising|glauber|large deviation|concentration inequality|central limit|law of large numbers|ergodic|kingman|stochastic|bayes|gaussian|beta.split|coalescent|vaccination|covid|survival)\b"),
    ("combinatorics", r"\b(combinator|binomial|partition|permutation|young tableau|hook.length|rook polynomial|permanent|inclusion.exclusion|generating function|recurrence|q.binary|gaussian binomial|stirling|catalan|ramsey|van der waerden|schur|hales|hales.jewett|polygon|triangulation|associahedron)\b"),
    ("graph_theory", r"\b(graph|vertex|vertices|edge|tree|spanning|matching|coloring|colouring|chromatic|planar|hamiltonian|eulerian|connectivity|network flow|maximum flow|min cut|gnn|graph neural)\b"),
    ("algebra", r"\b(group|ring|field|module|algebra\b|galois|lie |lie$|homology|cohomology|tensor|category|functor|monad|semigroup|monoid|lattice theor|boolean algebra|vector space|linear algebra|matrix|determinant|eigen)"),
    ("topology", r"\b(topolog|manifold|homotopy|homology|simplicial|cw complex|fundamental group|covering space|knot|braid|dehn|sommerville|sphere|euler characteristic)\b"),
    ("physics", r"\b(physics|quantum|hamiltonian|lagrangian|statistical mechan|ising|percolation|thermodynam|entropy|boltzmann|gravity|electrostat|point charge|maxwell|schrodinger|feynman|particle|coulomb|potential theor)\b"),
    ("optimization", r"\b(optimization|linear program|lp\b|farkas|dual|simplex|convex|minimax|chebyshev|gradient|lagrangian relax|integer program|scheduling|flow with bounds|assignment|auction|market|equilibrium|game theor|nash|marshallian|econom)"),
    ("coding_theory", r"\b(coding|code\b|gf\(|gf\[|finite field|reed.solomon|bch|hamming|golay|minimum distance|linear code|lattice code|delsarte|macwilliams|spread spectrum|sec ded|error.correct)"),
    ("lattice_geometry", r"\b(lattice|packing|covering|sphere pack|kissing|voronoi|delaunay|honeycomb|incentre|equilateral|hadwiger|john ellipsoid|loewner|minkowski|e8|leech|lamination)\b"),
    ("logic_computability", r"\b(logic|computab|decidable|undecidable|turing|lambda|halting|goal|proof theor|model theor|set theor|zeta.fc|informal|formaliz|autoformal|lean|theorem prov|vernacular|real exponential field|chain.of.thought|gnn satisfiability)\b"),
    ("cs_algorithms", r"\b(algorithm|complexity|circuit|sorting|list sort|fft|fast fourier|data structure|cache|parallel|compiler|verified software|cpython|regex|tokeniz|transformer|attention|kv cache|quantiz)"),
    ("economics_finance", r"\b(econom|auction|bargaining|contract|general equilibrium|macro|finance|banking|annuity|actuarial|marshallian|demand|social choice|game theor|nash|labor|trade|input.output|econometric)"),
    ("biology_medicine", r"\b(biology|biomed|covid|vaccin|epidemic|sir model|coalescent|ewens|survival|clinical|dose|pharmaco|protein|cell|drosophila|connectome|impedance|bioimpedance)\b"),
    ("quantum_info", r"\b(quantum|qubit|quantum information|bell inequality|entanglement|quantum circuit|pauli|stabilizer|quantum error)"),
)

BOT_HINTS = ("bot", "autoform", "agent", "claude", "devin", "copilot", "github-actions")


def load_jsonl(path: Path) -> list[dict]:
    items = []
    if not path.exists():
        return items
    with open(path) as f:
        for line in f:
            line = line.strip()
            if line:
                try:
                    items.append(json.loads(line))
                except json.JSONDecodeError:
                    pass
    return items


def classify(pr: dict) -> list[str]:
    text = f"{pr.get('title','')} {pr.get('head','')} {pr.get('body','')[:400]}".lower()
    hits = []
    for name, pat in DOMAIN_PATTERNS:
        if re.search(pat, text):
            hits.append(name)
    return hits or ["other"]


def is_bot(login: str) -> bool:
    low = login.lower()
    return any(h in low for h in BOT_HINTS) or low.endswith("[bot]")


def main() -> None:
    open_prs = load_jsonl(OUT / "open_prs.jsonl")
    closed = load_jsonl(OUT / "merged_prs.jsonl")
    merged = [p for p in closed if p.get("merged_at")]
    closed_unmerged = [p for p in closed if not p.get("merged_at")]

    all_prs = open_prs + closed
    domain_counts = Counter()
    domain_open = Counter()
    domain_merged = Counter()
    for p in open_prs:
        for d in classify(p):
            domain_counts[d] += 1
            domain_open[d] += 1
    for p in merged:
        for d in classify(p):
            domain_counts[d] += 1
            domain_merged[d] += 1

    authors = Counter(p["user"] for p in all_prs)
    authors_open = Counter(p["user"] for p in open_prs)
    authors_merged = Counter(p["user"] for p in merged)
    drafts = sum(1 for p in open_prs if p.get("draft"))
    bots = {a for a in authors if is_bot(a)}

    # Recency windows for open PRs
    from datetime import datetime, timezone
    now = datetime(2026, 12, 18, tzinfo=timezone.utc)

    def days_old(p):
        try:
            c = datetime.fromisoformat(p["created_at"].replace("Z", "+00:00"))
            return (now - c).days
        except Exception:
            return 999

    fresh = sum(1 for p in open_prs if days_old(p) <= 2)
    stale30 = sum(1 for p in open_prs if days_old(p) > 30)

    summary = {
        "open_total": len(open_prs),
        "closed_sample": len(closed),
        "merged_sample": len(merged),
        "closed_unmerged_sample": len(closed_unmerged),
        "drafts_open": drafts,
        "open_created_last_48h": fresh,
        "open_older_than_30d": stale30,
        "distinct_authors": len(authors),
        "bot_authors": sorted(bots),
        "top_authors_all": authors.most_common(25),
        "top_authors_open": authors_open.most_common(15),
        "top_authors_merged": authors_merged.most_common(15),
        "domain_counts": domain_counts.most_common(),
        "domain_open": domain_open.most_common(),
        "domain_merged": domain_merged.most_common(),
    }
    with open(OUT / "catalogue.json", "w") as f:
        json.dump(summary, f, indent=1)

    # ---- CATALOGUE.md ----
    L = []
    A = L.append
    A("# ATLAS-lean PR Catalogue (facebookresearch/atlas-lean)")
    A("")
    A(f"Generated from `gh api` enumeration. Open PRs enumerated: **{len(open_prs)}** "
      f"(full pagination); recent closed PRs sampled: **{len(closed)}** "
      f"({len(merged)} merged, {len(closed_unmerged)} closed-unmerged).")
    A("")
    A("## 1. Scale & Status")
    A("")
    A(f"- Open PRs (full enumeration): {len(open_prs)}")
    A(f"- Open drafts: {drafts}")
    A(f"- Open PRs created in last 48h: {fresh}")
    A(f"- Open PRs older than 30 days (review bottleneck): {stale30}")
    A(f"- Distinct PR authors (open + sample): {len(authors)}")
    A(f"- Bot/AI-harness authors detected: {len(bots)} -> {', '.join(sorted(bots)) if bots else 'none by name heuristic'}")
    A("")
    A("## 2. Domain Clusters (keyword classification over title/branch/body)")
    A("")
    A("| Domain | Open | Merged (sample) | Total |")
    A("|---|---|---|---|")
    for d, c in domain_counts.most_common():
        A(f"| {d} | {domain_open.get(d,0)} | {domain_merged.get(d,0)} | {c} |")
    A("")
    A("## 3. Contributor Velocity")
    A("")
    A("### Top authors overall (open + merged sample)")
    A("")
    A("| Author | PRs | Open | Merged |")
    A("|---|---|---|---|")
    for a, c in authors.most_common(25):
        A(f"| {a} | {c} | {authors_open.get(a,0)} | {authors_merged.get(a,0)} |")
    A("")
    A("## 4. Hot Theorems & Recently Active Open PRs (latest 40 by number)")
    A("")
    for p in sorted(open_prs, key=lambda x: -x["number"])[:40]:
        tags = ",".join(classify(p)[:3])
        A(f"- #{p['number']} [{tags}] {p['title'][:110]} — @{p['user']} ({p['created_at'][:10]})")
    A("")
    A("## 5. Recently Merged PRs (sample, latest 40)")
    A("")
    for p in sorted(merged, key=lambda x: x["number"], reverse=True)[:40]:
        tags = ",".join(classify(p)[:3])
        A(f"- #{p['number']} [{tags}] {p['title'][:110]} — @{p['user']} merged {str(p.get('merged_at'))[:10]}")
    A("")
    (OUT / "CATALOGUE.md").write_text("\n".join(L) + "\n")
    print(f"open={len(open_prs)} merged_sample={len(merged)} authors={len(authors)}")
    print("domains:", dict(domain_counts.most_common(8)))


main()
