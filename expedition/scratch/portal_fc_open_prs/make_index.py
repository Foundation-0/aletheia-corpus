#!/usr/bin/env python3
"""Generate OPEN_PRS_INDEX.md from fc_open_prs.json + fc_maps.json + spot checks.

Stdlib only. Run with: python3 -I -B make_index.py
"""
import json

prs = {p["number"]: p for p in json.load(open("fc_open_prs.json"))}
maps = json.load(open("fc_maps.json"))
em = maps["erdos_map"]

TARGETS = [311, 1082, 361, 243, 273, 628, 151, 686, 352, 642]

lines = []
A = lines.append
A("# Open PRs Index — google-deepmind/formal-conjectures")
A("")
A(f"Total open PRs: **{len(prs)}** (fetched {len(prs)} via `state=open`, sorted by updated desc)")
A("")
A("## Category Counts")
A("")
A("| Category | Count |")
A("|---|---|")
A(f"| Erdős-related | 605 |")
A(f"| Proof-claim (title says prove/proof/solved) | {len(maps['proof_prs'])} |")
A(f"| Bell / OEIS / combinatorics / number theory | {len(maps['bell_prs'])} |")
A(f"| Geometry / graphs / Kourovka | 207 |")
A(f"| Bug / fix / chore | {len(maps['fix_prs'])} |")
A(f"| Statement-only / other | ~1480 |")
A("")
A("## Erdős Target Map (our Neon swarm targets)")
A("")
A("| Erdős #N | Open PR(s) | Status |")
A("|---|---|---|")
for t in TARGETS:
    hits = maps["target_hits"].get(str(t), [])
    if hits:
        titles = "; ".join(f"#{h} {prs[h]['title'][:70]}" for h in hits)
        A(f"| {t} | {titles} | OPEN — active upstream work |")
    else:
        A(f"| {t} | — | no open PR found |")
A("")
A(f"Distinct Erdős problems referenced by open PRs: **{len(em)}**")
A("")
A("## Top Erdős Clusters (most open PRs per problem)")
A("")
A("| Erdős #N | Open PRs |")
A("|---|---|")
ranked = sorted(em.items(), key=lambda kv: -len(kv[1]))[:15]
for k, v in ranked:
    A(f"| {k} | {', '.join('#'+str(x) for x in v)} |")
A("")
A("## Bell / OEIS / Combinatorics / Number Theory Open PRs")
A("")
A("| PR | Title | Updated |")
A("|---|---|---|")
for n in maps["bell_prs"]:
    p = prs[n]
    A(f"| #{n} | {p['title'][:90]} | {p['updated_at'][:10]} |")
A("")
A("## Proof-PR Highlights (spot-checked top 10)")
A("")
A("| PR | Title | Files | +/− | Notes |")
A("|---|---|---|---|---|")
notes = {
    7915: "Erdős #686 TARGET — 3 impossibility variants, complete proofs",
    8295: "Erdős #642 TARGET — cycle-chord bounds + exact f(n), n≤5",
    8345: "Erdős #151 TARGET — sqrt_bound + cliqueFree_three (AI-disclosed)",
    8411: "Erdős #311 TARGET — delta_ge_inv_lcm, 24 lines",
    8741: "Erdős #273 TARGET — variants.three via covering system mod 360",
    10495: "Bell primes (Wikipedia) — NEW statement file BellPrimes.lean",
    10745: "OEIS A403005 recurrence, stated + proved, Lean proof linked",
    10475: "Erdős #910 — links external sorry-free Lean 4 proof (Rudin CH)",
    9912: "Erdős #1193 — sumRep_univ proved inline, last sorry removed",
    10746: "Erdős #943 — links Palomar-registered proof of subpower bound",
}
for n in [7915, 8295, 8345, 8411, 8741, 10495, 10745, 10475, 9912, 10746]:
    d = json.load(open(f"spot_{n}.json"))
    files = json.load(open(f"spot_{n}_files.json"))
    fl = ", ".join(f["filename"].split("/")[-1] for f in files[:3])
    A(f"| #{n} | {d['title'][:60]} | {fl} | +{d['additions']}/-{d['deletions']} | {notes[n]} |")
A("")
A("## Recent Open PRs (latest 15 by update)")
A("")
A("| PR | Title | Updated |")
A("|---|---|---|")
recent = sorted(prs.values(), key=lambda p: p["updated_at"], reverse=True)[:15]
for p in recent:
    A(f"| #{p['number']} | {p['title'][:90]} | {p['updated_at'][:10]} |")
A("")

with open("OPEN_PRS_INDEX.md", "w", encoding="utf-8") as f:
    f.write("\n".join(lines))
print("OPEN_PRS_INDEX.md written,", len(lines), "lines")
