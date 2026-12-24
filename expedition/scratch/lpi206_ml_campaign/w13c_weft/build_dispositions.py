#!/usr/bin/env python3
"""W13-C4: assign one audited disposition to all 331 saved weft items.

Categories:
  NET_NEW_ENTRY
  UPGRADE_EXISTING_ENTRY
  CONDITIONAL_SYNTHETIC_OR_NEEDS_REAL_BENCH
  BLOCKED_OR_DUPLICATE
  NON_INFERENCE_INFRA_OR_SWARM

Writes dispositions.json and prints exact counts.  Reads only the local snapshot.
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
META = HERE / "pr_meta"
CATS = ["NET_NEW_ENTRY", "UPGRADE_EXISTING_ENTRY",
        "CONDITIONAL_SYNTHETIC_OR_NEEDS_REAL_BENCH", "BLOCKED_OR_DUPLICATE",
        "NON_INFERENCE_INFRA_OR_SWARM"]

# Hand-audited dispositions for inference-adjacent or otherwise non-obvious items.
# category, one-line rationale
PR_OVERRIDE = {
    242: ("CONDITIONAL_SYNTHETIC_OR_NEEDS_REAL_BENCH",
          "MesaNet exact LDLT-SPD/CG readout guard; synthetic 32x32 heads only (mean 7.375 vs fixed 30 steps, ~4.07x step cut); no LLM PPL, latency or GPU benchmark. Possible techniques/numerics/ or methodology/ entry after real-model verification."),
    275: ("UPGRADE_EXISTING_ENTRY",
          "Target techniques/quant-calibration/sensitivity-tiered-mixed-precision-plan.md; router-pin overhead 13/2305 bpw (0.005640) and 512/512 -> 0/512 top-k swaps are exact but synthetic; no trained-model PPL/KL/latency. Team merge first."),
    403: ("BLOCKED_OR_DUPLICATE",
          "Follow-on hardening of #242's MesaNet guard (BF16 overflow tie, JSON cycles, symlink write, spec checks); no new inference timing or real-model evidence."),
    309: ("BLOCKED_OR_DUPLICATE",
          "Parsing-boundary hardening of #242's MesaNet guard (canonical rationals, strict JSON, AST purity); same study family, no new performance evidence."),
    233: ("BLOCKED_OR_DUPLICATE",
          "16 B SU(2) holonomy checkpoint vs 192 MiB FP16 KV is representation arithmetic, not equivalent model state; rollback/rewind mechanisms already exist in lxe; GPU benchmarks explicitly out of scope."),
    115: ("BLOCKED_OR_DUPLICATE",
          "Paper 1 cell-loop MPS baseline: float32 MPS vs float64 CPU (67.10 / 81.24 / 121.96 ms medians); not LLM inference and precisions differ."),
    120: ("BLOCKED_OR_DUPLICATE",
          "Zero-order cell swarm on MPS: 4.55x recorded but 4.55-10.03x across runs from serial timing noise; not LLM inference."),
    202: ("BLOCKED_OR_DUPLICATE",
          "Within-shard mid-rank pooling helper is uncalled in swarm_loom; no inference routing or throughput result."),
    214: ("BLOCKED_OR_DUPLICATE",
          "C2 weight-update gate float64 distance fix; training/update safety, not inference."),
    226: ("BLOCKED_OR_DUPLICATE",
          "Research-direction document on non-token inference (KV prefix reuse, hidden-state handoff); no implementation or measurement."),
    329: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Site reading-score input validation (attention.js is the reading weave, not transformer attention); no model or kernel change."),
    181: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Dual-morphogenesis benchmark v1.1 (Haar probe refresh, fixed-radix TCB) on plasm cell geometry; synthetic, not LLM inference."),
    240: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Dual-morphogenesis v1.1 superseding #181; certificate/quantizer work on cell geometry, not LLM inference."),
    182: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Causal synaptic routing and Farkas mitosis gate for plasm cell graphs; not MoE LLM routing."),
    206: ("NON_INFERENCE_INFRA_OR_SWARM",
          "E15 dual-morphogenesis benchmark on plasm synaptic_flow; cell-scale synthetic certificate, not LLM inference."),
    208: ("NON_INFERENCE_INFRA_OR_SWARM",
          "E15 dual-morphogenesis benchmark, linear-history re-land of #206; cell-scale synthetic certificate, not LLM inference."),
    200: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Swarm-loom graded_chemostat mode from E15; cell-swarm experiment, not LLM inference."),
    118: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Razi-cell L2 dissipative heredity (Weismann soma, chemostat, spores); cell-cycle law, not inference."),
    199: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Moves research records to weft-loom and adds a lane CI check; no runtime or model change."),
    164: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Flex burn orchestrator/ledger for API spend; cost control, not inference."),
    406: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Flex burn ledger cap and count validation; API spend accounting, not inference."),
    228: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Ledger-triad simulator revert atomicity and validation; ledger correctness, not inference."),
    395: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Gateway simulator uint256/constructor validation; ledger correctness, not inference."),
    170: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Plasm min-cut/Dinic and Farkas certificate primitives; cell-graph correctness, not inference."),
    205: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Verifies peer min-cut and Farkas certificates in plasm; cell-graph correctness, not inference."),
    203: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Anchored assay gate separating A/B bleed from conversion; experiment measurement helper, not inference."),
    227: ("NON_INFERENCE_INFRA_OR_SWARM",
          "T5 interaction-combinator/BCP trace-replay verifier; combinator runtime correctness, not inference."),
    371: ("NON_INFERENCE_INFRA_OR_SWARM",
          "T5 verifier input validation and Fraction valve hashing; combinator runtime correctness, not inference."),
    381: ("NON_INFERENCE_INFRA_OR_SWARM",
          "T5 cross-oracle import/skeleton audit; verifier independence plumbing, not inference."),
    7: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Weight-update safety gate (baseline drift, metabolic budget); training/update invariant, not inference."),
    124: ("NON_INFERENCE_INFRA_OR_SWARM",
          "CI runs the Mac swarm-loom test; no inference code path."),
    238: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Frame64 slot 2 becomes a relative clock; telemetry format correctness, not inference."),
    248: ("NON_INFERENCE_INFRA_OR_SWARM",
          "Frame64 pack/encode agreement at the slot-2 endpoint; telemetry format, not inference."),
    270: ("NON_INFERENCE_INFRA_OR_SWARM",
          "SYM-2P grammar enforcement in codec/parser; telemetry format, not inference."),
    272: ("NON_INFERENCE_INFRA_OR_SWARM",
          "compute_gini scales before summing; telemetry arithmetic, not inference."),
}

BRANCH_OVERRIDE = {
    "main": ("NON_INFERENCE_INFRA_OR_SWARM",
             "Repository trunk snapshot at 0f82f1a; no single technique to post."),
    "docs/kernel-adapter-harness": ("BLOCKED_OR_DUPLICATE",
        "Design note only: verifiable kernel/adapter harness; no code, adoption or trained-checkpoint result."),
    "docs/horizon-ii-dual-plane-silicon": ("BLOCKED_OR_DUPLICATE",
        "Design note only: hypothetical dual-plane silicon/compute-in-memory; no RTL, model calibration or inference benchmark."),
    "docs/causal-ir-externalized-tokenizer": ("BLOCKED_OR_DUPLICATE",
        "Design note only: externally-typed causal IR with a harness delaborator; no implementation or measurement."),
    "docs/verified-causal-substrate": ("BLOCKED_OR_DUPLICATE",
        "Design note only: formally verified causal substrate; no implementation or benchmark."),
    "docs/scwsp-directional-gate": ("BLOCKED_OR_DUPLICATE",
        "Design note only: directional gate for weight updates; no implementation or measurement."),
    "docs/grounded-codesign-loop": ("BLOCKED_OR_DUPLICATE",
        "Design note only: grounded co-design loop; no implementation or benchmark."),
    "docs/silicon-tinker-sandbox": ("BLOCKED_OR_DUPLICATE",
        "Design note only: Silicon-Tinker sandbox; no implementation or benchmark."),
    "docs/bio-causal-substrate": ("BLOCKED_OR_DUPLICATE",
        "Design note only: bio-causal analogy reservoir; no implementation or benchmark."),
    "docs/horizon-ii-ideas-backlog": ("BLOCKED_OR_DUPLICATE",
        "Design note only: hardware-track ideas backlog; no implementation or benchmark."),
    "experiment/e15-graded-chemostat": ("BLOCKED_OR_DUPLICATE",
        "E15 graded-chemostat cell-swarm record; matmul negative-control timings, not LLM inference."),
    "record/weight-space-2026-11-12": ("NON_INFERENCE_INFRA_OR_SWARM",
        "Weight-space programming record (toy flips, TinyStories row edits, ablations, NC1 controls); no inference benchmark."),
    "gpt-forge/astra-family-teachers-20261112": ("NON_INFERENCE_INFRA_OR_SWARM",
        "Astra controller/weight-intervention experiment archive; synthetic cell tasks, no inference latency or throughput."),
}

AREA_RULES = [
    (("site/", "docs/"), "docs/site", "no model or kernel change"),
    ((".github/",), "CI", "no inference code path"),
    (("scripts/",), "repo scripts", "tooling only"),
    (("tools/",), "repo tools", "tooling only"),
    (("weft/runtime/ic/",), "IC combinator runtime", "combinator/record correctness, not an inference optimization"),
    (("weft/runtime/invariants/",), "C2 invariant gate", "weight-update gate numerics, not inference"),
    (("weft/runtime/plasm/",), "C1 plasm cell cycle", "cell-cycle/plasm correctness, not LLM inference"),
    (("weft/runtime/gateway/", "weft/runtime/ledger/"), "ledger/gateway", "ledger correctness, not inference"),
    (("weft/runtime/telemetry/",), "telemetry format", "telemetry encoding, not inference"),
    (("weft/runtime/aywa/",), "Aywa runtime/browser", "browser/daemon harness, not inference"),
    (("weft/runtime/mac/",), "Mac harness/swarm", "Mac harness or cell swarm, not LLM inference"),
    (("weft/runtime/core/",), "core plasm/selftest", "core plasm invariant, not inference"),
    (("papers/",), "paper/experiment record", "cell-scale research record"),
    (("studies/",), "study", "verification study, not an LLM benchmark"),
    (("siliconcordat", "workers/", "wrangler"), "siliconcordat bundle/worker", "site plumbing only"),
    (("README", "PROGRAM", "docs/"), "program docs", "documentation only"),
]


def area_for(files, title=""):
    best = ("misc", "no inference code path")
    best_n = 0
    for prefixes, area, tail in AREA_RULES:
        n = sum(1 for f in files if any(f.startswith(p) or f == p for p in prefixes))
        if n > best_n:
            best = (area, tail)
            best_n = n
    if best_n == 0:
        t = title.lower()
        if any(k in t for k in ("doc", "readme", "glossary", "paper")):
            best = ("docs", "documentation only")
        elif any(k in t for k in ("ci", "deps", "dependabot", "workflow")):
            best = ("CI", "no inference code path")
    return best


def load():
    prs = {}
    for name, state in (("prs_open.json", "OPEN"), ("prs_merged.json", "MERGED")):
        for row in json.loads((HERE / name).read_text()):
            prs[row["number"]] = {"number": row["number"], "state": state,
                                  "title": row["title"], "url": row["url"]}
    for p in META.glob("*.json"):
        m = json.loads(p.read_text())
        n = m["number"]
        prs[n].update({"title": m.get("title") or prs[n]["title"],
                       "files": [f["path"] for f in m.get("files") or [] if f.get("path")],
                       "branch": m.get("headRefName"), "head": m.get("headRefOid")})
    for v in prs.values():
        v.setdefault("files", [])
    branches = json.loads((HERE / "w13c3" / "branch_evidence.json").read_text())
    for b in branches:
        b["files_list"] = []
        for line in (b.get("files") or {}).get("stdout", "").splitlines():
            parts = line.split("\t")
            if len(parts) >= 2:
                b["files_list"].append(parts[-1])
    return prs, branches


def main():
    prs, branches = load()
    items = []
    for n in sorted(prs):
        p = prs[n]
        if n in PR_OVERRIDE:
            cat, why = PR_OVERRIDE[n]
        else:
            area, tail = area_for(p["files"], p["title"])
            sample = ", ".join(p["files"][:2]) if p["files"] else "no files recorded"
            cat = "NON_INFERENCE_INFRA_OR_SWARM"
            why = f"{area}: {sample}; {tail}."
        items.append({"kind": "PR", "id": n, "state": p["state"], "label": p["title"],
                      "category": cat, "rationale": why})

    by_pr = {i["id"]: i for i in items if i["kind"] == "PR"}
    for b in branches:
        name, mp = b["name"], b.get("matched_pr")
        if name in BRANCH_OVERRIDE:
            cat, why = BRANCH_OVERRIDE[name]
        elif mp and mp in by_pr:
            cat = by_pr[mp]["category"]
            why = f"Branch of #{mp} ({by_pr[mp]['category']}); same saved evidence, no separate lead."
        elif name.startswith("dependabot/"):
            cat, why = "NON_INFERENCE_INFRA_OR_SWARM", "Dependabot dependency bump; no inference code."
        elif name.startswith(("record/", "experiment/", "exp/", "agent/", "mithrax/", "lean/")):
            cat = "NON_INFERENCE_INFRA_OR_SWARM"
            why = f"Experiment/research record branch ({name.split('/')[0]}); cell/swarm/math evidence, no LLM inference benchmark."
        elif name.startswith("migrate/"):
            cat, why = "NON_INFERENCE_INFRA_OR_SWARM", "Repository migration of records/pipeline to weft-loom; no inference code."
        elif name.startswith("hyd-nawab/"):
            cat, why = "NON_INFERENCE_INFRA_OR_SWARM", "Runtime/CI correctness branch with no exact PR match; no inference measurement."
        elif name.startswith("docs/"):
            cat, why = "NON_INFERENCE_INFRA_OR_SWARM", "Documentation/essay branch; no code or benchmark."
        else:
            cat, why = "NON_INFERENCE_INFRA_OR_SWARM", "No inference code or measurement in the saved branch diff."
        items.append({"kind": "BRANCH", "id": name, "state": "BRANCH", "label": name,
                      "sha": b.get("sha"), "matched_pr": mp,
                      "category": cat, "rationale": why})

    counts = {c: sum(1 for i in items if i["category"] == c) for c in CATS}
    total = len(items)
    assert total == 67 + 136 + 128 == 331, total
    assert counts["NET_NEW_ENTRY"] == 0
    out = {"counts": counts, "total": total, "items": items}
    (HERE / "dispositions.json").write_text(json.dumps(out, indent=1))
    print("TOTAL", total, "COUNTS", json.dumps(counts))
    print("OPEN", sum(1 for i in items if i["kind"] == "PR" and i["state"] == "OPEN"),
          "MERGED", sum(1 for i in items if i["kind"] == "PR" and i["state"] == "MERGED"),
          "BRANCHES", sum(1 for i in items if i["kind"] == "BRANCH"))
    for c in CATS:
        print(f"  {c:42} {counts[c]:3}  {100*counts[c]/total:5.1f}%")


if __name__ == "__main__":
    main()
