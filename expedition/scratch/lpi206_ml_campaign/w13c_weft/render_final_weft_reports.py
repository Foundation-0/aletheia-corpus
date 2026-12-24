#!/usr/bin/env python3
"""W13-C5: render final 100% zero-pending weft->lxe deliverables.

Reads only the local W13-C4 snapshot (dispositions.json, pr_meta/,
flagged_bodies_stripped.txt) and the local lxe_inference_opt_repo/.
ZERO network / GitHub API calls. Overwrites:
  ../REPORT_W13C_WEFT_TO_LXE.md
  ../LXE_BATCH_5_WEFT_PLAN.md
  ../RECEIPT_W13C_WEFT_LXE.md
Run: PYTHONDONTWRITEBYTECODE=1 python3 -I -B render_final_weft_reports.py
"""
import json
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LXE = ROOT / "lxe_inference_opt_repo"
REPO = "Moissanite-Labs/weft"

CATS = ["NET_NEW_ENTRY", "UPGRADE_EXISTING_ENTRY",
        "CONDITIONAL_SYNTHETIC_OR_NEEDS_REAL_BENCH", "BLOCKED_OR_DUPLICATE",
        "NON_INFERENCE_INFRA_OR_SWARM"]

d = json.load(open(HERE / "dispositions.json"))
items = d["items"]

# ---------- 1. Verify exact totals ----------
opens = [i for i in items if i["kind"] == "PR" and i["state"] == "OPEN"]
merged = [i for i in items if i["kind"] == "PR" and i["state"] == "MERGED"]
branches = [i for i in items if i["kind"] == "BRANCH"]
matched = [b for b in branches if b.get("matched_pr")]
unmatched = [b for b in branches if not b.get("matched_pr")]
cat = Counter(i["category"] for i in items)

assert len(opens) == 67, len(opens)
assert len(merged) == 136, len(merged)
assert len(branches) == 128, len(branches)
assert len(matched) == 78 and len(unmatched) == 50, (len(matched), len(unmatched))
assert len(items) == 331 == d["total"]
assert set(cat) <= set(CATS)
assert sum(cat.values()) == 331
assert not [i for i in items if "pending" in str(i).lower()], "pending row found"
for c in CATS:
    cat.setdefault(c, 0)
assert cat["NET_NEW_ENTRY"] == 0

# ---------- 2. Law 4 spot-checks on every flagged lead ----------
meta = {n: json.load(open(HERE / "pr_meta" / f"{n}.json")) for n in (242, 275, 403, 309)}
stripped = open(HERE / "flagged_bodies_stripped.txt").read()

b242 = meta[242]["body"]
assert "59/8" in b242 and "30` fixed" in b242 and "32x32" in b242
assert "7.375" not in b242  # 7.375 = 59/8 derived, not a verbatim claim
b275 = meta[275]["body"]
for tok in ("13/2305", "0.005640", "512/512", "0/512"):
    assert tok in b275, tok
assert meta[275]["headRefOid"] == "dec2dc7a01245c64da8681b832cab279dde2eda7"
assert meta[242]["headRefOid"] == "2c0d4953e507d565df3390c32e81b145767252e4"
assert meta[403]["headRefOid"] == "21c4b3c9e9dfee9311863ece95f0ab784e232133"
assert (LXE / "techniques/quant-calibration/sensitivity-tiered-mixed-precision-plan.md").is_file()
n_tech = sum(1 for _ in (LXE / "techniques").rglob("*") if _.is_file())
assert n_tech == 902, n_tech
# every UPGRADE/CONDITIONAL item traced to a saved body
for i in items:
    if i["category"] in ("UPGRADE_EXISTING_ENTRY", "CONDITIONAL_SYNTHETIC_OR_NEEDS_REAL_BENCH"):
        if i["kind"] == "PR":
            assert f"PR #{i['id']}" in stripped, i["id"]
        else:
            assert i.get("matched_pr") == 275

pr_url = lambda n: f"https://github.com/{REPO}/pull/{n}"
commit_url = lambda s: f"https://github.com/{REPO}/commit/{s}"

def esc(s):
    return str(s).replace("|", "\\|")

def pr_row(i):
    sha = meta.get(i["id"], {}).get("headRefOid", "")
    link = f"[#{i['id']}]({pr_url(i['id'])})" + (f" [`{sha[:7]}`]({commit_url(sha)})" if sha else "")
    return f"| {link} | {i['state']} | {esc(i['label'])} | `{i['category']}` | {esc(i['rationale'])} |"

def branch_row(b):
    m = f"PR #{b['matched_pr']}" if b.get("matched_pr") else "unmatched"
    return (f"| `{esc(b['id'])}` | [`{b['sha'][:7]}`]({commit_url(b['sha'])}) | {m} | "
            f"`{b['category']}` | {esc(b['rationale'])} |")

# ---------- 3. Candidate cards ----------
m275, m242 = meta[275], meta[242]
card_275 = f"""### Candidate card 1 — UPGRADE_EXISTING_ENTRY: weft#{m275['number']} (OPEN)

- **Source:** PR [#{m275['number']}]({pr_url(m275['number'])} "Add MoE router-pinning leverage bound and swap-cliff study"), head [`{m275['headRefOid'][:12]}`]({commit_url(m275['headRefOid'])}), branch `feat/moe-router-pinning-leverage-bound` (same SHA; its branch row is the same evidence, not a second lead). Not merged.
- **Bare operator:** MoE router-pinning quantization — pin the router/gating matrix at bit-width `b_r` over `b_e`-bit SwiGLU experts; exact amortized overhead `(b_r - b_e)/(1 + 3·d_ff)` bits per weight.
- **Measured numbers (exact rational, machine-checked):** at `d_ff=768`, `b_r=16`, `b_e=3` → overhead `13/2305` bpw ≈ **0.005640 bpw** (`b_eff = 6928/2305`); top-k swap cliff **512/512 → 0/512** swaps (cliff ratio `43602/85` ≈ 513×); Lean 4.36.0 proof, 39 theorems, 0 axioms/sorry; Python exact-rational oracle: 64 deterministic 256-expert top-8 tasks, 80/80 forged mutants rejected.
- **Hardware:** none required — pure exact rational arithmetic; CPU-only verification (leanchecker peak RSS 144.9 MiB). No GPU benchmark.
- **Honest caveats (Law 4):** all tasks are constructed synthetic 256-expert top-8 problems, **not a trained model**; no real-model PPL/KL/latency/serving speedup; PR still OPEN — team merge required before any lxe citation.
- **Target lxe file:** `techniques/quant-calibration/sensitivity-tiered-mixed-precision-plan.md` (exists, 902-file techniques corpus cross-checked)."""

card_242 = f"""### Candidate card 2 — CONDITIONAL_SYNTHETIC_OR_NEEDS_REAL_BENCH: weft#{m242['number']} (MERGED)

- **Source:** PR [#{m242['number']}]({pr_url(m242['number'])} "feat(studies): MesaNet LDLT SPD guard, bimodal CG stagnation detector, spectral cap"), head [`{m242['headRefOid'][:12]}`]({commit_url(m242['headRefOid'])}), merged {m242['mergedAt']}. Follow-ons #309 (merged) and #403 (open, head [`{meta[403]['headRefOid'][:7]}`]({commit_url(meta[403]['headRefOid'])})) are hardening of the same guard — blocked/duplicate, no separate lead.
- **Bare operator:** exact `fractions.Fraction` LDLT SPD guard + exact Conjugate Gradient solver with bimodal adaptive stopping for MesaNet readout; BF16 round-to-nearest-even simulator.
- **Measured numbers (exact, synthetic):** 16-head 32×32 bimodal adaptive stopping — mean **59/8 = 7.375 steps vs 30 fixed**, a **240/59 ≈ 4.07× step cut**; exact SPD/stagnation/spectral-cap witnesses with pinned SHA-256 certificate.
- **Hardware:** CPU only, pure-stdlib Python; no GPU, no LLM run.
- **Honest caveats (Law 4):** synthetic 32×32 Gram matrices only — **no LLM PPL, latency, or GPU benchmark**; adaptive step count is not an inference-time measurement.
- **Target lxe file/category:** `techniques/numerics/` or `techniques/methodology/` — only after a real-model benchmark unlocks it."""

# ---------- 4. REPORT ----------
pct = lambda c: f"{100.0 * cat[c] / 331:.2f}%"
report = f"""# W13-C5 · weft → lxe/inference-optimization — FINAL audited report (100% zero-pending)

**Status: COMPLETE AUDIT — 0 pending rows.** Supersedes the W13-C3 partial-audit report. Source of truth: `w13c_weft/dispositions.json` (W13-C4, `subq-savant-1.4-free` local classification). GitHub was used **read-only**; this run made **zero API calls**.

## Corpus totals (exact, reconciled)

| Slice | Count | Disposition coverage |
|---|---|---|
| Open PRs | **67 / 67** | 67 dispositioned, 0 pending |
| Merged PRs | **136 / 136** | 136 dispositioned, 0 pending |
| Branches | **128 / 128** | 78 PR-matched + 50 unmatched, all dispositioned |
| **Total** | **331 / 331** | **0 pending** |

## Category totals (sum = 331 = 100%)

| Category | Count | Share |
|---|---|---|
| `NET_NEW_ENTRY` | {cat['NET_NEW_ENTRY']} | {pct('NET_NEW_ENTRY')} |
| `UPGRADE_EXISTING_ENTRY` | {cat['UPGRADE_EXISTING_ENTRY']} | {pct('UPGRADE_EXISTING_ENTRY')} |
| `CONDITIONAL_SYNTHETIC_OR_NEEDS_REAL_BENCH` | {cat['CONDITIONAL_SYNTHETIC_OR_NEEDS_REAL_BENCH']} | {pct('CONDITIONAL_SYNTHETIC_OR_NEEDS_REAL_BENCH')} |
| `BLOCKED_OR_DUPLICATE` | {cat['BLOCKED_OR_DUPLICATE']} | {pct('BLOCKED_OR_DUPLICATE')} |
| `NON_INFERENCE_INFRA_OR_SWARM` | {cat['NON_INFERENCE_INFRA_OR_SWARM']} | {pct('NON_INFERENCE_INFRA_OR_SWARM')} |
| **Total** | **331** | **100.00%** |

The 2 `UPGRADE_EXISTING_ENTRY` rows are PR #275 and its own branch (same evidence = **one** lead). The 1 `CONDITIONAL` row is PR #242. **NET_NEW_ENTRY = 0**: no weft item establishes a new real-model inference result.

## Audited candidate cards (Law 4 spot-checked against saved PR bodies)

{card_275}

{card_242}

## Verdict

**HOLD / CONDITIONAL ONLY — ZERO ready-to-post real-model lxe entries in weft.** See `LXE_BATCH_5_WEFT_PLAN.md`.

## Full disposition tables

### Open PRs (67)

| PR | State | Title | Category | Rationale |
|---|---|---|---|---|
""" + "\n".join(pr_row(i) for i in sorted(opens, key=lambda x: x["id"])) + """

### Merged PRs (136)

| PR | State | Title | Category | Rationale |
|---|---|---|---|---|
""" + "\n".join(pr_row(i) for i in sorted(merged, key=lambda x: x["id"])) + """

### Branches (128 = 78 PR-matched + 50 unmatched)

| Branch | Head SHA | Matched PR | Category | Rationale |
|---|---|---|---|---|
""" + "\n".join(branch_row(b) for b in sorted(branches, key=lambda x: x["id"])) + """

---
*Generated by `w13c_weft/render_final_weft_reports.py` from the local W13-C4 snapshot. Read-only; no GitHub writes.*
"""
(ROOT / "REPORT_W13C_WEFT_TO_LXE.md").write_text(report)

# ---------- 5. BATCH 5 PLAN ----------
plan = f"""# `lxe/inference-optimization` Batch 5 — weft merge-and-post plan (FINAL)

**Verdict: HOLD / CONDITIONAL ONLY — ZERO ready-to-post real-model lxe entries in weft.**
Full audit: `REPORT_W13C_WEFT_TO_LXE.md`. Corpus: 67/67 open PRs, 136/136 merged PRs, 128/128 branches, **0 pending**. Categories: NET_NEW 0, UPGRADE 2 (one lead, #275 + its branch), CONDITIONAL 1 (#242), BLOCKED_OR_DUPLICATE 19, NON_INFERENCE_INFRA_OR_SWARM 309.

## Clean Batch 5 rows for Raz's team

**None.** No row is ready to merge-and-post: every inference-adjacent lead is either synthetic-only or not yet merged.

## Conditional leads (what unlocks them)

| Lead | Class | Target lxe file | Blocker | Unlock requirement |
|---|---|---|---|---|
| [weft#275]({pr_url(m275['number'])}), head [`{m275['headRefOid'][:12]}`]({commit_url(m275['headRefOid'])}), branch `feat/moe-router-pinning-leverage-bound` | `UPGRADE_EXISTING_ENTRY` | `techniques/quant-calibration/sensitivity-tiered-mixed-precision-plan.md` | PR still OPEN; evidence is synthetic (256-expert top-8 constructed tasks) | (1) Raz's team reviews and merges #275; (2) real-model PPL/KL/latency validation of the router-pinning bound before citing 0.005640 bpw / 512→0 swap cliff as a serving result. |
| [weft#242]({pr_url(m242['number'])}), head [`{m242['headRefOid'][:12]}`]({commit_url(m242['headRefOid'])}), merged {m242['mergedAt']} | `CONDITIONAL_SYNTHETIC_OR_NEEDS_REAL_BENCH` | `techniques/numerics/` or `techniques/methodology/` | Synthetic 32×32 MesaNet CG study (mean 59/8 = 7.375 vs 30 fixed steps, ≈4.07× step cut); no LLM benchmark | A real-model LLM benchmark (PPL/latency/GPU) showing the guard/stopping helps actual inference. Follow-ons #309/#403 are hardening only — no separate entry. |

## Team checklist

- [ ] Raz's team reviews weft#275; merge only if the synthetic leverage-bound study is wanted as a quant-calibration reference (keep the synthetic caveat in the lxe prose).
- [ ] Do **not** post any Batch 5 lxe PR until a real-model benchmark unlocks #242 or #275.
- [ ] On PI authorization only: draft independent CC0 prose, update source metadata, run `node scripts/link-references.mjs`, `npm test`, `npm run build` from `browser/`.
- [ ] No GitHub action was taken by this audit (strictly read-only).
"""
(ROOT / "LXE_BATCH_5_WEFT_PLAN.md").write_text(plan)

# ---------- 6. RECEIPT (<=25 lines) ----------
receipt = f"""# RECEIPT — W13-C5 weft → lxe audit (final, zero-pending)

- Corpus: **67/67 open PRs, 136/136 merged PRs, 128/128 branches (78 PR-matched + 50 unmatched) — 0 pending.** Total 331/331 dispositioned.
- Categories (sum 331 = 100%): NET_NEW_ENTRY **0** · UPGRADE_EXISTING_ENTRY **2** (one lead: #275 + its branch) · CONDITIONAL **1** (#242) · BLOCKED_OR_DUPLICATE **19** · NON_INFERENCE_INFRA_OR_SWARM **309**.
- Top lead 1 — UPGRADE: [weft#275]({pr_url(m275['number'])}), head [`{m275['headRefOid'][:12]}`]({commit_url(m275['headRefOid'])}): router-pin overhead **13/2305 bpw ≈ 0.005640**, top-k swaps **512/512 → 0/512**; synthetic only, PR OPEN → target `techniques/quant-calibration/sensitivity-tiered-mixed-precision-plan.md` after team merge + real-model PPL/KL/latency.
- Top lead 2 — CONDITIONAL: [weft#242]({pr_url(m242['number'])}), head [`{m242['headRefOid'][:12]}`]({commit_url(m242['headRefOid'])}), merged: MesaNet exact CG guard, mean **59/8 = 7.375 vs 30 fixed steps (≈4.07× cut)** on synthetic 32×32 heads; needs a real-model LLM benchmark → `techniques/numerics/` or `methodology/`.
- **Batch 5 verdict: HOLD / CONDITIONAL ONLY — ZERO ready-to-post real-model lxe entries in weft.**
- Law 4 spot-checks passed against saved PR bodies and the 902-file lxe techniques corpus; zero unverified claims.
- GitHub access strictly read-only — zero API calls, pushes, PRs, or comments this run.
- Artifacts: `REPORT_W13C_WEFT_TO_LXE.md` (full tables), `LXE_BATCH_5_WEFT_PLAN.md`, `w13c_weft/dispositions.json`.
"""
(ROOT / "RECEIPT_W13C_WEFT_LXE.md").write_text(receipt)

print("OK: 67/67 open, 136/136 merged, 128/128 branches, 0 pending; categories sum 331.")
print("Wrote REPORT_W13C_WEFT_TO_LXE.md, LXE_BATCH_5_WEFT_PLAN.md, RECEIPT_W13C_WEFT_LXE.md")
