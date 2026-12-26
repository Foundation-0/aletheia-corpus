import pathlib, json, datetime, hashlib

home = pathlib.Path.home()
exp = home / "Projects/expedition"
ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
urls = [
    "https://generalised.si/research/statistical-mechanics",
    "https://arxiv.org/html/2601.07372v2",
    "https://wdlctc.github.io/chorus-grad.html",
    "https://arxiv.org/html/2611.10556v2",
    "https://arxiv.org/html/2603.10145v2",
    "https://github.com/wdlctc/chorus-grad",
    "https://arxiv.org/pdf/2612.30255",
    "https://openai.com/index/gpt-ada-physics/",
    "https://github.com/openai/jillclimb",
]

# 1. PI_INBOX.jsonl
inbox = exp / "cartography/PI_INBOX.jsonl"
rec = {
    "id": "LPI-257",
    "kind": "pi_portal_batch",
    "ts_utc": ts,
    "text": "9-link cross-domain math/physics/ML portal wave: generalised.si statistical-mechanics, arxiv 2601.07372v2, chorus-grad web+repo, arxiv 2611.10556v2, arxiv 2603.10145v2, arxiv 2612.30255, openai gpt-ada-physics, openai/jillclimb. Full zero-skim excavation (SOP-9/10/18/19/27, K-11) in 2 shards.",
    "status": "ALIVE",
    "active_operators": [
        "stat_mech_partition_crossover",
        "chorus_grad_optimization",
        "ada_physics_jillclimb_verification",
        "stage_AB_cross_domain_interposition",
    ],
    "pointers": [
        "scratch/lpi257_math_phys_ml_portals/",
        "cartography/frontier_portals.md",
    ],
}
with inbox.open("a", encoding="utf-8") as f:
    f.write(json.dumps(rec) + "\n")

# 2. PI_IDEAS_LEDGER.md
ledger = exp / "cartography/PI_IDEAS_LEDGER.md"
with ledger.open("a", encoding="utf-8") as f:
    f.write(
        f"\n### LPI-257 ({ts}) | 9-Link Cross-Domain Math, Physics & ML Portal Wave [ALIVE]\n"
        f"- **Portals (9):** " + ", ".join(f"`{u}`" for u in urls) + "\n"
        f"- **Protocol:** Zero-skim full excavation (`K-11`), `SOP-9` full-branch/open-PR + `SOP-10` author-graph (`wdlctc`, `openai/jillclimb`), `SOP-18` nested-link DAG, `SOP-19` Turn-0 bare-operator interposition across all 7 pillars, `SOP-27` Why-Peel, and exact R4 verification scripts in `scratch/lpi257_math_phys_ml_portals/`.\n"
        f"- **Status:** `ALIVE` (2 parallel shards auto-dispatched immediately).\n"
    )

# 3. frontier_portals.md
fp = exp / "cartography/frontier_portals.md"
with fp.open("a", encoding="utf-8") as f:
    f.write(
        f"\n### Portal Batch LPI-257 ({ts}) | 9 Math, Physics & ML Portals (Shards A & B)\n"
        + "".join(f"- `{u}`\n" for u in urls)
        + "- **Status:** Dispatched zero-skim dual-shard excavation (`LPI-257A` stat-mech/Ada/jillclimb/2612.30255; `LPI-257B` chorus-grad + 3 arXiv HTML papers).\n"
    )

# 4. EXPERIMENTATION_QUEUE.md (19 -> 20 open, under <=25 cap)
q = exp / "cartography/EXPERIMENTATION_QUEUE.md"
with q.open("a", encoding="utf-8") as f:
    f.write(
        f"| EXP-Q-LPI257 | LPI-257 9-Portal Math/Physics/ML Wave (stat-mech, chorus-grad, gpt-ada-physics, jillclimb, 4 arXiv papers) | RUNNING | {ts} | Zero-skim dual-shard excavation + SOP-9/10/18/19/27 + R4 bare-operator verifiers |\n"
    )

# 5. AUDIT_LOG.md
prereg = f"LPI-257|{ts}|9_portals|stat_mech+chorus_grad+gpt_ada_physics+jillclimb+4arxiv|zero_skim_K11|stage_AB_interpose"
h = hashlib.sha256(prereg.encode()).hexdigest()[:16]
audit = exp / "verification/AUDIT_LOG.md"
with audit.open("a", encoding="utf-8") as f:
    f.write(
        f"\n## {ts} | PREREGISTRATION: LPI-257 9-Link Math, Physics & ML Portal Wave\n"
        f"- **Prereg SHA-256:** `{h}`\n"
        f"- **Shards:** `LPI-257A` (`generalised.si/research/statistical-mechanics`, `openai.com/index/gpt-ada-physics/`, `github.com/openai/jillclimb`, `arxiv.org/pdf/2612.30255`); `LPI-257B` (`wdlctc.github.io/chorus-grad.html`, `github.com/wdlctc/chorus-grad`, `arxiv.org/html/2601.07372v2`, `2611.10556v2`, `2603.10145v2`).\n"
        f"- **Protocol:** SOP-9/10/12/18/19/27 + Law 5 (`Stage A -> B`, 0 smuggling) + K-11 anti-skim + strict privacy air-gap.\n"
    )

print("BOOKED_LPI257 prereg=", h)
