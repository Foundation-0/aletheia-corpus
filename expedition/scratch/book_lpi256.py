import pathlib, json, datetime, hashlib

home = pathlib.Path.home()
exp = home / "Projects/expedition"
ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
url = "https://cdn.openai.com/pdf/e30847dd-30ae-4b10-94c2-d0797c97be47/hamiltonian-formulation-of-chiral-lattice-gauge-theories.pdf"

# 1. PI_INBOX.jsonl
inbox = exp / "cartography/PI_INBOX.jsonl"
rec = {
    "id": "LPI-256",
    "kind": "pi_portal_breakthrough",
    "ts_utc": ts,
    "text": f"Brand-new breakthrough portal: {url} (Hamiltonian Formulation of Chiral Lattice Gauge Theories). Full-text excavation, bare-operator distillation (Stage A->B), SOP-27 Why-Peel, Turn-0 interposition across all 7 pillars, and explicit evaluation of implications BEFORE launching Round S3.",
    "status": "ALIVE",
    "active_operators": [
        "chiral_lattice_hamiltonian",
        "anomaly_cancellation_determinant_line",
        "local_lattice_to_global_continuum_index",
        "non_abelian_chirality_sign_resolution",
    ],
    "pointers": [
        "scratch/lpi256_chiral_lattice_gauge/",
        "cartography/PI_IDEAS_LEDGER.md",
        "cartography/frontier_portals.md",
    ],
}
with inbox.open("a", encoding="utf-8") as f:
    f.write(json.dumps(rec) + "\n")

# 2. PI_IDEAS_LEDGER.md
ledger = exp / "cartography/PI_IDEAS_LEDGER.md"
with ledger.open("a", encoding="utf-8") as f:
    f.write(
        f"\n### LPI-256 ({ts}) | Breakthrough Portal: Hamiltonian Formulation of Chiral Lattice Gauge Theories [ALIVE]\n"
        f"- **Portal:** `{url}` (local copy: `scratch/lpi256_chiral_lattice_gauge/hamiltonian-formulation-of-chiral-lattice-gauge-theories.pdf`).\n"
        f"- **Directive:** Full-text excavation (zero skimming, K-11), bare-operator extraction (Law 5 Stage A -> B), SOP-27 Why-Peeling, Turn-0 interposition across all 7 pillars, and explicit evaluation of implications BEFORE launching Round S3. Also switch `@kaizen-core` to Gemini Helium.\n"
        f"- **Status:** `ALIVE` (auto-dispatching full excavation + cross-domain interposition immediately).\n"
    )

# 3. frontier_portals.md
fp = exp / "cartography/frontier_portals.md"
with fp.open("a", encoding="utf-8") as f:
    f.write(
        f"\n### Portal LPI-256 ({ts}) | OpenAI Breakthrough: Hamiltonian Formulation of Chiral Lattice Gauge Theories\n"
        f"- **URL:** `{url}`\n"
        f"- **Local PDF:** `scratch/lpi256_chiral_lattice_gauge/hamiltonian-formulation-of-chiral-lattice-gauge-theories.pdf`\n"
        f"- **Status:** Downloaded full text; Turn-0 bare-operator interposition + dual-family excavation + pre-Round-S3 implication audit active.\n"
    )

# 4. EXPERIMENTATION_QUEUE.md (18 open -> 19 open, well under <=25 cap!)
q = exp / "cartography/EXPERIMENTATION_QUEUE.md"
with q.open("a", encoding="utf-8") as f:
    f.write(
        f"| EXP-Q-LPI256 | LPI-256 Hamiltonian Chiral Lattice Gauge Theories Full Excavation, Bare-Operator Extraction & Pre-S3 Implication Audit | RUNNING | {ts} | Full-text PDF excavation + Law-5 Stage A->B bare operator + Turn-0 interposition + G1/G2/G3 & Tidepool implication test |\n"
    )

# 5. AUDIT_LOG.md preregistration
prereg = f"LPI-256|{ts}|{url}|full_text_excavation|stage_AB_bare_operator|pre_S3_implication_audit|DI1_strict_kill_gate"
h = hashlib.sha256(prereg.encode()).hexdigest()[:16]
audit = exp / "verification/AUDIT_LOG.md"
with audit.open("a", encoding="utf-8") as f:
    f.write(
        f"\n## {ts} | PREREGISTRATION: LPI-256 Hamiltonian Formulation of Chiral Lattice Gauge Theories\n"
        f"- **Prereg SHA-256:** `{h}`\n"
        f"- **URL:** `{url}`\n"
        f"- **Protocol:** SOP-12 + SOP-19 + SOP-27 + Law 5 (`Stage A -> B`, 0 smuggling, `DI-1` strict gate). Evaluate exact mathematical implications BEFORE launching Round S3.\n"
    )

print("BOOKED_LPI256 prereg=", h)
