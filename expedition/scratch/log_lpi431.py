#!/usr/bin/env python3
"""Log LPI-431 (Moissanite-Labs/kernels#103 Graph Intelligence) across SOP-12 ledgers."""
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path

EXP = Path.home() / "Projects/expedition"
RAW = EXP / "scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/RAW_KERNELS_103.md"
BRIEF = EXP / "scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/BRIEF_ASTRA59_KERNELS103.md"

raw_sha = hashlib.sha256(RAW.read_bytes()).hexdigest()
brief_sha = hashlib.sha256(BRIEF.read_bytes()).hexdigest() if BRIEF.exists() else "pending"
ts = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

# 1. PI_IDEAS_LEDGER.md
ledger = EXP / "cartography/PI_IDEAS_LEDGER.md"
ledger_txt = ledger.read_text(encoding="utf-8")
if "LPI-431" not in ledger_txt:
    entry = (
        f"\n- **`LPI-431` (NEW, ALIVE, {ts}):** Graph-aware causal tokenization + bounded local transformer "
        f"for global constant-size graph memory (`Moissanite-Labs/kernels#103`, raw T0 SHA-256 `{raw_sha[:16]}`): "
        f"separate causal span/edge-candidate proposal (`T_span`) from bounded-window contextual scope/polarity/write-retract "
        f"inference (`F_local`) and constant-VRAM global graph + recurrent state (`G_mem + R_state`), braided with "
        f"`kernels#95-#102`, `weft-loom#61`, and `ASTRA-55/58` probe-free zero-shot prompt gating (`P_F -> P_T`). "
        f"Stage-1 4-arm controlled short-context (`4-16 KiB`, 1-4 hops, 32-slot ledger) + 2x2 diagnostic replay "
        f"preregistered (brief SHA `{brief_sha[:16]}`), auto-dispatched to `ASTRA-59-KERNELS103-GRAPH-ARCH` (non-Claude, H4-clean).\n"
    )
    ledger.write_text(ledger_txt.rstrip() + "\n" + entry, encoding="utf-8")
    print("LEDGER: appended LPI-431")
else:
    print("LEDGER: LPI-431 already present")

# 2. PI_INBOX.jsonl
inbox = EXP / "cartography/PI_INBOX.jsonl"
inbox_lines = inbox.read_text(encoding="utf-8").splitlines()
if not any('"LPI-431"' in line for line in inbox_lines[-20:]):
    rec = {
        "id": "LPI-431",
        "kind": "pi_portal_brainstorm",
        "ts_utc": ts,
        "text": "Moissanite-Labs/kernels#103: graph-aware causal tokenization + bounded local transformer + constant-size global graph memory + 2x2 diagnostic replay & 4-arm 4-16 KiB controlled benchmark.",
        "status": "ALIVE",
        "active_operators": [
            "causal_span_edge_proposal_T_span",
            "bounded_local_scope_polarity_transformer_F_local",
            "constant_vram_relational_graph_ledger_G_mem",
            "2x2_operand_x_authorization_diagnostic_replay",
            "probe_free_zero_shot_epistemic_gating_P_F_P_T",
        ],
        "pointers": [
            "https://github.com/Moissanite-Labs/kernels/issues/103",
            "scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/RAW_KERNELS_103.md",
            "scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/KERNELS_103_DIGEST.md",
            "scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/BRIEF_ASTRA59_KERNELS103.md",
        ],
        "raw_sha256": raw_sha,
        "brief_sha256": brief_sha,
    }
    with inbox.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(rec, sort_keys=True) + "\n")
    print("INBOX: appended LPI-431")
else:
    print("INBOX: LPI-431 already present")

# 3. EXPERIMENTATION_QUEUE.md (append cleanly; WIP stays <= 25)
queue = EXP / "cartography/EXPERIMENTATION_QUEUE.md"
q_txt = queue.read_text(encoding="utf-8")
if "EXP-LPI431-KERNELS103-GRAPH-ARCH" not in q_txt:
    q_row = (
        f"\n| EXP-LPI431-KERNELS103-GRAPH-ARCH | IN_PROGRESS | P0 | LPI-431 (`kernels#103`, raw SHA `{raw_sha[:12]}`): "
        f"Causal graph-aware tokenizer (`T_span`) + bounded local transformer (`F_local`) + 32-slot graph ledger (`G_mem`) "
        f"2x2 diagnostic replay & 4-arm `4-16 KiB` controlled harness (Arm 0 pointer vs Arm 1 span-tok vs Arm 2 local-tx vs Arm 3 local-tx+span-tok; "
        f"scale-up kill gate to `64-512 KiB` only if short-context strictly beats learned end-to-end retrieval under matched budget). "
        f"Dispatched `ASTRA-59-KERNELS103-GRAPH-ARCH` (CPU exact-operator + RTX 3080 harness build, non-Claude H4-clean). |\n"
    )
    queue.write_text(q_txt.rstrip() + "\n" + q_row, encoding="utf-8")
    print("QUEUE: appended EXP-LPI431-KERNELS103-GRAPH-ARCH")
else:
    print("QUEUE: already present")

# 4. verification/AUDIT_LOG.md preregistration
audit = EXP / "verification/AUDIT_LOG.md"
a_txt = audit.read_text(encoding="utf-8")
if raw_sha[:16] not in a_txt or "LPI-431" not in a_txt[-4000:]:
    a_entry = (
        f"\n### {ts} — Preregistration: `LPI-431` (`Moissanite-Labs/kernels#103` Graph-Aware Tokenization + Local Transformer for Global Graph Memory)\n"
        f"- **Raw T0 SHA-256:** `{raw_sha}` (`RAW_KERNELS_103.md`)\n"
        f"- **Preregistered Brief SHA-256:** `{brief_sha}` (`BRIEF_ASTRA59_KERNELS103.md`)\n"
        f"- **Kill Gates:** (KG-1) Strictly causal candidate span extraction with 0 gold offsets/test-name lookup/future leakage (100% mutation kill); "
        f"(KG-2) Anti-gaming gate (cannot pass by refusing writes; must simultaneously pass affirmative write + negated/hypothetical/quoted rejection + real correction + retraction + abstention); "
        f"(KG-3) 2x2 diagnostic replay separates operand-binding vs write-authorization ceiling; "
        f"(KG-4) Scale-up to `64-512 KiB` ONLY if `4-16 KiB` 4-arm GPU benchmark strictly beats Arm 0 learned end-to-end retrieval under matched parameter/compute/memory budget with flat constant-size ledger memory.\n"
    )
    audit.write_text(a_txt.rstrip() + "\n" + a_entry, encoding="utf-8")
    print("AUDIT_LOG: appended LPI-431 preregistration")
else:
    print("AUDIT_LOG: already present")
