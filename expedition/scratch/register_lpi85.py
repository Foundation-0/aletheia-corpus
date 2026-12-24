#!/usr/bin/env python3
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path.cwd()
TS = "2026-12-15T09:15:00Z"

PAYLOAD = {
    "id": "LPI-85",
    "ts_utc": TS,
    "status": "ALIVE",
    "title": "Post-Palomar 6-Track Frontier Science Portfolio and Expiring-Credit Execution Plan",
    "pi_directive_utc": "2026-12-15T09:10Z",
    "priority_order": ["Track1", "Track3", "Track2", "Track4", "Track5", "Track6"],
    "tracks": [
        {
            "track": 1, "priority": "PRIORITY_1", "pi_rank_note": "PI #1 MOST WANTED",
            "resources": "$0 CPU/Lean + Baseten microVMs + gpt-6.3-astra/qwen4-max",
            "experiments": [
                {"id": "EXP-PALOMAR-2PT-ATY-BALA-1", "claim": "Open Hyperbolic Atiyah-Sutcliffe C3 n=3,4, C1/C2 5<=n<=25, Sp(m) n<18 exact Z/Q determinant hunt (P655 x point-charges#39) plus Bala unproved sibling v_m(n) sum_{k=0}^n (-4)^{n-k} C(n,k) C(mn+2k,2k) C(2k,k) (OEIS A363986/363988/363990, 0 fails mod p^{3r}) and sharp s in {1,2} wall (s=3..5 fail 3-4/15) via SOP-27 Why-peeling + Pure-Init Lean 4.36.0 (math0)"},
                {"id": "EXP-COLLAB-RADON-HULL-CUT-BRAID-1", "claim": "P663 exact closed-form Section-5 spectral gap eta_k=(1/2)tan(pi/k) + sharp k=3 Eisenstein-lattice Z[omega] polyiamond bifurcation (Y-star(m) vs HalfHex(m), +2m-1) braided with P664 Wave 4 (gnrs-edge-sums, hadamard-sparse-cut-certificates, trifference, bsc-reliability) and mgpai22/pvsnp (F3* 4x4 grid obstruction) into unified finite L1 Radon/Schoenberg/cut-metric Lean 4.36.0 theorem (incentre-lattices/gfq-codes/math0); hold 3rd-party PRs to mgpai22/math until explicit PI sign-off"},
                {"id": "EXP-P9-PROKV-EXACTSOS-QUASIMOD-PHYSICS-BRAID", "claim": "AlphaXiv Pulse-9 live counterexample arXiv:2608.18892 Cor. 1.4"},
                {"id": "EXP-PALOMAR-2PT-YM-ORTHOPLEX-SOS-1", "claim": "n=5 Maxwell equilibria 18>16 + SU(2) Yang-Mills / qudit MacWilliams / orthoplex M=2n+1"},
                {"id": "EXP-WEAVE4M-GOWERS-U3-FL", "claim": "Faddeev-LeVerrier / bent Gowers U3"},
            ],
            "kill_gates": ["leanchecker --fresh RC=0", "exact Z/Q 3x -I/-O/-W parity", "100% mutant kill", "0 code copied"],
            "matched_nulls": ["float64 determinant/sign oracle", "post-RoPE centering null where applicable", "permuted/shuffled controls"],
        },
        {
            "track": 3, "priority": "PRIORITY_2", "pi_rank_note": "PI #2 MOST WANTED, LPI-21 Priority One",
            "resources": "CPU + HF Jobs GPU",
            "experiments": [
                {"id": "EXP-LPI21-HONE-E8-SCALE3-1", "claim": "Hone-0 Scale-3 E8 Lattice / Spherical L3-Resident LM (Moissanite-Labs/hone): test TriadFusionCert.lean prediction (2.0 bpw E8 cuts MSE by -51.61%, 29.6 MiB L3-resident, predicted -54.7% PPL gap cut vs 1.67 bpw ternary), 4-patch composition, T>=8192 Woodbury vs KV-eviction null, native VNNI INT8 + RAPL J/tok; Stage-2 GPU training/eval on HF Jobs H200/rtx-pro-6000"},
            ],
            "kill_gates": ["E8 2.0bpw MSE cut vs ternary matched null", "L3 residency at 29.6 MiB", "Woodbury beats KV-eviction null at T>=8192"],
            "matched_nulls": ["1.67 bpw ternary", "KV-eviction"],
        },
        {
            "track": 2, "priority": "PRIORITY_3", "pi_rank_note": "HF Jobs Credits + sleep-paper",
            "resources": "HF Jobs credits",
            "experiments": [
                {"id": "G3c", "claim": "joint post-D9e-calibrated C3b adaptive-PGD defense on Gemma-4-26B-A4B (<$2 HF, closing live 99.29% in-band PGD bypass)"},
                {"id": "SiliGoedel-V3.3b", "claim": "diversity-preserving QAT/GRPO"},
                {"id": "Sleep-Consolidation Paper v2", "claim": "transverse-interp#14, weaving FERN LPI-77 + iKey LPI-78 + weight-edit-files LPI-79 + NeurIPS 2026 LPI-80 + cross-species sleep"},
            ],
            "kill_gates": ["adaptive PGD bypass closed vs static D9e/C3b null", "<$2 HF for G3c"],
            "matched_nulls": ["static D9e", "static C3b", "diversity-collapsed QAT"],
        },
        {
            "track": 4, "priority": "PRIORITY_4", "pi_rank_note": "Brev ~$6-$7.7 Blackwell sm_120a",
            "resources": "Brev Blackwell sm_120a",
            "experiments": [
                {"id": "EXP-LPI72", "claim": "Blackwell sm_120a and EvolvingInfra x TubeGuard 3-pool PD replay on real crmsndu/evolving-infra-traces + PRO-KV pre-RoPE + ZenMargin 2-limb NVFP4 vs FP16 fallback"},
            ],
            "kill_gates": ["3-pool PD replay on real traces", "ZenMargin 2-limb NVFP4 vs FP16 fallback gate"],
            "matched_nulls": ["FP16 fallback", "post-RoPE centering"],
        },
        {
            "track": 5, "priority": "PRIORITY_5", "pi_rank_note": "$0 CPU/Lean",
            "resources": "$0 CPU/Lean",
            "experiments": [
                {"id": "LPI-15 + T4 + P618..P621", "claim": "Non-equilibrium 3-regime Causal-Current Dichotomy in []-axiom Lean (math0/continuum), T4 non-affine Schur stability (aska-physical/fibral-rigidity), centered Trotter cancellation and char-0 vs F2 Frobenius walk separation"},
            ],
            "kill_gates": ["leanchecker --fresh RC=0 [] axioms", "100% mutant kill"],
            "matched_nulls": ["detailed-balance null", "affine Schur null"],
        },
        {
            "track": 6, "priority": "PRIORITY_6", "pi_rank_note": "HF Jobs Credits",
            "resources": "HF Jobs credits",
            "experiments": [
                {"id": "EXP-LPI18", "claim": "Genuinely packed GGUF-native SiliQuant/PC-WSC + router-pinned builds (Qwen4-35B-A3B, Gemma-4-26B-A4B-it, Goedel-Prover-V3)"},
            ],
            "kill_gates": ["genuinely packed GGUF-native artifact", "SOP-13 parity"],
            "matched_nulls": ["unpacked BF16 baseline"],
        },
    ],
    "credit_burn_schedule": [
        {"window": "2026-12-15 TODAY EXPIRING NOW", "items": ["Ember 1.1 FREE (muse-ember-1.1 / opencode/muse-ember-1.1-free / commandcode / hermes)", "opencode/subq-savant-1.4-free 4M context final free day - reserve for full-corpus cross-track scientific synthesis"]},
        {"window": "2027-01-02..04 (~18-20 days)", "items": ["OpenRouter $15.00 exp 2027-01-02", "Firecrawl v2 11,400 cr exp 2027-01-03 deep literature/PDF harvesting for Tracks 1-3", "Mistral API $100.00 exp 2027-01-04 mistral-large-4-0 / mistral-ocr-4-1 / codestral-2508"]},
        {"window": "active non-expiring pools", "items": ["HF Jobs ~$81.9-$103 (Tracks 3,2,6)", "Brev ~$6-$7.7 (Track 4)", "Baseten ~$99.99 microVMs (Track 1 parallel Lean/C11)", "Daytona ~$299.60 CPU"]},
    ],
    "wip_cap": 25,
    "priv": 0,
    "h4": True,
}

def fail(msg):
    raise SystemExit("FAIL: " + msg)

def replace_once(text, old, new, label):
    n = text.count(old)
    if n != 1:
        fail(label + " count=" + str(n))
    return text.replace(old, new, 1)

canonical = json.dumps(PAYLOAD, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
print("SHA256=" + digest)

ledger_path = ROOT / "cartography/PI_IDEAS_LEDGER.md"
inbox_path = ROOT / "cartography/PI_INBOX.jsonl"
queue_path = ROOT / "cartography/EXPERIMENTATION_QUEUE.md"
audit_path = ROOT / "verification/AUDIT_LOG.md"

ledger = ledger_path.read_text(encoding="utf-8")
inbox = inbox_path.read_text(encoding="utf-8")
queue = queue_path.read_text(encoding="utf-8")
audit = audit_path.read_text(encoding="utf-8")

if "LPI-85" in ledger or "LPI-85" in inbox:
    fail("LPI-85 already present")

ledger_entry = (
    "\n### **`LPI-85`** — Post-Palomar 6-Track Frontier Science Portfolio & Expiring-Credit Execution Plan (`ALIVE`, `2026-12-15T09:15Z`)\n"
    "- **PI Directive (`2026-12-15T09:10Z`, `SOP-12`, `SOP-11c`, `SOP-22`, `WIP <= 25`, `PRIV=0`, `H4`):** Register all 6 warm tracks; Track 1 then Track 3 are most wanted (Track 2 third), while using expiring credits before expiry. Submission-package upload to the PI-directed drive folder to follow as a separate mechanical step; no upload is claimed here.\n"
    "- **Preregistration Seal (`PREREG-LPI85-6TRACK-DEC15`, `sha256:" + digest + "`):** Canonical payload covers the 6-track priority order, exact-operator claims, matched nulls, kill gates, and credit-expiry bounds below. Recompute from `scratch/register_lpi85.py`.\n"
    "- **Track 1 (`PRIORITY_1` — PI #1 MOST WANTED, `$0` CPU/Lean + Baseten microVMs + `gpt-6.3-astra`/`qwen4-max`): Pure-Math Open Seams & Exact-Arithmetic Discoveries.**\n"
    "  - **1A (`EXP-PALOMAR-2PT-ATY-BALA-1`):** Open Hyperbolic Atiyah–Sutcliffe C3 ($n=3,4$), C1/C2 ($5 \\le n \\le 25$), and $\\mathrm{Sp}(m)$ ($n < 18$) exact $\\mathbb{Z}/\\mathbb{Q}$ determinant hunt (`P655` × `Foundation-0/point-charges#39`) plus Bala's unproved sibling $v_m(n) = \\sum_{k=0}^n (-4)^{n-k} \\binom{n}{k} \\binom{mn+2k}{2k} \\binom{2k}{k}$ (`OEIS A363986/363988/363990`, `0` fails mod $p^{3r}$) AND sharp $s \\in \\{1,2\\}$ wall (`s=3..5` fail `3-4/15`) via `SOP-27` Why-peeling + Pure-`Init` Lean `4.36.0` (`Foundation-0/math0`).\n"
    "  - **1B (`EXP-COLLAB-RADON-HULL-CUT-BRAID-1`):** `P663` (`mgpai22/math`) exact closed-form Section-5 spectral gap $\\eta_k = \\frac{1}{2}\\tan(\\frac{\\pi}{k})$ + sharp $k=3$ Eisenstein-lattice $\\mathbb{Z}[\\omega]$ polyiamond bifurcation (`Y-star(m)` vs `HalfHex(m)`, $+2m-1$) braided with `P664` (`1337isnot1337` Wave 4: `gnrs-edge-sums`, `hadamard-sparse-cut-certificates`, `trifference`, `bsc-reliability`) & `mgpai22/pvsnp` ($\\mathbb{F}_3^*$ 4×4 grid obstruction) into a unified finite $L^1$ Radon/Schoenberg/cut-metric Lean `4.36.0` theorem (`Foundation-0/incentre-lattices` / `gfq-codes` / `math0`). *(Hold 3rd-party PRs to `mgpai22/math` until explicit PI sign-off.)*\n"
    "  - **1C (`EXP-P9-PROKV-EXACTSOS-QUASIMOD-PHYSICS-BRAID`, `EXP-PALOMAR-2PT-YM-ORTHOPLEX-SOS-1`, `EXP-WEAVE4M-GOWERS-U3-FL`):** AlphaXiv Pulse-9 live counterexample (`arXiv:2608.18892` Cor. 1.4) + `n=5` Maxwell equilibria (`18 > 16`) + `SU(2)` Yang–Mills / qudit MacWilliams / orthoplex $M=2n+1$ + Faddeev–LeVerrier / bent Gowers $U^3$. **Kill gates:** `leanchecker --fresh RC=0`, exact $\\mathbb{Z}/\\mathbb{Q}$ `3x -I/-O/-W` parity, `100%` mutant kill, `0` code copied.\n"
    "- **Track 3 (`PRIORITY_2` — PI #2 MOST WANTED, `LPI-21` Priority One, CPU + HF Jobs GPU): `EXP-LPI21-HONE-E8-SCALE3-1` — `Hone-0` Scale-3 $E_8$ Lattice / Spherical L3-Resident LM (`Moissanite-Labs/hone`):** test `TriadFusionCert.lean` prediction (`2.0 bpw` $E_8$ cuts MSE by `-51.61%`, `29.6 MiB` L3-resident, predicted `-54.7%` PPL gap cut vs `1.67 bpw` ternary), 4-patch composition, `T >= 8192` Woodbury vs KV-eviction null, and native VNNI INT8 + RAPL J/tok; Stage-2 GPU training/eval on HF Jobs (`H200`/`rtx-pro-6000`). **Matched nulls:** `1.67 bpw` ternary, KV-eviction.\n"
    "- **Track 2 (`PRIORITY_3` — HF Jobs Credits + `@sleep-paper`): Sleep-Phase Consolidation & Adaptive-PGD Defense:** **`G3c`** joint post-`D9e`-calibrated `C3b` adaptive-PGD defense on `Gemma-4-26B-A4B` (`< $2` HF, closing live `99.29%` in-band PGD bypass), **`SiliGoedel-V3.3b`** diversity-preserving QAT/GRPO, and **Sleep-Consolidation Paper v2** (`transverse-interp#14`, weaving `FERN` `LPI-77` + `iKey` `LPI-78` + `weight-edit-files` `LPI-79` + NeurIPS 2026 `LPI-80` + cross-species sleep). **Matched nulls:** static `D9e`, static `C3b`, diversity-collapsed QAT.\n"
    "- **Track 4 (`PRIORITY_4` — Brev `~$6-$7.7` Blackwell `sm_120a`): `EXP-LPI72` — Blackwell `sm_120a` & `EvolvingInfra x TubeGuard`** 3-pool PD replay on real `crmsndu/evolving-infra-traces` + `PRO-KV` pre-RoPE + `ZenMargin` 2-limb NVFP4 vs FP16 fallback. **Matched null:** FP16 fallback / post-RoPE centering.\n"
    "- **Track 5 (`PRIORITY_5` — `$0` CPU/Lean): `LPI-15` + `T4` + `P618..P621`** — Non-equilibrium 3-regime Causal-Current Dichotomy in `[]`-axiom Lean (`math0`/`continuum`), `T4` non-affine Schur stability (`aska-physical/fibral-rigidity`), centered Trotter cancellation & char-0 vs $\\mathbb{F}_2$ Frobenius walk separation. **Kill gates:** `leanchecker --fresh RC=0` with `[]` axioms, `100%` mutant kill.\n"
    "- **Track 6 (`PRIORITY_6` — HF Jobs Credits): `EXP-LPI18`** — Genuinely packed GGUF-native `SiliQuant`/`PC-WSC` + router-pinned builds (`Qwen4-35B-A3B`, `Gemma-4-26B-A4B-it`, `Goedel-Prover-V3`). **Kill gate:** genuinely packed GGUF-native artifact with `SOP-13` parity.\n"
    "- **Expiring-Credit Burn Schedule:**\n"
    "  1. **TODAY (`2026-12-15` — EXPIRING NOW):** `Ember 1.1` FREE (`muse-ember-1.1` / `opencode/muse-ember-1.1-free` / `commandcode` / `hermes`) + `opencode/subq-savant-1.4-free` (4M context window, final free day — reserve for full-corpus cross-track scientific synthesis).\n"
    "  2. **`2027-01-02..04` (~18–20 days):** OpenRouter `$15.00` (`2027-01-02`), Firecrawl v2 `11,400 cr` (`2027-01-03` — deep literature/PDF harvesting for Tracks 1–3), Mistral API `$100.00` (`2027-01-04`, `mistral-large-4-0` / `mistral-ocr-4-1` / `codestral-2508`).\n"
    "  3. **Active Non-Expiring Pools:** HF Jobs `~$81.9-$103` (Tracks 3, 2, 6), Brev `~$6-$7.7` (Track 4), Baseten `~$99.99` microVMs (Track 1 parallel Lean/C11), Daytona `~$299.60` (CPU).\n"
    "- **Queue Mapping (no new WIP rows):** Track 1 → Ranks 20/25/26/27/28; Track 3 (`EXP-LPI21-HONE-E8-SCALE3-1`) → Rank 1 (`LPI-21`); Track 2 (`G3c` + `SiliGoedel-V3.3b` + sleep paper) → Ranks 2/23; Track 4 → Rank 16 (`EXP-LPI72`); Track 5 → Ranks 6/21/22; Track 6 → Rank 7 (`EXP-LPI18`). Active WIP stays at the existing count, `<= 25`.\n"
)

if not ledger.endswith("\n"):
    ledger += "\n"
ledger = ledger + ledger_entry
ledger_path.write_text(ledger, encoding="utf-8")

inbox_rec = {
    "id": "LPI-85",
    "kind": "frontier_portfolio_registration",
    "ts_utc": TS,
    "text": "Post-Palomar 6-Track Frontier Science Portfolio and Expiring-Credit Execution Plan (PRIORITY_1 Track 1 pure-math seams EXP-PALOMAR-2PT-ATY-BALA-1/EXP-COLLAB-RADON-HULL-CUT-BRAID-1/EXP-P9-*/EXP-PALOMAR-2PT-YM-*/EXP-WEAVE4M-GOWERS-U3-FL; PRIORITY_2 Track 3 EXP-LPI21-HONE-E8-SCALE3-1; PRIORITY_3 Track 2 G3c adaptive-PGD + SiliGoedel-V3.3b + sleep paper v2; PRIORITY_4 Track 4 EXP-LPI72 Blackwell; PRIORITY_5 Track 5 LPI-15+T4+P618..P621; PRIORITY_6 Track 6 EXP-LPI18 GGUF) with expiring-credit burn schedule 2026-12-15 free pools, 2027-01-02 OpenRouter, 2027-01-03 Firecrawl, 2027-01-04 Mistral. Preregistration sha256:" + digest,
    "status": "ALIVE",
    "active_operators": ["palomar_open_seam_exact_determinant", "radon_schoenberg_cut_braid", "hone_e8_scale3_l3_resident", "adaptive_pgd_sleep_consolidation", "blackwell_pd_3pool_replay", "causal_current_dichotomy_lean", "gguf_native_packed_quant", "expiring_credit_burn_schedule"],
    "pointers": ["cartography/PI_IDEAS_LEDGER.md#LPI-85", "cartography/EXPERIMENTATION_QUEUE.md", "cartography/COMPUTE_CREDITS.md", "verification/AUDIT_LOG.md", "scratch/register_lpi85.py"],
}
if not inbox.endswith("\n"):
    inbox += "\n"
inbox = inbox + json.dumps(inbox_rec, separators=(",", ":"), ensure_ascii=False) + "\n"
inbox_path.write_text(inbox, encoding="utf-8")

# --- Queue: header + priority annotations, no new rows ---
active_re = re.compile(r"QUEUED|IN_PROGRESS|READY")
before_lines = [ln for ln in queue.splitlines() if ln.startswith("|") and active_re.search(ln)]
before = len(before_lines)
print("WIP_BEFORE=" + str(before))

header = (
    "> **6-Track Portfolio Priority & Credit-Expiry Header (`LPI-85`, `2026-12-15T09:15Z`, `sha256:" + digest + "`):**\n"
    "> - `PRIORITY_1` = Track 1 (PI #1): Ranks 20, 25, 26, 27, 28 — `$0` CPU/Lean + Baseten microVMs.\n"
    "> - `PRIORITY_2` = Track 3 (PI #2): Rank 1 — `EXP-LPI21-HONE-E8-SCALE3-1` (`LPI-21`), CPU + HF Jobs GPU.\n"
    "> - `PRIORITY_3` = Track 2: Ranks 2 (`G3c`), 23 (`SiliGoedel-V3.3b` + sleep paper) — HF Jobs credits.\n"
    "> - `PRIORITY_4` = Track 4: Rank 16 (`EXP-LPI72`) — Brev Blackwell `sm_120a`.\n"
    "> - `PRIORITY_5` = Track 5: Ranks 6, 21, 22 — `$0` CPU/Lean.\n"
    "> - `PRIORITY_6` = Track 6: Rank 7 (`EXP-LPI18`) — HF Jobs credits.\n"
    "> - Credit expiry: free pools TODAY `2026-12-15`; OpenRouter `2027-01-02`; Firecrawl `2027-01-03`; Mistral `2027-01-04`. No new rows added; active WIP unchanged and `<= 25`.\n"
    ">\n"
)
queue = replace_once(queue, "---\n\n## Active Ranked Queue", header + "---\n\n## Active Ranked Queue", "queue header anchor")

annotations = [
    ("**`EXP-LPI21-HONE-ITERATIVE-REFINEMENT-ENGINE`** (`LPI-21` — **PRIORITY ONE**)",
     "**`EXP-LPI21-HONE-ITERATIVE-REFINEMENT-ENGINE`** (`LPI-21` — **PRIORITY ONE**; `LPI-85 PRIORITY_2` Track 3: `EXP-LPI21-HONE-E8-SCALE3-1`)", "rank1"),
    ("**`EXP-LPI58-GPU`** (`LPI-58`",
     "**`EXP-LPI58-GPU`** (`LPI-58` — `LPI-85 PRIORITY_3` Track 2: `G3c` adaptive-PGD continuation", "rank2"),
    ("**`EXP-CAUSAL-CURRENTS-CONTINUUM-CONVERGENCE`** (`LPI-15`)",
     "**`EXP-CAUSAL-CURRENTS-CONTINUUM-CONVERGENCE`** (`LPI-15`; `LPI-85 PRIORITY_5` Track 5)", "rank6"),
    ("**`EXP-LPI18-HF-PARETO-GGUF-TARGETING`** (`LPI-18`)",
     "**`EXP-LPI18-HF-PARETO-GGUF-TARGETING`** (`LPI-18`; `LPI-85 PRIORITY_6` Track 6)", "rank7"),
    ("**`EXP-LPI72-EVOLVINGINFRA-TUBEGUARD-PD-BRAID`**",
     "**`EXP-LPI72-EVOLVINGINFRA-TUBEGUARD-PD-BRAID`** (`LPI-85 PRIORITY_4` Track 4)", "rank16"),
    ("**`EXP-WEAVE4M-GOWERS-U3-FL`**",
     "**`EXP-WEAVE4M-GOWERS-U3-FL`** (`LPI-85 PRIORITY_1` Track 1C)", "rank20"),
    ("**`EXP-WEAVE4M-PHYS-SCHUR-T4`**",
     "**`EXP-WEAVE4M-PHYS-SCHUR-T4`** (`LPI-85 PRIORITY_5` Track 5: `T4`)", "rank21"),
    ("**`EXP-P7-TROTTER-WRP-PARITY`**",
     "**`EXP-P7-TROTTER-WRP-PARITY`** (`LPI-85 PRIORITY_5` Track 5: `P618..P621`)", "rank22"),
    ("**`EXP-MOONSHOT-V5-SLEEP-CL-BLACKWELL-GROUNDTRUTH`**",
     "**`EXP-MOONSHOT-V5-SLEEP-CL-BLACKWELL-GROUNDTRUTH`** (`LPI-85 PRIORITY_3` Track 2: `SiliGoedel-V3.3b` + sleep paper)", "rank23"),
    ("**`EXP-P9-PROKV-EXACTSOS-QUASIMOD-PHYSICS-BRAID`**",
     "**`EXP-P9-PROKV-EXACTSOS-QUASIMOD-PHYSICS-BRAID`** (`LPI-85 PRIORITY_1` Track 1C)", "rank25"),
    ("**`EXP-PALOMAR-2PT-ATY-BALA-1`**",
     "**`EXP-PALOMAR-2PT-ATY-BALA-1`** (`LPI-85 PRIORITY_1` Track 1A)", "rank26"),
    ("**`EXP-PALOMAR-2PT-YM-ORTHOPLEX-SOS-1`**",
     "**`EXP-PALOMAR-2PT-YM-ORTHOPLEX-SOS-1`** (`LPI-85 PRIORITY_1` Track 1C)", "rank27"),
    ("**`EXP-COLLAB-RADON-HULL-CUT-BRAID-1`**",
     "**`EXP-COLLAB-RADON-HULL-CUT-BRAID-1`** (`LPI-85 PRIORITY_1` Track 1B)", "rank28"),
]
for old, new, label in annotations:
    queue = replace_once(queue, old, new, label)

after_lines = [ln for ln in queue.splitlines() if ln.startswith("|") and active_re.search(ln)]
after = len(after_lines)
print("WIP_AFTER=" + str(after))
if after != before:
    fail("WIP changed " + str(before) + " -> " + str(after))
if after > 25:
    fail("WIP over cap")
queue_path.write_text(queue, encoding="utf-8")

# --- Audit log preregistration row (9-column format) ---
audit_claim = (
    "`LPI-85` Post-Palomar 6-Track Frontier Science Portfolio and Expiring-Credit Execution Plan preregistration "
    "(`PREREG-LPI85-6TRACK-DEC15`, canonical `sha256:" + digest + "`): priority order Track1/Track3/Track2/Track4/Track5/Track6, "
    "exact-operator claims 1A/1B/1C + `EXP-LPI21-HONE-E8-SCALE3-1` + `G3c`/`SiliGoedel-V3.3b`/sleep v2 + `EXP-LPI72` + `LPI-15`/`T4`/`P618..P621` + `EXP-LPI18`, "
    "matched nulls and kill gates per track, credit-expiry bounds 2026-12-15 / 2027-01-02 / 2027-01-03 / 2027-01-04, `WIP <= 25`, `PRIV=0`, `H4`. No new queue rows."
)
audit_row = (
    "| **PREREG-LPI85-6TRACK-DEC15** | 2026-12-15 09:15Z | `subagent` (`PRIV=0`, `H4`-clean, `SOP-12`/`SOP-11c`/`SOP-22`) | "
    + audit_claim
    + " | G4, G7 (R4) | `exact` (deterministic canonical-JSON `hashlib.sha256` digest) | `N1` (6-track frontier portfolio preregistration) | **`VERIFIED`** | "
    + "`scratch/register_lpi85.py` (canonical payload, `sha256:" + digest + "`); `cartography/PI_IDEAS_LEDGER.md#LPI-85`; `cartography/PI_INBOX.jsonl` `LPI-85`; `cartography/EXPERIMENTATION_QUEUE.md` 6-track header (WIP unchanged). |\n"
)
if "PREREG-LPI85-6TRACK-DEC15" in audit:
    fail("audit row already present")
if not audit.endswith("\n"):
    audit += "\n"
audit = audit + audit_row
audit_path.write_text(audit, encoding="utf-8")

print("WIP=" + str(after))
print("DONE")
