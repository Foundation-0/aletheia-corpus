# Task: Specialist Model Inventory, EXP-Q121 Stage A1 Verdict Inspection, Diagnostics Triage, & EXP-Q122 Preregistration

Work strictly in `$HOME/Projects/expedition` (cwd) as a single autonomous researcher. Do NOT load any multi-GB model weights into RAM or GPU (metadata, config, file-size, and lightweight Python scripts only).

## 1. Inspect EXP-Q121 Stage A1 Phase 2 Outcome (Qwen/Qwen3.5-9B)
- Read `track-s253-flagship-scaleup-qwen-gemma/STAGE_A1_VERDICT.json` and `track-s253-flagship-scaleup-qwen-gemma/STAGE_A1_REPORT.md` (and check `ls -lh $HOME/hf-releases/` for any `SiliQwen-3.5-9B*` staging dir).
- Extract the exact status (`PASS` / `DEFERRED_*` / `FAIL`), kill-gate verdicts (`KG-1..KG-4`), whether live RTX 3080 GPU quantization & 4-arm evaluation actually completed, exact VRAM/bytes/bpw/NLL/tok-s/NVML metrics, and what (if anything) was cut off when the previous run reached max turns.

## 2. Inventory ALL Existing Specialized Micro-Models & Formal Enforcement Tools
- Search `$HOME/hf-releases/`, `$HOME/Projects/expedition/` (track directories, `publish/`, `tools/`), `$HOME/.gemini/config/plugins/aletheia-research/`, and public HF namespace `ahrazzle` (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or `hf models ls --author ahrazzle` if fast/offline-safe, else local dirs + git/ledger grep) for EVERY specialized model we have built or published — especially **`aletheia-prover`**, any proof/tactic/routing/scoring/quantization micro-models, `SiliSense`, `math0`, `aletheia-s168-velocity-engine`, and `aletheia-hygiene-v1` hooks (`hooks/*.py`).
- For **`aletheia-prover`** and each specialist found, record exact disk path, base architecture & parameter count, weight format/quantization & disk size, estimated CPU RAM footprint (for zero-GPU contention under `K-06`), verified benchmark score/pass-rate, and current invocation script/CLI (if any).
- Also inspect why `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia diagnose` flagged `CS-05, CS-10, CS-12` (`health=81.7`) and list the exact 3 alerts.

## 3. Turn-0 Domain-Stripped Interposition (SOP-19) & Steelman Design (`EXP-Q122` / `Track S254`)
- Strip domain vocabulary from the PI insight ("automate formally-enforced and routine coordinator functions using specialized local micro-models like `aletheia-prover`") and run:
  `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "Neuro-Symbolic Specialist Automation of Formally-Enforced Coordinator Functions" --text "<domain-stripped primitives: typed formal gate verification, proof-search tactic synthesis, bounded deterministic state-machine policy enforcement, low-rank/small-model task routing under hard symbolic invariants, memory-bounded CPU-resident micro-model inference>" --json`
  Save JSON output to `scratch/EXP_Q122_INTERPOSE.json`.
- Design a rigorous **Neuro-Symbolic 3-Tier Coordinator Automation Architecture** in `scratch/EXP_Q122_SPECIALIST_COORDINATOR_DESIGN.md`:
  - **Tier 0 (Pure Formal / Symbolic Invariants — NEVER replaced by neural inference):** Which coordinator functions MUST stay 100% deterministic (`hooks/hygiene_core.py`, H1–H4, SHA-256 receipts, `host_resource_guard.py`, `reanchor_receipt.py`, JSON verdict re-derivation, `aletheia audit-check`, Lean `lake env lean` + `#print axioms`, `NO LICENSE` & `isPrivate` gates) and which remaining prose rules in `AGENTS.md` can be compiled into Tier-0 mechanical checks right now.
  - **Tier 1 (Immediate Plug-In of Existing Specialists — e.g., `aletheia-prover`):** Exact wiring plan to invoke `aletheia-prover` automatically from a formally-gated worker/script (`lake env lean` + `#print axioms` oracle loop, CPU-safe or GPU-guarded via `host_resource_guard.py`) on open pure-`Init` Lean tracks (`S244`, `S246`, `S250`, `discopy-next`).
  - **Tier 2 (Distilled CPU-Resident Coordinator Micro-Models gated by Tier 0):** Concrete specs, training corpus sources already on disk (5,580+ swarm board logs, `AUDIT_LOG.md`, `KAIZEN_CHANGELOG.md`, `frontier_portals.md`, `hooks/` traces), falsifiable baselines, matched nulls, and Stage-1 kill gates (`KG-1..KG-4`) for specialized micro-models (`<=0.5B–1.5B` quantized to `3–4 bpw`, `<800 MiB` CPU RAM, `0` GPU contention):
    1. `aletheia-router` (task -> lane, domain-tag, H4 policy class, CLI family, timeout, expected oracle matrix — verified by Tier-0 policy validator)
    2. `aletheia-interposer` (Stage-A primitive stripping + Law-5 smuggling/numerology/scope-inflation detector — verified by `aletheia gate-v2`)
    3. `aletheia-clerk` (brief compiler + receipt/ledger/PR hygiene synthesizer — verified by `aletheia audit-check --safety-scan`)
  - Include exact hardware budget analysis (CPU-only `llama.cpp`/ONNX/SiliQuant `<800 MiB` vs RTX 3080 `K-06` non-interference).

## 4. SOP-12 & Ledger Updates (Minimal, Exact Append-Only)
- Append **Portal `345`** (`arXiv:2611.34816v1`, *Transferring Architecture as an Optimization Prior*, referencing `scratch/WAVE35_2611_34816_REPORT.md` & `DAG`/`INTERPOSE` JSONs, `Law-4: N0`, `NO LICENSE` repos) to `cartography/frontier_portals.md` if not already present.
- Append **`EXP-Q122` (`Track S254`)** preregistration entry to `cartography/EXPERIMENTATION_QUEUE.md`.
- Append a timestamped **Preregistration Amendment (`EXP-Q122`) + Wave-35 Portal `345` & `EXP-Q121` Stage A1 Status Entry** with SHA-256 checksums to `verification/AUDIT_LOG.md`.
- Never use raw home paths in files or reports (use `$HOME` or repo-relative paths).

## 5. Required Final Receipt (`<= 18 lines`)
Write `scratch/EXP_Q122_SPECIALIST_AUTO_INVENTORY_RECEIPT.md` (`<= 18 lines`, terse, zero bloat) summarizing:
- `STAGE_A1_VERDICT`: exact status, kill gates, key numbers (VRAM/bpw/NLL/tok-s/NVML), and whether Phase 2 needs a short finisher or is ready for blinded audit.
- `DIAGNOSE`: exact 3 alerts (`CS-05`, `CS-10`, `CS-12`) and quick fix.
- `SPECIALISTS`: exact inventory of `aletheia-prover` & all local/HF specialist micro-models (path, params, size, CPU feasibility).
- `EXP_Q122`: top 3 immediate automation wins (Tier-0 + Tier-1 `aletheia-prover` + Tier-2 first micro-model) + SHA-256s of `EXP_Q122_SPECIALIST_COORDINATOR_DESIGN.md` and updated ledgers.
