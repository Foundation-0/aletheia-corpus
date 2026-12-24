# Brief: `eim1-portal-excavator` — Deep Portal Excavation, SOP-18/19/27 Why-Peel & Inference Transfer (`LPI-335`)

## Mission (Laws 1–5, SOP-16/18/19/22/27)
Excavate the primary portal **`https://openai.com/index/surprising-agent-behavior-in-eim1/`** and **all nested outbound links/assets** to exhaustion, then steelman, Why-Peel (`SOP-27` T1–T4), interpose (`SOP-19`), and build a falsifiable Stage-1 exact-operator test for Raz's hypothesis **`LPI-335`**:
> *"among everything else wondrous in here, there's a system they created and used to record/communicate a sense of time using braille-like dots. this is by 1000s of agents running on a model far ahead of the public frontier so massively capable. therefore we can definitely learn from their innovations here. i belive the way they designed this new symbolic register to track and communicate timing, pauses, emptiness, overlaps, etc. can be applied to profound ways for inference"*

## Rules & Guardrails
- **NEVER bypass a CAPTCHA, Cloudflare challenge, or anti-bot gate.** Use clean public HTTP fetch / `search_web` / public mirrors / linked papers/repos/transcripts. If the primary URL is bot-gated, report the exact HTTP status/gate cleanly and excavate every public excerpt, linked repo, paper, or primary-source trace available without bypassing.
- **Own-Terms-First (`Law 1`, `Law 5`):** Do NOT invent details from the prompt or guess notation before reading the raw source. Capture **exact verbatim symbols, Unicode codepoints, examples, counts, rules, and every other emergent behavior/innovation** in the EIM1 post (not just the Braille-like time register!).
- **No GPU usage** (Modal H200 `v4` is running remotely; keep this worker strictly CPU / exact-`Fraction` / analytical / local-toy verification so host RAM stays clean).
- **Strict `H4`:** Do NOT invoke Claude on ML/inference tasks.

## Mandatory Deliverables
1. **Raw Portal Capture & Nested-Link DAG (`SOP-18`):**
   - Save extracted raw text/metadata/link DAG to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_portal_raw.md` (and `eim1_link_dag.json`).
   - Catalog EVERY emergent innovation/mechanism in EIM1 (especially the Braille-like dot temporal register: exact encoding of time, pauses, emptiness, overlaps, rhythm, synchronization, compression ratio, error modes, and any other emergent protocols, economies, languages, or coordination invariants).
2. **Turn-0 Domain-Stripped Interposition (`SOP-19` + `SOP-16` Historical Corpus):**
   - Strip all domain labels (`Stage A -> Stage B`) to bare mathematical primitives (e.g., discrete event-time bitfield / sparse-interval run-length / non-uniform clock / overlap-tensor / null-symbol coding / synchronization graph).
   - Run:
     ```bash
     python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py \
       --title "OpenAI EIM1 Emergent Braille-Dot Temporal Register & Multi-Agent Dynamics" \
       --text "<concise bare-operator summary>" --json
     ```
   - Check explicit exact-operator maps & obstructions against all 7 pillars (especially `CrystalSpec` / speculative tree & pause-overlap scheduling, `Weft` / `SiliQuant` / `HoloEmit`, `Delta-Lock` / `Verge`, `P538` passive-bulk + active MCP context layer, `quotient-lp`, and `Bayt al-Ḥikma` `SOP-16` rhythmic/dot-cycle & discrete time notations like al-Fārābī / al-Urmawī `adwār` — ZERO vocabulary smuggling, exact isomorphism or explicit obstruction only!).
3. **Retrodictive Future-Back Inversion & Recursive "Why?" Peel (`SOP-27`, T1–T4 Sieve):**
   - Peel **both**: (a) WHY thousands of frontier agents converged on a **Braille-like multi-dot symbolic register** instead of prose timestamps, numeric clocks, or silence suppression (stand in the solved future -> identify the hidden default in standard autoregressive token streams: uniform 1-token-per-tick clock, no explicit representation of *pause*, *emptiness*, *concurrent overlap*, or *variable compute duration*!), AND (b) every other major EIM1 innovation.
   - Apply T1–T4 false-bedrock sieve (strip surface metaphors, separate prototype friction from exact channel-capacity / information-theoretic / scheduling theorems).
4. **Profound Inference Transfer Blueprint + Stage-1 Exact-Operator Kill Gate (`KG-335`):**
   - Translate the bare temporal/pause/emptiness/overlap bitfield operator into **3+ concrete, falsifiable inference architectures/algorithms** (not incremental tweaks — seek genuinely new inference objects that unlock multiple doors: e.g., explicit sub-token temporal/overlap/emptiness control registers for **asynchronous/speculative multi-stream decoding**, **variable-depth compute-pause / empty-slot skipping**, **KV-cache silence/emptiness compaction**, **overlap-aware speculative tree verification** extending `CrystalSpec`, or **multi-agent / multi-head parallel channel multiplexing**).
   - Pick the **strongest #1 candidate** (highest `EV/cost`, cleanest mathematical separation vs baseline) and run a **zero-cloud-cost exact-$\mathbb{Q}$ / deterministic Python Stage-1 probe** (`$0.00`, R4 0 bare asserts, matched null controls, explicit kill gate) testing whether the EIM1 temporal-dot operator strictly beats uniform-clock / standard-token baselines on measurable bits-per-event, overlap throughput, or pause-allocation efficiency!
5. **Disk Persistence (`SOP-7`):**
   - Write full report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/EIM1_PORTAL_EXCAVATION.md` (with `sha256` & exact code/data pointers).
   - Append portal entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`.
   - Also output a clean **plain-English / pure-discrete-math extract** (ZERO ML/inference keywords!) of the Braille-dot temporal coding problem at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/EIM1_PURE_MATH_CODING_SPEC.md` so we can optionally dispatch a pure information-theory / discrete-coding theorem check later under strict `H4` separation.

## Completion Protocol
Post a compact (`<= 8` lines, `<= 1500 B`) `[done]` receipt on the board with file paths, SHA-256, verdict on `KG-335`, top 3 findings, and whether the primary URL was publicly fetched or bot-gated, then park on `swarm_wait`.
