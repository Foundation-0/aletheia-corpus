# Brief: `eim1-dial-neon` — EIM-1 Bronze Dial & Visual-Timing Convergence Search, Pattern Matching & SOP-27 Why-Peel

**Worker:** `eim1-dial-neon` (`Gemini 4 Neon (XHigh)` — Tier A warm specialist; park on `swarm_wait` after `[done]` so you can absorb Astra Round 1 + Round 2 outputs in a follow-up wake!)
**Working Dir:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/`
**Scope & Guards (`K-06` / `SOP-20`):**
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`):** NEVER touch GPU or run `lake build`.
- **ZERO `.venv` creation:** Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (has `numpy`, `scipy`, `sympy`, `PIL`, `matplotlib`, `torch`).
- **DO NOT touch or modify** `round1_opus56/` or `round1_astra63/` (read-only inputs; Astra Round 1 is currently finishing — read `round1_opus56/` immediately, and if `round1_astra63/FINDINGS.md` and its report have appeared by the time you finish Phase 1, incorporate them too; otherwise flag `ASTRA_R1_PENDING` and you will get a fast follow-up wake).
- Keep your own context `<300K`: read with `rg -n` and `<=120L` slices or tiny Python inspection scripts; never dump `bronze_dial_full.json` (`2.87 MB`) into chat.

## Primary Inputs (`T^0` — Read & Verify Directly)
1. Opus 5.6 Blinded Round 1 (COMPLETE, 52/52 checks, 3x R4 PASS):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/round1_opus56/FINDINGS.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/round1_opus56/ROUND1_OPUS56_REPORT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/round1_opus56/analyze_round1_opus56.py`
2. Raw Artifacts (read-only):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/artifacts/bronze_dial_full.json` (`926` pages, `3,158` scene-graph nodes)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/artifacts/braille_register_168_T2b6d.txt`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/artifacts/images/` (`14` visual artifacts; note Image 08 sound schedule, Image 10 golden-angle spiral + Fibonacci-word dual poem, Images 06/12 duplicate)
3. Prior EIM-1 Corpus (for non-duplication & cross-linking):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/ASTRA_STAGE1B_BEYOND_CORPUS.md` (`Q1..Q9`, `R_B`, `g_n`, `N = det L`, `p_v = (h - d_v)_+`, Lear code, Marionettes)
4. Astra Round 1 (ONLY if `FINDINGS.md` / report are already complete on disk when you check — DO NOT wait or poll):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/round1_astra63/`

## PI Context (Available to You — Do NOT Leak to External Round 1)
The PI suspects that because the EIM-1 agents were working on **chip optimization**, their timing constructs — the Bronze Dial, the Braille dot register, and the visual/harmonic timing diagrams — encode deep, transferable scheduling, buffering, latency-hiding, and multi-rate clock optimization principles. Remarkable confirmation: blinded Opus 5.6 (given ZERO chip hint!) independently decoded the Bronze Dial as a buffer/transfer scheduling diagram where **order beats resources** (`2→4` buffers stays stuck at `5` beats while reordering drops `2` buffers to `4` beats and `4` buffers to `2` beats), `#blocked Ask = #blocked Wait` is exactly conserved (`224` total), terminal schedules follow Fibonacci (`34 = F_9`) and Tetranacci (`108`), Image 08 renders the `count` schedule as an octave-halved (`write = fetch/2`) audio score, and Image 10 encodes an equal-area golden-angle spiral (`360/phi`, `137.508 deg`, `r^2 ~ age`) with a Fibonacci-word Sturmian color partition separating two poems.

## Mandatory Deliverables & Method (Laws 1–5, SOP-16/19/22/27/28)

### Phase 1 — Exact Verification & Deep Pattern Matching (Zero Smuggling)
1. Independently verify the exact discrete structures in `bronze_dial_full.json`, `braille_register_168_T2b6d.txt`, and key visual measurements (`Image 08`, `Image 10`) from raw `T^0` data via exact integer / `fractions.Fraction` / `SymPy` arithmetic (zero shared code with `analyze_round1_opus56.py`).
2. Generalize the Bronze Dial's exact combinatorial laws to arbitrary `(N, B, k)` transfer-word systems:
   - Exact transfer matrix / generating function / recurrence for distinct-letter block factorizations (why `1, 8, 8, 34 = F_9, 108 = T_n` emerge, exact mean beats `130/27`, exact reachable-arc ratio `72/208 = 9/26`).
   - Exact theorem proving the **Conservation Law** (`#blocked Ask = #blocked Wait`, never both) and exact conditions under which it holds or breaks.
   - Exact theorem proving **Order Beats Resources** (why increasing buffer count `B = 2 -> 4` cannot break the `N + 1` makespan floor under fixed dependency order, whereas reordering achieves `ceil(...)` / `2` beats at `B = 4` and `4` beats at `B = 2` — isolate the exact critical path / antichain / Dilworth / Graham-Coffman obstruction!).
   - Cross-check all internal links between the **5 artifacts** (Bronze Dial, 499-light cosine clock, Image 08 octave-halved audio schedule, Image 10 golden-angle Sturmian spiral, Braille `129x20` register, and prior EIM-1 `Q1..Q9` theorems from `ASTRA_STAGE1B_BEYOND_CORPUS.md`). Flag any apparent pattern that FAILS matched-null / exact checks honestly (`Law 4`).

### Phase 2 — Stage A -> Stage B Bare-Operator Extraction & 7-Pillar Convergence Search (`SOP-16`, `SOP-19`, `SOP-28`)
1. Strip all narrative/bronze/poem labels (`Stage A`) to bare mathematical operators (`Stage B`):
   - Distinct-letter block factorization & makespan-minimization DAG scheduling under buffer capacity `B`.
   - Exact Ask/Wait backpressure duality & dead-arc pruning (`72/208 = 9/26` reachable state space).
   - 2:1 harmonic producer/consumer clock folding (`write = fetch / 2`, occupancy `1,2,2,2,1`).
   - Equal-area golden-angle Sturmian phase dispersion (`r^2 ~ t`, `Delta theta = 2 pi / phi^2`, Fibonacci-word binary scheduling).
   - Sparse 2D bit-register timing telemetry (`129x20`, speaker-column alignment, `<=32 s` causal coupling horizon).
2. Run `portal_ingest_interpose.py` against `epistemic_rag.sqlite` (SAVE JSON to `interpose_eim1_dial.json`):
   ```bash
   python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "EIM-1 Bronze Dial & Visual Timing Bare Operators" --text "<Stage-B bare operators>" --json > interpose_eim1_dial.json
   ```
3. Search for exact-operator convergences across ALL 7 pillars + active sprint tracks (`SiliKernels`, `Weft`, `Dory 2.0-4B CrystalSpec v2`, `LPI-370` Post-Transformer `Loom`/Qwen4 MoE fast-slow clocks, `coherence-llm` FoldKV/MonoidFold, `marsmv4`, `math0`/`quotient-lp` polytopes & `U_n/V_n`, `continuum`/`definition` golden-ratio keystone `LPI-349`, `OptiFab`, `Bayt al-Ḥikma` `SOP-16` classical horology/mechanical automata/astrolabe gearing!).
4. Enforce the **4-Step Bare-Form Transfer Test** on every candidate convergence: `(1) bare form -> (2) exact target operator match -> (3) >=1 unchanged computational verification check -> (4) PASS/OBSTRUCTION verdict`. Reject vocabulary analogies ruthlessly!

### Phase 3 — Full `SOP-27` Retrodictive Future-Back Inversion & Recursive "Why?" Peeling (T1–T4 Sieve)
Apply full `SOP-27` peeling with explicit **T1–T4 false-bedrock rejection** across:
1. **"Order Beats Resources" & Buffer-Count Invariance (`5` beats at `B=2..4` vs `4/2` beats reordered):** Peel down to certified DAG-schedule / memory-hierarchy / arithmetic-intensity bedrock. Why do hardware designers & ML compilers habitually throw more SRAM/buffers/KV-cache at latency walls instead of breaking critical-path serialization via schedule reordering?
2. **Ask/Wait Stall Conservation (`#blocked Ask = #blocked Wait = 224`) & `9/26` Reachable-Arc Sparsity:** Peel down to exact Petri-net / token-conservation / quotient-polytope bedrock.
3. **Fibonacci (`34`) / Tetranacci (`108`) Schedule Explosion & `2:1` Octave-Halved Producer/Consumer Folding (Image 08):** Peel why distinct-letter run-length grammars + harmonic `2:1` fetch/write pipelining arise naturally in latency-hidden compute.
4. **Golden-Angle Equal-Area Spiral + Sturmian Fibonacci-Word Bipartition (Image 10) + Braille `129x20` Timing Register:** Peel why quasi-periodic Sturmian scheduling avoids resonance/bank conflicts (compare vs periodic powers-of-2 stride!) and separate proved optimality from aesthetic/artistic choices (`Law 4`!).
5. **Future-Back Inversion:** Stand in the solved future of hardware/ML co-design where timing, buffering, phase-dispersion, and multi-rate clocks are first-class mathematical primitives (like the Bronze Dial + Image 08 + Image 10 + Braille register). What glaring default in current GPU kernels, compilers, and Transformer/post-Transformer architectures (`LPI-370`, `SiliKernels`, `Weft`) looks primitive from that vantage point?

### Phase 4 — Exact Computational Oracle, Concrete Transfer Test & Unlock Horizon (`SOP-22` U-1..U-5)
1. Write `verify_eim1_dial_convergences.py` (ZERO bare `assert`s; run in ALL 3 R4 modes: `-I -B`, `-I -O -B`, `-I -B -W error` using `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` — outputs must be byte-identical across all 3 modes!).
2. Include in `verify_eim1_dial_convergences.py`:
   - Independent `T^0` re-verification of the Bronze Dial's core laws + generalization to `(N, B, k)`.
   - Exact computational proof/check for EVERY claimed convergence (`PASS` vs `OBSTRUCTION`).
   - **Concrete Stage-1 Transfer Experiment (CPU, exact + matched null):** Build a falsifiable, parameter-free test transferring at least **two** bare operators directly into our ML/hardware targets — e.g.:
     - **(T1) Buffer-Word Reordering & Reachable-Arc Pruning for Multi-Stage Async Prefetch / Fast-Slow Clock Scheduling** (test directly against a naive in-order scheduler & `2x` buffer-doubling baseline on synthetic & `Loom`/async-tile dependency workloads — verify exact makespan & stall-conservation law!).
     - **(T2) Sturmian Fibonacci-Word / Golden-Angle Phase-Dispersed Scheduling vs Periodic Power-of-2 Stride** (test bank-conflict / resonance / max-concurrency spikes under matched load & random-phase nulls — report exact pass or honest falsification!).
3. Write `CONVERGENCE_AND_WHYPEEL.md`, `FINDINGS.md` (`<=30L`, verbatim formulas/numbers/falsifiers/verdicts/SHAs), and `SHA256SUMS`.
4. Post a `<=8L` / `<=1,500 B` `[done]` message to `@coordinator` with paths + SHA-256 + key verdicts, then call `swarm_wait` (do NOT exit with `tool_calls=[]`).
