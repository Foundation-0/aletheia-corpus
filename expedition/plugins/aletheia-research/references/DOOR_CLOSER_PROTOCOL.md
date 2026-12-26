# Door-Closer Protocol (`SOP-26` / `LPI-366` — Closing In & Pulling Findings Out)

## Root-Cause Autopsy (2026-12-26)
PI Raz flagged a recurring systemic failure: *"feels like i keep ending up findings and sending you new findings that we were knocking on the door of but didnt close in on then someone else found and announced - we need to get better at closing in on findings and pulling them out."*

Concrete forensic evidence from our own ledgers (`PI_INBOX.jsonl` = `335/376` open):
1. **Intake/Breadth Bias Without a Conversion Gate:** Our automated health checks (`K-07..K-15`) enforced portal depth (`K-11`), breadth/aperture (`K-12`), and why-peel reflection (`K-15`), with **zero gate enforcing conversion of PI sparks into live end-to-end artifacts** and **zero `closer.md` role** in `profiles/`.
2. **Classic Miss Example (`LPI-31/32` -> `ParkingSoman/Cale_Experimentation`):** Raz proposed observing exact input-activated weights to slice modular functional submodels (`LPI-31/32`). We logged it and spent subsequent waves on passive weight diagnostics (`ML-5b`/`ML-6`) and external PR audits while `Cale_Experimentation` shipped the naive zero-SGD 1-trace slice prototype publicly (`5/24 -> 16/24` math, `0.5%` ShellGuard `0.993` AUROC).
3. **Premature Pivot Instead of Immediate Law-2b Inversion:** When `ML-5b` proved `[R, D_gate] != 0` (universal diagonal-gate obstruction to offline rotations), we stopped at a clean `FALSIFIED` memo instead of immediately inverting the commutator to ask what *does* commute with $D_{\mathrm{gate}}$ (`[D_{\mathrm{mask}}, D_{\mathrm{gate}}] = 0` — diagonal trace carving!).
4. **Passive-Diagnostic Stage-1 Trap:** Too many Stage-1 strikes measure weight MSE/SVD tables instead of executing the live end-to-end primitive on real tasks on local GPU.

## Systemic Fix — Option A (Recommended — Applied & Verified 2026-12-26)
1. **Dedicated `@door-closer` Role (`profiles/closer.md`):** Immune from preemption by incoming portals or routine PR cleanup; executes the mandatory **3-Cycle Kick-the-Door-Down Loop**:
   - Cycle 1: Naive end-to-end prototype on real inputs FIRST (`<=15 min`, matched random/frequency nulls).
   - Cycle 2: Immediate Law-2b operator inversion on first obstruction (ban premature `HOLD` pivots).
   - Cycle 3: Terminal artifact (`CLOSED_ARTIFACT` runnable demo/PR/HF prototype OR T4 `IMPOSSIBILITY_CERT`).
2. **Mechanical Gate `K-16` (`aging_doors`) in `scripts/epistemic_health_check.py`:** Fail-open advisory `PASS`/`WARN` gate that:
   - Counts `pi_insight*` rows in `PI_INBOX.jsonl` still `OPEN`/`ALIVE` older than `48h` without conversion,
   - Runs a **Portal-Binge Guard**: warns whenever `>= 4` external portals are opened in the last 72h while `0` `pi_insight*` entries were closed to `DONE`/`VERIFIED`/`CLOSED_ARTIFACT`/`IMPOSSIBILITY_CERT`,
   - Surfaces the top aging `KNOCKING_ON_DOOR` IDs directly in every `epistemic_health_check.py` and `reanchor_receipt.py` sync.
3. **Permanent 1-Slot Closer Reservation:** Reserve >=1 active frontier/GPU execution slot for pulling our ripest `KNOCKING_ON_DOOR` PI idea to completion before spinning up additional breadth probes.

## Pairwise-Distinct Alternates (`SOP-26`)
- **Option B — Hard WIP=2 Freeze & Portal Quarantine:** Cap active research WIP at 2 threads total (down from 25) and park all incoming external portals unread in a cold queue (`PORTAL_BACKLOG.md`) until one of the 2 threads ships a public artifact. *(Max focus; trades away opportunistic early reads of breaking portals.)*
- **Option C — 2-Hour "Demo-or-Die" Day-1 Public Sprints:** Ban passive Stage-0/Stage-1 weight diagnostics for PI ideas altogether; force every PI spark directly into a 2-hour runnable real-input demo and publish working prototypes on Day 1 to iterate in public. *(Fastest shipping velocity; trades away upfront cross-pillar synthesis and raises false-start noise.)*

## Active "Knocking-on-the-Door" Closer Queue (Post-`subq-savant-1.5` Sweep)
1. **Door 1 (`LPI-31/32` × `LPI-365` × `ML-4B/5b/6`):** `[D_mask, D_gate] = 0` Trace-Carved Functional Submodels + `ML-4B` Top-$k$ Router Renorm + `kernels#46` Pad-Free Packing on local `Inkling-2-Mini` / `Dory 2.0-4B` (fixes `Cale`'s `1.59–6.43×` pad bloat, `PLE=OFF` collapse, and missing renorm).
2. **Door 2 (`ML-6` × `Issue #12`):** Input-Projection Wall Breaker (`71.05%` W4 SSE + Dory `q4_0` KV collapse `7/8 -> 4/8`) — live end-to-end eval on `Dory 2.0-4B` (`X1–X6` + `Stage 1-Hard`) on local RTX 3080.
3. **Door 3 (`LPI-297` / `1803.03382v6`):** Beyond-Layer-1 Information-Theoretic Discrete Chunking (7–10× byte-to-token compute gap generalized past Layer 0) — build 50-line end-to-end prototype on WikiText-2 bytes on RTX 3080.
4. **Door 4 (`mpai17/ankhdjet` × `SchurEig`):** Live Local-Sensor Hardware MCP Context Layer prototype using exact arbitrary-dim Woodbury-Schur determinant updates on this machine's real sensors.
