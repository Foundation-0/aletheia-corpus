# Wave-23 Unified Cross-Org Portal Weaver (`wave23-weaver`)

## Mission (CPU-Only, Zero GPU/PyTorch/Claude)
Synthesize ALL 5 completed Wave-23 & `SOP-10` Backfill reports plus the `Foundation-0` Cross-Pollination Map into one canonical cross-org convergence map, and register all new portals and Smith-ranked experiments cleanly onto disk so zero threads are ever lost.

## Inputs (Read in Bounded `<= 120L` Slices; Keep Context `< 300K`)
1. `$HOME/Projects/expedition/scratch/PORTALS_P242_SILICON_MOE.md` (`53752267...`) + `p242_silicon_link_dag.json`
2. `$HOME/Projects/expedition/scratch/PORTALS_P242_MATH_EVAL.md` (`6ea91d95...`) + `p242_math_eval_link_dag.json`
3. `$HOME/Projects/expedition/scratch/PORTALS_P243_MATH_COLONY.md` (`d43a4f66...`) + `p243_math_colony_link_dag.json`
4. `$HOME/Projects/expedition/scratch/PORTALS_P244_DEMOLAB_NVCLOCK.md` (`8a6e2c11...`) + `p244_demolab_nvclock_link_dag.json`
5. `$HOME/Projects/expedition/scratch/PORTALS_SOP10_BACKFILL_W22.md` (`1a30a5e6...`) + `sop10_backfill_link_dag.json`
6. `$HOME/Projects/expedition/scratch/FOUNDATION0_CROSS_POLLINATION_MAP.md` (`731b09c6...`)
7. Tail (`<= 40L` only!) of `$HOME/Projects/expedition/cartography/frontier_portals.md` and `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` to verify exact portal numbering and queue entry schema before appending.

## Required Deliverables
1. **`$HOME/Projects/expedition/scratch/WAVE23_UNIFIED_CONVERGENCE_MAP.md`:**
   - **Section 1 — Master Portal & DAG Registry Table:** All Wave-23 portals (`P242a..g`, `P243a..e`, `P244a..b`, `SOP-10` Backfill `0thernes`/`KenWuqianghao`/`LuminaBench`), aggregate link-DAG totals (`nodes/edges`, all `cycle_free=True`), `isPrivate=false` verification, and exact artifact SHA-256s.
   - **Section 2 — Cross-Portal Exact-Operator Triangles (Law 5 — Zero Vocabulary Smuggling!):** Explicitly map the multi-portal collisions uncovered across reports (with exact formulas/code objects AND explicit Law-5 obstructions where they diverge):
     - **Triangle 1 (Bit-Exact Integer Silicon & Fault-Tolerant Quantization):** `colony.technology Exact16 U8U8` ($n \le 33{,}025$) $\cap$ `llm.asm #29 Zen 4 FAST_Q8=1 drift` $\cap$ `colony SECDED(72,64) 120-LUT6 + Freivalds/spare-row` $\cap$ `Moissanite-Labs` (`SiliKernels`, `SiliQuant`, `SiliGemma`, `SiliQwen 2.0`, `SiliSphere`).
     - **Triangle 2 (Structured Rotations, Had.16.3 Prior-Art & Sparse Delta-Patching):** `Tess-4.5 145-tensor BF16 delta` (`~1.0-1.5 GiB` `.slqi` on `Silqing`) $\cap$ `trymirai/uzu H_N(D H_32)` + `AsyncStager` $\cap$ `kenwu-lab Had.16.3 -3/7` $\cap$ `0thernes/barker-hadamard 0-Choice CH-16` $\cap$ `Foundation-0/quotient-lp-bounds PR#5` 1-cochain Farkas peeling (`EXP-Q96`).
     - **Triangle 3 (Zero-Backprop Training & Calibrated Surrogates):** `anpaure/pretraining-index` + DCLM Fig. 5 (`L_ans` vs `L_MCF`) $\cap$ `anpaure/rl-no-backward#1 FO-NPG` (`69.141%` vs `70.703%`) $\cap$ `Integral DeltaNet` (`arXiv:2611.32063v1`) $\cap$ `Track S200` / `SiliTrain` / `SiliLoop` / `aletheia CS-04`.
     - **Triangle 4 (Hardware Telemetry, Bare-Metal Canaries & Clock Regimes):** `kuraneko1/nvidia-idle-clock` (`P-states` + 64-bit `CurrentClocksThrottleReasons` + `SETTLE_S=0.3s`) $\cap$ `FBR-RAM-Downloader` (`NO_READ` multicast + `hi-lo-hi <=50us` jitter-filtered meter) $\cap$ `llm.asm` (`21 KB` INT8 eBPF watchdog + Ring-`-1` `validate_patch_bytes`) $\cap$ `Moissanite-Labs/silisense` & `host_resource_guard.py`.
     - **Triangle 5 (Epistemic Verification, Formal Proof Audits & Deep Research DAGs):** `google-gemini/demolab` + `gemini-skills` (`aletheia/research_dag.py`) $\cap$ `pequalnp-proofs` (`runner-strips`/`rejudge-from-main`/`outside-guard`) $\cap$ `P243a` (`finite_response.pdf` vs `P212`) $\cap$ `P242f` (`DetDLP`/`prove2.me`) $\cap$ `Foundation-0/aletheia`.
     - **Triangle 6 (Pure Math, Curvature Lattices & Heritage `SOP-16`):** `P243e` Petersen $4/3$ snark + `P243b..c` (`Aquarius` $\mathbb{Z}/12\mathbb{Z}$, `Winding` $W_5/W_{10}$) $\cap$ `0thernes` (`apollonian-sandpile-markov`, `quantum-phasespace-rigidity`, `monodromia`) $\cap$ `LuminaBench` (`+4` new solves) $\cap$ `kenwu-lab#27` $\cap$ `Foundation-0/{math0, quotient-lp-bounds, incentre-lattices, fractals, point-charges, continuum, bayt-al-hikma}`.
   - **Section 3 — Master Pure-$\mathbb{Q}$ Smith `EV/cost` Priority Queue (`GPU` vs `CPU/Math/Infra` Split):** Compute exact `fractions.Fraction` Smith `EV/cost` ranking across ALL queued experiments (`EXP-Q96..Q102b`, `BACKFILL-L1..L3`) with strict GPU vs CPU lanes so `K-06` GPU scheduling and parallel CPU engineering tracks never collide.
2. **Append-Only Disk Registration (ZERO Prefix Mutation — Verify Prefix SHA-256 Intact!):**
   - Append Wave-23 + `SOP-10` Backfill portal blocks (`Portals 242..255+`) to `$HOME/Projects/expedition/cartography/frontier_portals.md`.
   - Append the unified Wave-23 + `SOP-10` experiment table (`EXP-Q99a..Q102b`, `BACKFILL-L1..L3`, noting `EXP-Q100a` ALREADY DISPATCHED as `Track S200`) to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.

## Verification Gates
- Verify existing prefix SHA-256 of BOTH `frontier_portals.md` and `EXPERIMENTATION_QUEUE.md` is 100% preserved byte-for-byte.
- Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` on `WAVE23_UNIFIED_CONVERGENCE_MAP.md`, `frontier_portals.md` (tail/staged snippet), and `EXPERIMENTATION_QUEUE.md` (tail/staged snippet) — **`0` `unix_home_path` leaks, `0` CRLF, `0` safety findings!**
- Never edit `AUDIT_LOG.md`, `VALUE_CAPTURE_LEDGER.json`, or any `track-s*` files.
- End by posting a `<= 12`-line `@coordinator [done]` summary (file SHA-256s, prefix-intact proof, top 3 GPU + top 3 CPU next tracks, `audit-check` PASS) AND calling `swarm_wait` in the same final turn!
