# W19-HONE-VERGE-LOOPS: Excavate `Moissanite-Labs/hone`, `Foundation-0/verge`, and All Past Looping Accuracy/Quality-Amplification Mechanisms for Diffusion Synchronous Scan Cycles (LPI-232)

## Context & PI Directive
The PI spotted a deep structural convergence: **diffusion denoising is a synchronous global scan cycle** (updating the full canvas in lockstep each step, like a PLC scan cycle), and directed us to excavate:
1. **`Moissanite-Labs/hone`** (local clones + GitHub repo, ALL non-main branches and open PRs per SOP-9!)
2. **`Foundation-0/verge`** (local clones + GitHub repo, ALL non-main branches and open PRs per SOP-9!)
3. **All other looping / iterative accuracy- and quality-increasing processes across our past work** across our 6 public orgs (`Moissanite-Labs`, `Foundation-0`, `siliconcordat`, `aska-physical`, `Proven-Commons`, `ahrazzle`), local workspace (`$HOME/Projects/`, `$HOME/Projects/expedition/{cartography,scratch,publish,verification}/`), and recent ML/math portals (including `FERN-Looped-LM`, `muat`, test-time refinement loops, Newton-Schulz / Woodbury / Sinkhorn / Anderson / Aitken / fixed-point contraction loops, iterative verification / repair loops, horology escapement/regulator loops, residual damping, spectral sharpening, etc.).

## Read-Only Reference Context (Already Completed)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_FLOW_FLASH_FRESH.md` (and `REPORT_W19_FLOW_PLC_DIFFUSION_FRESH_FLASH.md` if helpful)

## Mission (Strict Aletheia Method: Laws 1-5, SOP-9, SOP-16, SOP-25, SOP-27)
1. **Complete Excavation of `Moissanite-Labs/hone` and `Foundation-0/verge`:**
   - Check local paths first (`find $HOME/Projects -maxdepth 3 -iname '*hone*' -o -iname '*verge*'`), AND check GitHub repos (`gh repo view`, branches, open PRs, key source files, theorems, benchmarks, scripts).
   - Read the actual implementation code, exact equations, loop invariants, convergence proofs, failure modes, and experimental metrics (0 title-memory guessing!).
2. **Wide-Aperture Corpus Excavation for Other Looping Quality-Gain Mechanisms:**
   - Use your 4M context to systematically search across our org repos and local `expedition/` archives for EVERY looping/iterative refinement mechanism that increases accuracy, stability, or convergence quality (e.g., looped transformers / `FERN-Looped-LM`, iterative quantization/whitening loops, Sinkhorn/doubly-stochastic scaling loops, Newton-Schulz/polar iteration, Anderson/DIIS/extrapolation loops, self-verifying / residual-contraction loops, horology escapement/phase-lock loops, Bayt al-Hikma classical iterative root/series refinement `SOP-16`, iterative LP/projection loops, etc.).
   - Rank the top mechanisms by **exact structural fit** to a diffusion synchronous scan cycle (both discrete masked dLLMs like Dream/MDLM/LLaDA and continuous flow-matching DiT/SiT).
3. **Law-5 Domain-Stripped Bare-Operator Table (`Stage A -> B`, 0 Vocabulary Smuggling):**
   - For `hone`, `verge`, and every top recovered looping mechanism, strip all branding/metaphors and write the exact mathematical map:
     - State space `X`, single-scan operator `T_k : X -> X`, feedback/residual/verifier signal `r_k`, contraction / Lyapunov condition (when does `||T_k(x) - x*|| < ||x - x*||`?), stopping / latching / unlatching rule, and **exact failure mode** (over-sharpening, error amplification, mode collapse, limit-cycle oscillation, hallucinated self-consistency).
   - Map explicitly how each stripped operator plugs into a **Diffusion Synchronous Scan Cycle** alongside PLC SR-latches, hysteresis (`Delta > 2*delta`), contradiction-reset interlocks, and Control-Barrier projections (`Pi_C`).
4. **SOP-27 Recursive "Why?" & False-Bedrock Peel (`T1-T4`):**
   - Why do some iterative loops provably improve quality (`hone`, `verge`, contractive resolvents) while naive test-time looping / self-refinement degrades or collapses?
   - Isolate the exact algebraic separation between:
     - **Verified / Contractive Looping** (external verifier, conserved invariant, monotone energy/CBF projection, Tweedie/Woodbury spectral contraction, or cross-channel discrepancy gate)
     - **Echo-Chamber / Divergent Looping** (unverified self-scoring with non-expansive or expansive Jacobian `rho(J) >= 1`, where looping amplifies systematic bias!).
   - Tag every layer `CERTIFIED_BEDROCK` vs `FALSE_BEDROCK_SUSPECT`.
5. **Exact-Q Machine Verification (`scripts/verify_hone_verge_diffusion_loops.py`):**
   - Pure stdlib exact rational (`fractions.Fraction`, `int`) verification script, **0 floats**, **0 bare `assert`s**, deterministic (`3x` byte-identical under `-I -B`, `-I -O -B`, `-I -B -W error` saved to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w19loops_r4/out_{A,B,C}.txt`).
   - Test the actual bare operators extracted from `hone`, `verge`, and at least 2 sibling loop mechanisms inside a unified exact-Q **Diffusion Synchronous Scan Cycle** toy benchmark (both positive convergence cases AND negative controls / adversarial nulls showing exact conditions where naive looping diverges or collapses into false fixed points!).
6. **Braid-Ready Integration Blueprint:**
   - Give concrete, falsifiable Stage-1 experiments + hard kill gates showing how to test `hone` + `verge` + Flow-PLC operators on a local CPU/GPU diffusion loop (both synthetic/small-scale from-scratch DiT/dLLM and frozen open-weight dLLM decoding).

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_HONE_VERGE_DIFFUSION_LOOPS.md` (comprehensive technical report, ZERO em dashes `\u2014`, exact file/commit/PR citations).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/verify_hone_verge_diffusion_loops.py` (exact-Q verifier + `3x` R4 parity logs in `w19loops_r4/out_{A,B,C}.txt`).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_HONE_VERGE_LOOPS.md` (strictly `<= 16` lines: exact PASS/FAIL counts, SHA-256 parity, top operators recovered from `hone`, `verge`, and sibling repos, top negative control / obstruction, and paths).

## Hard Constraints
- Zero em dashes (`\u2014`) in any generated file.
- Zero writes to `/tmp` (use `$HOME/Projects/expedition/scratch/lpi206_ml_campaign/`).
- Zero weight downloads, zero paid API spend, zero edits to external repos (read-only excavation + writing only the 3 deliverables above).
- Keep your final stdout reply concise (`<= 12` lines).
