# LPI-117: 4M-Context Corpus Recursion Run — Take Your Own Shot at Brushed-Past Major Theorems & Rank Deeper Frontier Targets (HOLD DEEPER WAVE FOR PI GREENLIGHT)

You are running on **`opencode/subq-savant-1.4-free` (4M context window)** specifically because our recent multi-week scientific & mathematical corpus is far too vast for 1M-context models to hold simultaneously without lossy chunking.

The PI has a strong scientific intuition and an explicit directive for you:
> *"I can't help but feel like we touched on a major theorem somewhere but brushed past it and kept going. Send subq savant on a corpus recursion run with its 4M context window limit please. Also get it to highlight the most promising areas for exploration by a better model (don't launch the deeper wave until I greenlight). Savant should take its own shot at identifying what we missed though, not just leave it for others."*

## Strict Guardrails
- **TAKE YOUR OWN REAL MATHEMATICAL SHOT — DO NOT JUST PASS THE BUCK!**
  - You are encouraged and expected to **formulate, derive, algebraically prove, and exact-$\mathbb{Z}/\mathbb{Q}$ verify** the top brushed-past theorems, missing lemmas, sharp constants, or cross-track operator unifications **yourself** right now inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/`!
  - Write a standalone deterministic exact verifier `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/verify_4m_recursion_unlocks.py` (`int`, `fractions.Fraction`, or SymPy via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, `0` bare `assert`s, `3x -I PASS`, emitting `CORPUS_RECURSION_4M_CERT.json` with SHA-256) to independently verify every theorem, identity, braid, or counterexample YOU crack on your own!
  - Honestly separate: **(1) What YOU cracked & exact-verified locally (`N1` local / `PROVED` / `FALSIFIED`)**, vs **(2) What remains genuinely open / needs a deeper frontier prover wave** (ranking the top targets for a stronger model).
- **HOLD DEEPER WAVE & EXTERNAL PUSHES FOR PI GREENLIGHT:**
  - Do **NOT** launch any deeper exploration wave, subagents, external CLIs, API calls, `lake build`, git pushes, or PRs (`EXTERNAL_PRS=0`, `LAKE_BUILDS=0`, `DEEPER_WAVE_LAUNCHED=NO`).
  - Only write your report, verifier, cert JSON, ranking JSON, and receipt inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/` (plus appending `LPI-117` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and a concise audit row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`).
- **Zero Law-5 Vocabulary Smuggling:** Every "brushed-past theorem", own proof attempt, or "cross-track convergence" MUST be grounded in **verbatim formulas, exact verified numbers, exact file paths/line ranges from disk**, and a **typed exact operator map** (Stage A label-stripping -> Stage B bare operator). Honestly discard superficial analogies!
- **Discovery naming discipline:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/REPORT_4M_CORPUS_RECURSION.md` (NOT `SOP27_WHY_PEEL_*`, do NOT call `--mark-peeled`, so if YOU crack a genuine new verified `N1` theorem, `LPI-108` will cleanly spot it!).
- **Hygiene:** `PYTHONDONTWRITEBYTECODE=1`, `0` pycache, `0` bare `assert`s, `0` `/home/<user>` path leaks inside reports/certs/scripts (use relative paths like `expedition/scratch/...` or GitHub `org/repo#PR`), `0` secrets, and run `$HOME/.local/bin/aletheia audit-check --safety-scan` on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/`!

## What to Ingest Across the 4M Context Window (DO NOT SKIM — READ PRIMARY SOURCES!)
Leverage your massive context budget systematically across **ALL major layers of our corpus**:
1. **Living Crystals, Frontiers & Ledgers (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/`):**
   - `crystals/coordinator_crystal.md`, `crystals/kaizen-core.md`
   - `PI_IDEAS_LEDGER.md`, `UNLOCK_FRONTIER.md`, `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `UPSTREAM_PR_QUEUE.md`
2. **Compiled Cross-Domain Knowledge Base (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/` or wherever the local `aletheia-corpus` mirror lives — check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/` and `[REDACTED_SECRET:unix_home_path]/Projects/`!):**
   - Inspect compiled domain findings, open obstructions, verified theorems, and historical discoveries across ALL 7 pillars:
     1. Pure Mathematics (`math0`, `quotient-lp-bounds`, `incentre-lattices`, `point-charges`, `gfq-codes`, `continuum`, `cave-expedition`, `all-r-fcq`)
     2. Quantization, Spectral Geometry & Representation (`SiliQuant`, `Weft`, `PC-WSC`, `SiliGoedel`, `transverse-interp`, `sleep-phase`)
     3. Hardware, Kernels, Quantum Passivity & Physical Geometry (`HoloSphere`, `SiliKernels`, `SiliSense`, `P538` $\mathbb{Q}[i]$ circuits, `FL & Schur`, `NeDO SO(3)`, Vector 4 Wilkinson/Kuramoto/orbital cliffs)
     4. Number Theory, $p$-adic & Tropicalization (`Track 1A`, `Bala`, `CM ASD`, `E6` tropicalization, `Faulhaber K=p-1`, `track1a_p3109`, Fermat-quotient carry wall `p <= 199`)
     5. Combinatorics, Automata, Coding & Logic (`Černý` connected-swap, `Trifference`, `Ruzsa` uniform progressions, `mgpai22`, `portal_freer_glazer` Vaught/T3/dim-10, `portal_1337_wave2` selector cycles / marble walk / PR `#2490`)
     6. Classical / Historical Scientific Heritage (`Bayt al-Ḥikma`, `api_bayt_physics_pilot2`, `S89`/`S90`)
     7. Meta-Epistemology & Verification (`Aletheia`, `S129` crystal decay, `OptiFab`)
3. **All Recent Deep Treatises, Reports & Receipts (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/`):**
   - Read ALL `SOP27_WHY_PEEL_*.md`, `REPORT_*.md`, `FINDINGS.md`, `FUTURE_BACK_UNLOCKS.md`, and `*_receipt.txt` files across recent directories (`portal_2612_22234`, `frontier_riesz_open_strike`, `frontier_tao_beyond_companion`, `braid_riesz_x_tao`, `depth3_allm_and_tao_asymptotic`, `portal_1337_dec16_wave`, `portal_1337_wave2`, `api_open_math_cascade_p2`, `api_open_math_cascade_p3`, `portal_freer_glazer`, `vector4_wilkinson_cliffs`, `autopeel_queue3`, `api_bayt_physics_pilot2`, and any earlier high-signal scratch/corpus folders!).
   - Read recent `verification/AUDIT_LOG.md` entries (especially `PARTIAL`, `OPEN`, `FALSIFIED`, and `N1` entries where we stopped right at a wall or moved on to the next portal!).

## Core Analytical Questions to Answer Rigorously
1. **PART 1 — TOP 10 "MAJOR THEOREMS WE TOUCHED AND BRUSHED PAST" (Ranked by Significance × Proximity):**
   Look specifically for **five failure modes of high-velocity research**:
   - **(A) The "90%-Proved General Theorem" Stop:** Where we verified `n = 4..8` or `p <= 199` or `D = 3..24` or 1–2 special cases, logged `"general case OPEN"`, and immediately jumped to a new portal when the proof ingredients were ALREADY sitting in another file!
   - **(B) The "Two Halves in Different Tracks" Split:** Where Track X proved Lemma 1 (e.g., an exact Schur-complement / tropical Newton polygon / Bellman / Faddeev–LeVerrier / moment-LP identity) and Track Y hit the EXACT dual obstruction days earlier or later — so putting them side-by-side immediately cracks an open theorem!
   - **(C) The "Disguised Classical Conjecture" Blindspot:** Where a local finite pattern, sharp rational constant, generating-function algebraicity, or boundary obstruction we verified is actually a **famous named open problem or major missing classification theorem** in disguise!
   - **(D) The "Falsified Claim Hiding a Deeper Law" (`SOP-25`):** Where an `N0` / `FALSIFIED` / `PARTIAL` result (like Vector 4's shift-vs-abstain split, or `N=6` breaking `N=2m-1`, or `p=17, 29` order `4, 3` lifts, or `R_1, R_2, R_3 = 1, 2, 3`) actually points to a MUCH bigger structural theorem we haven't formulated yet!
   - **(E) The "Unpulled Historical / Pre-Dec-15 Thread":** High-value threads from earlier in `aletheia-corpus` or `PI_IDEAS_LEDGER.md` that were quietly parked while hackathon / Palomar / Dec 15–16 waves took over, AND are now newly unlockable by our Dec 15–16 operators!

   For **EVERY** candidate in Part 1, provide:
   - Exact verbatim equations / verified numbers + exact relative file paths/PRs proving we already touched it;
   - Exact bare mathematical operator (`Stage A -> Stage B`);
   - **What we missed / why we brushed past it**;
   - **The Major Theorem Candidate** (stated crisply and falsifiably — exact hypothesis, conclusion, and honest novelty estimate `N1`/`N2` pending literature check);
   - **Exact 1-to-2 step proof attack / exact-$\mathbb{Z}/\mathbb{Q}$ kill gate** (what falsifies it in 10 minutes if wrong!).

2. **PART 2 — CROSS-CORPUS GRAND CONVERGENCE MAP (Strictly Zero Smuggling!):**
   - Identify the **top 3–5 genuine structural operator families** unifying our entire corpus (with explicit negative controls listing superficially similar tracks that do NOT unify!).
   - Highlight any **non-obvious 2-way or 3-way braids (`A x B` or `A x B x C`)** across pillars that have NOT been tested yet!

3. **PART 3 — PRIORITIZED ACTION MENU FOR PI GREENLIGHT (DO NOT EXECUTE!):**
   - Produce a crisp, decision-ready **Top 6–8 Frontier Strikes Table** designed specifically for a frontier prover model (`gpt-6.3-astra` `xhigh`/`ultra`, `claude-opus-5-5` `high`/`xhigh`, `qwen4-max`, or `Anthropic API Batch Instrument #1 Pilot 4`), specifying for each strike:
     - Strike ID & Title
     - Target Major Theorem / Open Problem
     - Why our corpus gives us an **unfair unique edge**
     - Recommended Model + Exact First Kill-Gate Experiment
     - Expected Value / Breakthrough Tier (`B2`/`B3`/`B4`) & Risk/Failure Mode.

## Output Files & Receipt
1. Full report (including Savant's own derivations, proofs, counterexamples, exact-verified discoveries, and ranked frontier map): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/REPORT_4M_CORPUS_RECURSION.md`
2. Savant's own exact-$\mathbb{Z}/\mathbb{Q}$ verifier + deterministic cert: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/verify_4m_recursion_unlocks.py` & `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/CORPUS_RECURSION_4M_CERT.json` (`3x -I PASS`, `0` bare asserts, `aletheia audit-check --safety-scan PASS`)
3. Machine-readable ranking for PI greenlight: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/FRONTIER_TARGETS_RANKED.json`
4. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (add `LPI-117` + refine `LPI-116` math-only pushback) and append a concise row to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
5. Write a concise executive receipt (<= 30 lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m_receipt.txt`
   containing:
   - Total files / bytes / tracks ingested in the 4M recursion pass
   - **Savant's Own Verified Shots (`N1` / `PROVED` / `FALSIFIED`):** exact theorems, formulas, or counterexamples Savant itself derived and exact-verified (`VERIFY_3X_I=PASS`, `CERT_SHA256=...`, `AUDIT_CHECK=PASS`)
   - Top 5 "Major Theorems Brushed Past" (1 crisp line each: exact formula/gap + why it's huge)
   - Top 5 Ranked Frontier Strikes awaiting PI greenlight (1 crisp line each: target + recommended model + first kill gate)
   - `REPORT=corpus_recursion_4m/REPORT_4M_CORPUS_RECURSION.md`
   - `JSON=corpus_recursion_4m/FRONTIER_TARGETS_RANKED.json`
   - `DEEPER_WAVE_LAUNCHED=NO`, `EXTERNAL_PRS=0`, `LAKE_BUILDS=0`, `PATH_LEAKS=0`, `BARE_ASSERTS=0`, `NO_PEEL_MARKED=YES`.
