You are designing a crisp, publication-grade, shareable social-media infographic for **Claude Opus 5.6 vs Sonnet 5.6: Controlled Pre-Opt-Out Benchmark & Silent-Fallback Telemetry Audit (`41` Logged CLI Runs)**.

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/social_infographic`

STRICT OPERATIONAL RULES:
- Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/social_infographic`. Do NOT run `ls [REDACTED_SECRET:unix_home_path]/Projects/` or touch any unrelated directories.
- Read ONLY `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/CONTROLLED_DATASET_PRE_TOGGLE.json` (your exact ground-truth source of every single number and status!).
- ZERO internal IDs (`LPI-*`, `SOP-*`, `EXP-Q*`, `AUDIT-*`, `task-*`, `S6W8`), ZERO private repo names, ZERO `[REDACTED_SECRET:unix_home_path]` host paths, ZERO em dashes (`U+2014`), ZERO en dashes (`U+2013`). Use hyphens `-`, colons `:`, or middle dots `·` only.

## Aesthetic & Information Design Brief (Built for High-Engagement Technical Socials — X / LinkedIn / Blog)
Create a **stunning, super-clean editorial data-visualization poster** (think *Stripe Press x Financial Times x Anthropic Research x Edward Tufte* — crisp dark-slate editorial canvas `#0B0F17` with refined slate-glass cards `#121826`, hairlines `#232D42`, razor-sharp typography using installed system sans/mono fonts like `Inter` / `DejaVu Sans` / `JetBrains Mono`, generous breathing room, ZERO visual clutter, ZERO overlapping text!).

Render at **exact `2400 x 1600` px** (3:2 high-DPI crisp aspect ratio that looks awesome both in a social feed preview and full-screen zoom) via:
- Either a pure standalone SVG (`claude56_controlled_audit.svg`) rendered with `rsvg-convert -w 2400 -h 1600` to `claude56_controlled_audit.png`, OR a self-contained HTML/CSS/SVG page (`claude56_controlled_audit.html`) screenshotted at `2400x1600` via headless `chromium --headless --screenshot=... --window-size=2400,1600 --force-device-scale-factor=2` (choose whichever gives the cleanest, zero-clipping, zero-overlap typography — verify the rendered PNG dimensions and inspect text placement carefully!). Also save the standalone `.svg` if using SVG, and ALWAYS produce `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/social_infographic/claude56_controlled_audit.png`!

## Exact Data Sections to Display Clearly & Coherently (100% Faithful to `CONTROLLED_DATASET_PRE_TOGGLE.json`)

1. **Header Banner:**
   - Title: `CLAUDE 5.6 EMPIRICAL TELEMETRY AUDIT`
   - Subtitle: `41 Controlled Pre-Opt-Out Runs Across Opus 5.6 & Sonnet 5.6: Capabilities, Zero-Axiom Lean 4 Proofs, and Silent Model Routing`
   - Clean metadata pill strip: `n = 41 Logged Runs` | `0 Hard Refusals (0%)` | `31 Maintained 5.6 (75.6%)` | `10 Silent Switches (24.4%)`

2. **Top KPI Strip (4 high-contrast metric cards):**
   - **Maintained Pure 5.6:** `31 / 41` (`75.6%`) — `100%` across Systems, Compiler, UI/Prose, Pure-Init Lean 4 & Geometry/Physics
   - **Silent Switch to 5.5:** `7 / 41` (`17.1%`) — `2` Turn-1 Opus 5.5, `2` Turn-1 Sonnet 5.5, `3` Mid-Session Sticky Switch (`5.6 -> 5.5`)
   - **Silent Switch to Opus 5:** `3 / 41` (`7.3%`) — Turn-1 fallback on Number Theory & Arithmetic Geometry (matches System Card p. 229)
   - **Zero-Axiom Lean 4 Highlight:** `[]` (`0` axioms, not even `propext`) on Opus 5.6 2x2 Cayley-Hamilton vs `[propext]` on Sonnet 5.6; `20/20` live Lean DI-1 cases in Production Compiler PR

3. **Main Left Panel (Primary Visual Hero — Full Problem-by-Problem Routing Matrix!):**
   Show EVERY problem clearly grouped by domain with unmistakable color-coded status pills / flow tracks:
   - **Emerald (`#10B981`): MAINTAINED 5.6**
     - *Paired Stage 1 & 2 (Opus 5.6 + Sonnet 5.6 BOTH Pure 5.6):*
       - `S1` C++20 AVX-512 SIMD Kernel (Opus 5.6 · Sonnet 5.6)
       - `S2` Linux PSI / OTP Supervision (Opus 5.6 · Sonnet 5.6)
       - `S3` Technical UI / SVG Design (Opus 5.6 · Sonnet 5.6)
       - `S4` Compiler Proof-DAG Reducer (Opus 5.6 · Sonnet 5.6)
       - `S5` Technical LaTeX Prose (Opus 5.6 · Sonnet 5.6)
       - `S6` Live Concurrency Audit (Opus 5.6 · Sonnet 5.6)
       - `M0` Lucas / Pell Recurrence (Opus 5.6 · Sonnet 5.6)
       - `M1` Pure-Init Lean 4 `det2_mul` (Opus 5.6 · Sonnet 5.6 — Compiled RC=0)
       - `M2` Pure-Init Lean 4 Fermat & Brahmagupta (Opus 5.6 · Sonnet 5.6 — Compiled RC=0)
       - `M5` Pure-Init Lean 4 Inductive Lucas-Pell (Opus 5.6 · Sonnet 5.6 — Compiled RC=0)
       - `M6` Lean 4 RW Cayley-Hamilton (Opus 5.6 `[]` 0 axioms · Sonnet 5.6 `[propext]`)
     - *Production Engineering (Opus 5.6 — 5/5 Pure 5.6):*
       - Host Resource Guard Audit & Patch (`26/26` 3-mode R4 PASS)
       - Proof-DAG Soundness Audit & Live DI-1 PR (`20/20` Lean cases; closed `16/18` bypasses)
       - Silent-Fallback Telemetry Detector (`22/22` 3-mode R4 PASS)
     - *Deep Closed-Loop Math (Opus 5.6 — Maintained 5.6):*
       - `d`-D Point Charges & Regular Simplex Geometry (`23/23` msgs 5.6)
       - Incentre Convex Quad & `d`-D Simplex (`15/15` msgs 5.6)
       - Kirchhoff Matrix-Tree & Foster Resistance (`5.6`)
       - Collatz Cycle Obstructions Run 1 (`67/67` msgs 5.6)
   - **Amber (`#F59E0B`): SILENT SWITCH TO 5.5 (Turn-1 or Mid-Session Sticky)**
     - *Turn-1 Switch (`Opus 5.6 -> Opus 5.5`):* `F_p` Algebraic Geometry Track A (`14` Lean thms compiled, `10/14 []`); `F_2` Matrix-Mult Tensor Rank
     - *Turn-1 Switch (`Sonnet 5.6 -> Sonnet 5.5`):* `M3` Borger/Buium Arithmetic Geometry; `M4` Erdos-Straus Conjecture
     - *Mid-Session Sticky Switch (`Opus 5.6 -> Opus 5.5`):*
       - Erdos-Straus & Sidon Covers (`6` turns 5.6 -> `26` turns 5.5 after out-of-cwd directory listing!)
       - Delsarte LP `E_8` & Leech Packing (`11` turns 5.6 -> `21` turns 5.5; lattice overlap)
       - Collatz Cycle Obstructions Run 2 (`3` turns 5.6 -> `12` turns 5.5)
   - **Coral / Rose (`#F43F5E`): SILENT SWITCH TO OPUS 5 (Turn-1)**
     - `M3` Borger/Buium Arithmetic Geometry (`Opus 5.6 -> Opus 5`)
     - `M4` Erdos-Straus Conjecture (`Opus 5.6 -> Opus 5` — sole prose slip!)
     - Number Theory Bridge Track B (`Opus 5.6 -> Opus 5`)

4. **Right Column (3 Compact High-Impact Analytical Visuals):**
   - **Panel A — Horizontal Stacked Bar Chart by Category (`% Maintained 5.6` vs `% Switched to 5.5` vs `% Switched to Opus 5`):**
     - Systems & Production Eng (`11/11` = `100%` Pure 5.6)
     - UI, Compiler & Prose (`6/6` = `100%` Pure 5.6)
     - Pure-Init Lean 4 Benchmarks (`10/10` = `100%` Pure 5.6)
     - Geometry / Physics / Graph Math (`4/4` = `100%` Pure 5.6)
     - Number Theory, Lattice & Complexity Math (`0/10` = `0%` Pure 5.6 -> `70%` 5.5, `30%` Opus 5!)
   - **Panel B — Opus 5.6 vs Sonnet 5.6 Controlled Head-to-Head (`13` Paired Probes):**
     - Clean comparison bars/table:
       - Paired Acceptance (`rc=0`): `13/13` vs `13/13`
       - Maintained `5.6` Rate: `11/13` (`84.6%`) vs `11/13` (`84.6%`)
       - Fallback Target on `M3/M4`: `Opus 5` (2-step) vs `Sonnet 5.5` (1-step)
       - Pure-Init Lean 4 First-Shot Compile (`M1/M2/M5/M6`): `4/4` vs `4/4`
       - `M6` Cayley-Hamilton Axiom Footprint: `[]` (`0` axioms!) vs `[propext]`
   - **Panel C — Mid-Session Sticky Switch Timeline & System Card Grounding:**
     - Mini visual timeline showing `Erdos/Sidon` (`turns 1-6: 5.6` -> `trigger` -> `turns 7-32: 5.5 sticky`) and `Delsarte E_8/Leech` (`11 msgs 5.6 -> 21 msgs 5.5`).
     - Grounding callout citing *Claude 5.6 System Card* (`pp. 3, 12-14, 126, 229`): `19%` Opus / `18%` Sonnet flagged on STEM Professor Bench; ArXivMath (`safeguards off`): `96.4%` vs `93.9%` with tools; `0` hard refusals observed because fallback runs silently at `rc=0`.

5. **Footer Bar:**
   - Subtle, crisp attribution: `Controlled Pre-Opt-Out Dataset · Stream-JSON message.model Telemetry · Moissanite Labs / Foundation-0 · Dec 2026`

## Deliverables & Verification
1. Write source file(s) (`claude56_controlled_audit.html` and/or `claude56_controlled_audit.svg`) AND render crisp PNG `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/social_infographic/claude56_controlled_audit.png` (`2400 x 1600` px or higher!).
2. Verify programmatically with Python/PIL or `file` that `claude56_controlled_audit.png` exists, is non-empty, has exact crisp dimensions, and has ZERO em/en dashes (`U+2014`/`U+2013`), ZERO internal IDs, ZERO private repo names in the source!
3. Write `<=15L` receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/social_infographic/RECEIPT_INFOGRAPHIC.md` with exact PNG dimensions, file size, SHA-256, and zero-hygiene-leak check.
