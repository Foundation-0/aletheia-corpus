VALUE_GATE_CATEGORY: COMMERCIAL_PRODUCT
TANGIBLE_DELIVERABLE: Diagnose the Stage-2A.5 real-CAD accuracy collapse (17.05% acceptance, 1 parsed dim, 0 scales, 22.1s/page) inside private-data/blueprint-quotes/ and engineer a fast (<2s/page), deterministic vector-topology + SHX/VLM-verified quote extraction pipeline pushing real-sheet accuracy toward 100.0% with 0% silent errors.
WHY_FRONTIER_ULTRA: Local Neon worker executing strictly inside the private client vault to close the real-CAD domain gap on actual construction blueprints for PI's father & business partner.
ANTI_ROTE_CONFIRMATION: Zero standalone textbook cert repos and zero rote Lean codification; 100% real commercial product engineering.

# Brief: Strictly-Local Construction Blueprint Quote Extraction Architect (`[REDACTED_SECRET:private_org_ref]`)

Load worker profile `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.

## IRONCLAD PRIVACY & SECURITY BOUNDARY (`LPI-28` — ZERO EXCEPTIONS!)
- **ALL client files live ONLY inside `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/` (`chmod 700`).**
- **NEVER** copy, commit, print, post on the swarm board, upload, or send ANY client filenames, customer names, street addresses, raw prices, PDF contents, or screenshots outside `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/`!
- **NEVER** invoke external cloud CLIs (`codex`, `claude`, `qwen`, `vibe`, `hermes`, `opencode`, `muse`, `devin`) on anything inside `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/`! Keep ALL private data strictly local on this workstation!
- On the swarm board and in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_BLUEPRINT_QUOTE_ENGINE_DEC12.md`, report **ONLY anonymized aggregate metrics** (`RealSheet-01..05` SHA16 prefixes, accuracy %, latency ms/page, structural failure-class counts, zero client-identifying strings!).

## Mission: Close the Real-CAD Domain Gap Toward **100.0% Exact Verified Quote Extraction**
In `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/PRIVATE_STAGE2A5_EVAL_DEC11.md`, our Stage-2A.5 synthetic micro-model achieved ONLY:
- `17.05%` acceptance (`min_conf >= 0.80`), `1` parsed dimension across 5 real pages (`0` at `>= 0.80`), `0` scales parsed, **`22.1s/page`** decode latency!

**Your Job (Work Strictly Inside `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/`):**
1. **Deep Root-Cause Diagnosis (`PRIVATE_AUDIT_DEC11.md`, `PRIVATE_STAGE2A5_EVAL_DEC11.md`, `src/`, `raw/`, `inventory_private.json`):**
   - Inspect WHY the real blueprint PDFs failed so sharply:
     a. Are there embedded PDF text streams, optional-content layers (OCGs), annotations, or XObjects that Stage-2A.5 ignored?
     b. For stroked vector text (AutoCAD SHX/Romans polylines), what are the exact stroke topologies, line weights, colors, font heights, and orientations?
     c. How are **ground-truth measurements & quotes** structured in `inventory_private.json` / `raw/` (wall LF, roof/floor SF, counts, openings, line-item unit prices -> total quote)?
2. **Design & Build the Fast, Zero-Silent-Error Real-CAD Pipeline (Stage 3):**
   - Remember PI's requirement: *"fast and cost-effective repeatable full-accuracy process to read blueprints and extract quotes in an automated manner... smallest fastest most efficient possible model that can do this, while maintaining 100% accuracy (an error in quoting construction jobs can be very costly)."*
   - Fuse:
     1. **Fast Exact PDF/Vector Extraction** (`PyMuPDF`/`pypdfium2` + spatial-hash clutter pruning + exact stroke-width/color/layer separation — cut `22.1s/page` down to `<2s/page`!).
     2. **High-Accuracy Dimension, Label & Scale Extraction:** If PDF text exists, extract exact coordinates directly; for stroked SHX vector text, evaluate BOTH (i) deterministic topological SHX stroke matching / local high-res crop OCR (`tesseract` / lightweight local recognizer / vector-to-char renderer on ONLY the compact dimension/title-block crops!) AND (ii) exact architectural scale & dimension-chain closure checks (sum of sub-dimensions == overall dimension, consistent `pt-to-foot` ratio across all chains!).
     3. **`ahrazzle/soko`-Inspired Exact Geometric Closure & Abstention Guard:** Read `[REDACTED_SECRET:unix_home_path]/Projects/soko-excavate` (public repo!) for planar corridor/cycle ideas; enforce deterministic geometric cross-verification so EVERY extracted measurement is double-checked (vector length × verified scale == parsed dimension text!) and ANY discrepancy flags `ABSTAIN` with exact page+bbox rather than silently outputting a wrong dollar quote!
   - Also check if `[REDACTED_SECRET:unix_home_path]/Projects/cad-vector-takeoff` (being built cleanly with zero client data by a parallel task) has shipped reusable generic CAD vector-SHX / planar cycle modules you can import locally!
3. **Evaluate Honestly Against Private Ground-Truth Quotes (Held-Out / Cross-Validated):**
   - Measure: (a) dimension recall & exact-match accuracy, (b) scale accuracy, (c) quote-line-item & total-dollar exact accuracy (within `$0` / tolerance), (d) **silent-error rate (target: `0.00%`!)**, and (e) latency ms/page!
   - Write full detailed private eval ONLY to `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/PRIVATE_STAGE3_EVAL_DEC12.md` (`chmod 600`!).
   - Write an **ANONYMIZED, ZERO-CLIENT-DATA** `<=20`-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_BLUEPRINT_QUOTE_ENGINE_DEC12.md` (strictly aggregate metrics + engineering architecture + next steps — ZERO client names/prices/addresses/filenames!).
   - Post a `<=8`-line anonymized `[done]` message to the swarm board and call `swarm_wait` in the same final turn.
