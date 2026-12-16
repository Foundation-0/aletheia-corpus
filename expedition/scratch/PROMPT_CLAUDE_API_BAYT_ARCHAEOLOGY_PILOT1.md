Task: Build and execute **Pilot 1** of **API Instrument #2 (`Bayt al-Ḥikma` Mass Historical Mathematics Archaeology)** using our newly approved Anthropic API credit grant (`$1,500` total; `$500` expiring ~1 month), STRICTLY non-chat, STRICTLY `H4`-compliant (100% historical mathematics/astronomy/optics — ZERO ML/RL/quant/inference/WSP!), with a **HARD SPEND CIRCUIT BREAKER of `$10.00` USD** (`--max-usd 10.00`)!

## Security & Secret Hygiene (MANDATORY — ZERO LEAKS!)
- NEVER print, log, echo, commit, or embed ANY API key bytes, prefixes, hashes, or HTTP auth headers anywhere (stdout, stderr, logs, JSON, reports, or receipts!).
- Your Python engine MUST read the Anthropic API key strictly in-memory via:
  `key = (Path.home() / "Documents/aletheia/setup/chabi/claude.txt").read_text(encoding="utf-8-sig").strip()`
  (If `claude.txt` has multiple lines like `KEY=...` or a single `sk-ant-...` token, parse cleanly in memory without EVER printing the line!).

## Engineering Architecture (`$HOME/Projects/expedition/scratch/api_bayt_archaeology/bayt_batch_archaeology.py`)
1. **Live Model Discovery (`$0.00`):** First call `GET https://api.anthropic.com/v1/models` (`anthropic-version: 2023-06-01`, `x-api-key: key`) using Python stdlib `urllib.request` (works cleanly under `python3 -I -B`, zero external packages required!) to discover the EXACT live Haiku-tier (fast/cheap) and Sonnet/Opus-tier (frontier) model IDs available on this account, plus verify Message Batches (`POST https://api.anthropic.com/v1/messages/batches`) works cleanly!
2. **Corpus Sampling (`$HOME/hf-datasets/islamic-scientific-heritage-text/`):**
   - Inspect files inside `03_mathematics/`, `02_astronomy/`, `04_optics_mechanics_chemistry/`, and `04_physics_optics/` (and `README.md` / `catalogs_and_indexes/`).
   - Deterministically sample **`120` rich, high-signal mathematical/geometrical/astronomical/optical text chunks** (`~1,500–3,500` chars each, spanning Al-Kāshī, Al-Karajī, Al-Bīrūnī, Al-Būzjānī, Ibn ʿIrāq, Al-Kindī, Omar Khayyām, Ibn Sīnā, Ibn al-Haytham / optics, British Library math manuscripts, Fuat Sezgin GAS math — prioritizing actual technical/mathematical passages over pure bibliographic headers!).
   - Save the deterministic sampled manifest (`PILOT1_MANIFEST.jsonl` with chunk ID, relative path inside dataset, author/work metadata, char length, sha256).
3. **Stage 1 — Message Batch Extraction (`50%` off) + Ephemeral Prompt Caching (`90%` off) on Fast/Cheap Haiku-tier Model:**
   - Send ALL `120` chunks in **ONE Anthropic Message Batch** (`POST /v1/messages/batches`) with a rich cached `Own-Terms-First` (`Law 5` `Stage A -> B`) system instruction (`cache_control: {"type": "ephemeral"}`) asking for strict JSON output:
     - `has_concrete_math_operator`: boolean (`false` for pure biography/catalog entries!)
     - `author_and_work`: verbatim from passage
     - `historical_own_terms`: concise faithful summary in the author's own conceptual frame (ZERO modern vocabulary smuggling!)
     - `bare_mathematical_operator`: exact label-stripped algebraic/geometric/combinatorial/numerical operator (`Stage A -> B`, e.g., iterative root extraction, binomial recurrence, trigonometric interpolation, spherical sine law, conic intersection, exact sexagesimal/rational bound, optical reflection/refraction extremum, combinatorial sum)
     - `exact_checkable_claim`: any explicit numerical ratio, sexagesimal constant, identity, or inequality verifiable in exact `fractions.Fraction` / `int` (`null` if none)
     - `novelty_and_lean_priority`: 1–5 integer score for Pure-`Init` Lean 4 formalization value
   - Poll batch status cleanly (`GET /v1/messages/batches/{id}` every 10–15s until `ended`), download JSONL results, and log exact token counts (`input_tokens`, `cache_creation_input_tokens`, `cache_read_input_tokens`, `output_tokens`) and exact USD spend to `SPEND_LEDGER.jsonl`.
4. **Stage 2 — `$0` Local Exact Interposition (`SOP-19`) & Exact-$\mathbb{Q}$ Verification:**
   - Filter to chunks with `has_concrete_math_operator == true` and `novelty_and_lean_priority >= 3`.
   - Automatically run `$HOME/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` on the top `25` extracted bare operators against `epistemic_rag.sqlite` to discover **exact-operator structural bridges** to our active research pillars (`math0`, `quotient-lp-bounds`, `incentre-lattices`, `point-charges`, `bayt-al-hikma`, `aletheia`, `siliquant` — strictly rejecting vocabulary-only false friends!).
   - Programmatically verify any extracted exact numerical/algebraic identities in exact `fractions.Fraction` / `int` (ZERO floats!).
5. **Stage 3 — Frontier Opus/Sonnet Escalation Batch (`50%` off, `<= 10` Top Survivors, Strictly Within `$10.00` Total Cap!):**
   - Check remaining budget in `SPEND_LEDGER.jsonl` BEFORE submitting Stage 3 (hard abort if conservative worst-case cost would exceed `$10.00`!).
   - Send the **top `8–10` verified high-signal historical-operator hits** (with their exact `epistemic_rag.sqlite` matches + exact-$\mathbb{Q}$ checks) in a small frontier batch to synthesize:
     1. Rigorous `Own-Terms-First` mathematical statement + exact-$\mathbb{Q}$ verification script spec,
     2. Honest `Law 5` bridge verdict (TRUE exact-operator transfer vs FALSE FRIEND),
     3. Ranked top **3 Pure-`Init` Lean 4 (`[]` axioms) formalization targets** ready for `Foundation-0/bayt-al-hikma`!
6. **Outputs & Hygiene:**
   - Script: `$HOME/Projects/expedition/scratch/api_bayt_archaeology/bayt_batch_archaeology.py` (ZERO bare `assert`s, reproducible, hard `--max-usd` guard, ZERO secret leaks).
   - Artifacts: `PILOT1_MANIFEST.jsonl`, `STAGE1_RESULTS.jsonl`, `INTERPOSE_HITS.json`, `STAGE3_SYNTHESIS.json`, `SPEND_LEDGER.jsonl`, `BAYT_ARCHAEOLOGY_PILOT1_REPORT.md`.
   - Compact receipt (`<= 18` lines, ZERO host paths, ZERO secrets) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/api_bayt_archaeology_pilot1_receipt.txt`:
     `STATUS=PASS`, `MODELS_USED=...`, `CHUNKS_SCANNED=...`, `OPERATORS_EXTRACTED=...`, `INTERPOSE_TRUE_BRIDGES=...`, `EXACT_Q_VERIFIED=...`, `TOP_LEAN_TARGETS=...`, `TOTAL_USD_SPENT=...`, `BUDGET_CAP_USD=10.00`, `CACHE_SAVINGS_NOTE=...`, `BATCH_IDS=...`, `REPORT_SHA256=...`, `VERDICT=PASS`.
