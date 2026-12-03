Catalog all verified public breakthroughs across our public GitHub organizations and public Hugging Face namespace for the new public repository `Foundation-0/ground0`.

HARD CONSTRAINTS:
- STRICTLY PUBLIC ONLY: verify `isPrivate == false` on EVERY GitHub repo before inspecting or recording it. NEVER inspect, reference, or link any private repository.
- ZERO LEAKS: ZERO raw user home directory paths (no `[REDACTED_SECRET:unix_home_path]`), ZERO secrets/tokens, ZERO internal tracking IDs (no `Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx` board numbers).
- Do NOT create `Foundation-0/ground0` yet — this phase is pure search, collection, extraction, and provenance verification.

TASKS:
1. Using `gh`, enumerate ALL public (`isPrivate == false`) repositories across organizations:
   - `Foundation-0`
   - `Moissanite-Labs`
   - `siliconcordat`
   - `aska-physical`
   - `Proven-Commons`
   - user `ahrazzle` (excluding forks unless they contain original work)
   Also list public Hugging Face models & datasets under `ahrazzle` (via `hf` CLI or `https://huggingface.co/api/models?author=ahrazzle` & `datasets?author=ahrazzle`, public only).
2. For every public repo that contains verified theorems, formal proofs, algorithms, architectures, or breakthroughs (also inspect each repo's README, Lean/Python/C/CUDA files, and open Breakthrough Tracker issues via `gh issue list`), extract the EXACT ORIGINAL publishing commit for each major discovery:
   - `origin_repo` (`owner/repo`)
   - `is_private` (must be `false`)
   - `slug` (short URL-safe lowercase slug for `preserve/ground0/<slug>`)
   - `title` (crisp public-safe title)
   - `topic_folder` (assign to one of 10-12 clean numbered medium-granular folders: `01-pi-base-polytopes-and-lattices`, `02-continuum-foundations-and-constructive-limits`, `03-steklov-schur-and-spectral-galois-descent`, `04-kahler-geometry-bregman-and-pt-krein`, `05-strassen-tensors-open-systems-and-lumpability`, `06-combinatorics-quotient-lp-and-formal-mathematics`, `07-hyperspheric-geometry-and-quantization`, `08-inference-kernels-and-silicon-architectures`, `09-verification-epistemology-and-audit-methods`, `10-historical-mathematics-and-heritage-bridges`, `11-bio-digital-swarms-and-collaborative-fabrics`, or add a 12th only if clearly warranted)
   - `commit_sha` (full 40-char SHA of the FIRST commit that introduced the discovery/theorem/artifact in that public repo)
   - `author_date_utc` (ISO-8601 UTC, e.g. `2026-11-15T14:22:10Z`)
   - `committer_date_utc` (ISO-8601 UTC)
   - `commit_url` (`https://github.com/<owner>/<repo>/commit/<40-char-sha>`)
   - `key_files` (relative paths in originating repo)
   - `pr_or_issue_number` (originating PR or Breakthrough Tracker issue number if any, else null)
   - `license` (SPDX ID from GitHub)
   - `novelty_tier` (`N1` or `N2` — honest scope)
   - `oracle_type` (`Lean4` | `exact-Q` | `C11` | `CUDA` | `empirical` | `methodology`)
   - `summary` (2 concise public-safe sentences stating what was proved/built and how it was verified)
3. Check via `gh api`:
   - Whether `Foundation-0/ground0` already exists (report true/false, do not create).
   - Whether GitHub repository rulesets (`POST /repos/Foundation-0/<repo>/rulesets`) or tag protection is supported on public `Foundation-0` repos (just read `GET /repos/Foundation-0/continuum/rulesets` to check API availability — do not mutate any repo!).
4. Write:
   - `$HOME/Projects/expedition/scratch/GROUND0_PROVENANCE_CATALOG.json` (valid JSON, sorted keys, UTF-8, LF-only, zero private repos, zero internal IDs, zero raw home paths).
   - `$HOME/Projects/expedition/scratch/GROUND0_CATALOG_SUMMARY.md` (clean Markdown table grouped by topic folder with entry counts, original UTC dates, repos, and any gaps/notes).
   - `$HOME/Projects/expedition/scratch/EXT_GROUND0_SCOUT_RECEIPT.md` (<=12 lines: counts of public repos scanned, discoveries extracted, topic folders, `ground0_exists`, ruleset API check, SHA-256 of both output files).
   - Append ONE concise 3-line entry for `Foundation-0/ground0` to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.
