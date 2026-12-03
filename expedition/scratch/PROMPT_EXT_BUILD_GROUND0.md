Create and populate the public repository **`Foundation-0/ground0`** — the permanent, cryptographically anchored discovery & theorem ledger uniting ALL verified breakthroughs across our public repositories, INCLUDING our newly pushed 1,000 pure-Init Lean 4.36.0 theorems (`scratch/GROUND0_WAVE33_ORIGIN_COMMITS.json`) AND our full multi-organization public catalog (`scratch/GROUND0_PROVENANCE_CATALOG.json`).

HARD RULES:
- STRICTLY PUBLIC ONLY: verify `isPrivate == false` on EVERY referenced repo before linking or tagging. NEVER reference any private repo.
- ZERO LEAKS: ZERO internal tracking IDs (`Track S*`, `S243..S250`, `STRIKE-*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`), ZERO raw user home paths (`[REDACTED_SECRET:unix_home_path]`), ZERO secrets/tokens.
- Use Apache-2.0 license for `Foundation-0/ground0` (acknowledging inherited SPDX licenses of each originating repo in `PROVENANCE.json`).
- Check `gh api repos/Foundation-0/ground0/code-scanning/default-setup --jq .state 2>/dev/null` after repo creation before adding any workflow.

TASKS:
1. Create public repository **`Foundation-0/ground0`** if it does not exist:
   `gh repo create Foundation-0/ground0 --public --description "Ground Zero: Cryptographically anchored index of verified theorems, formal proofs, architectures, and discoveries with immutable originating-commit provenance."`
2. Build the clean repository tree in `$HOME/.cache/ground0-build/`:
   - `LICENSE` (Apache-2.0)
   - `README.md` (clear, dignified overview of Ground Zero, total verified breakthroughs & theorem count, topic directory table, and summary of the 4-layer Commit Preservation Protocol)
   - `INDEX.md` (master chronological & topical index with exact original publishing UTC timestamps, clickable 40-char originating commit links, preservation tag links, novelty tier `N1`/`N2`, and oracle badges)
   - `PRESERVATION_POLICY.md` (explaining `preserve/ground0/<slug>` annotated tags, `preservation-critical` `#B60205` labels, commit anchor comments, and why originating commits MUST NEVER be squashed, rewritten, or pruned)
   - `PROVENANCE_MANIFEST.json` (canonical sorted JSON uniting ALL entries across all topic folders)
   - **One numbered folder per topic** (e.g., `01-pi-base-polytopes-and-lattices/`, `02-continuum-foundations-and-constructive-limits/`, `03-steklov-schur-and-spectral-galois-descent/`, `04-kahler-geometry-bregman-and-pt-krein/`, `05-strassen-tensors-open-systems-and-lumpability/`, `06-combinatorics-quotient-lp-and-formal-mathematics/`, `07-hyperspheric-geometry-and-quantization/`, `08-inference-kernels-and-silicon-architectures/`, `09-verification-epistemology-and-audit-methods/`, `10-historical-mathematics-and-heritage-bridges/`, `11-bio-digital-swarms-and-collaborative-fabrics/` — only include topic folders that have >=1 verified public entry with a real originating commit SHA & UTC timestamp!).
     Each topic folder MUST contain:
     * `README.md`: crisp summary of every verified theorem/discovery in that topic, **Original Published Date & Time (ISO-8601 UTC)**, clickable **40-char originating commit URL**, clickable **`preserve/ground0/<slug>` tag URL**, key file permalinks, exact verification summary (e.g. Lean 4.36.0 pure-Init `[propext, Quot.sound]`, mutation kill %, exact-Q oracle), and honest Law-4 novelty/scope accounting.
     * `PROVENANCE.json`: machine-readable metadata for every entry in the topic (`slug`, `title`, `original_published_utc`, `author_date_utc`, `committer_date_utc`, `origin_repo`, `origin_commit_sha`, `origin_commit_url`, `preservation_tag`, `preservation_tag_url`, `preservation_label`, `key_files`, `license`, `novelty_tier`, `oracle_type`, `verification_summary`).
   - `scripts/verify_ground0.py`: deterministic stdlib-only verifier (`0` bare asserts, `3x -I -B` byte-identical PASS) checking every topic folder, ISO-8601 UTC timestamps, 40-char hex commit SHAs, zero private/local URLs, zero internal tracking IDs, zero raw home paths, and `PROVENANCE_MANIFEST.json` parity with per-topic `PROVENANCE.json` files + `SHA256SUMS`.
   - `.github/workflows/verify.yml`: CI running `python3 -I -B scripts/verify_ground0.py` + `sha256sum -c SHA256SUMS`.
   - `SHA256SUMS`: sorted SHA-256 checksums of all tracked files (excluding `SHA256SUMS` itself).
3. For ALL owned public originating repos cited in `GROUND0_PROVENANCE_CATALOG.json` (`Foundation-0/*`, `Moissanite-Labs/*`, `siliconcordat/*`, `aska-physical/*`, `Proven-Commons/*` where `isPrivate == false` and not yet tagged in Step 2A):
   - Create annotated preservation tags `preserve/ground0/<slug>` directly via GitHub Git Data API (`POST /repos/<owner>/<repo>/git/tags` + `POST /repos/<owner>/<repo>/git/refs` with `ref: refs/tags/preserve/ground0/<slug>`) pointing to the exact original 40-char commit SHA (fast, zero full clones needed! Skip gracefully if tag already exists!).
   - Ensure label `preservation-critical` (`color: B60205`) exists on each owned originating repo (`gh label create preservation-critical --color B60205 --description "Preservation-critical provenance anchor cited by Foundation-0/ground0" --force`), and post a concise `PRESERVATION ANCHOR` commit comment on the originating commit SHA (only if no `Foundation-0/ground0` preservation comment already exists on that commit!).
4. Run full verification gates BEFORE pushing `Foundation-0/ground0`:
   - `python3 -I -B scripts/verify_ground0.py` (3x `-I -B`, `-I -O -B`, `-I -B -W error` -> PASS!)
   - `sha256sum -c SHA256SUMS` -> 100% OK!
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/.cache/ground0-build" --safety-scan --include-host-hygiene` -> 0 findings!
5. Push `Foundation-0/ground0` `main`, create label `preservation-critical` (`#B60205`), and open the Breakthrough & Provenance Tracker issue on `Foundation-0/ground0`!
6. Clean up `$HOME/.cache/ground0-build/` and write a <=14-line receipt to `$HOME/Projects/expedition/scratch/EXT_GROUND0_PUBLISH_RECEIPT.md` (with repo URL, commit SHA, topic count, entry count, total theorems indexed, preservation tag count, and audit-check verdict; zero raw home paths).
