# Clean-Room Security, Workflow & Claim-to-Witness Review Packet: Six GitHub Pages PRs

> **CRITICAL LIVE-STATE ROUTING ADVISORY (CHECKED `2026-11-23T00:25Z`):**
> - **`Foundation-0/aletheia#12 @ a637b40e`** and **`Foundation-0/cave-expedition#9 @ 4b9c70bc`** are **ALREADY `MERGED`** (approved by `@razi-exo` at `2026-11-22T23:55Z`). Do **NOT** post PR `APPROVE`/`REQUEST_CHANGES` reviews on `#12` or `#9`; use the short post-merge `COMMENT` notes below only if follow-up tracking is desired.
> - **`Foundation-0/bayt-al-hikma#6 @ 1015b8ac`**, **`Foundation-0/continuum#4 @ e0729efb`**, **`Proven-Commons/mcproof#18 @ 6ddcc70d`**, and **`Moissanite-Labs/warp-drive#42 @ f8cacf5a`** are **`OPEN`**, `draft: false`, and **`MERGEABLE`** with zero existing reviews/comments (`0` GitHub writes performed here).

---

## Executive Verdict & Metadata Summary

| # | Repository & PR | Visibility | Live State | Head SHA | Live `origin/main` | `merge-tree` | Pages API | Verdict | Blocking IDs |
|---|---|---|---|---|---|---|---|---|---|
| 1 | `Foundation-0/aletheia#12` | public (`isPrivate=false`) | **`MERGED`** (`23:55:59Z`) | `a637b40eb6fc215e9e498e30ccf895ea69be2533` | `66fc0231df7c3a421af9b142d7021e02fc9c5110` | `RC=0` | `workflow` | **Post-Merge `COMMENT`** (0 blockers) | — (3 nits) |
| 2 | `Foundation-0/cave-expedition#9` | public (`isPrivate=false`) | **`MERGED`** (`23:56:15Z`) | `4b9c70bce93a8efbc9e16684954348e6b4660ff7` | `a68e14eeb6bf1c6f1370dfc961ccf003cc94d10f` | `RC=0` | `workflow` | **Post-Merge `COMMENT`** (0 blockers) | — (3 nits) |
| 3 | `Foundation-0/bayt-al-hikma#6` | public (`isPrivate=false`) | **`OPEN`**, `MERGEABLE` | `1015b8ac66d3906a1cbf3686ba46a3eaf4151c33` | `c08544ffc735c003c39bf2745eb2b27b0b226721` | `RC=0` (+`#10`,`#11`) | `legacy` (`main /docs`) | **`APPROVE`** | — (2 nits) |
| 4 | `Foundation-0/continuum#4` | public (`isPrivate=false`) | **`OPEN`**, `MERGEABLE` | `e0729efb354a226dbd665b46e0c820b88b5338ff` | `1c9a9efa068b57e2dd7a39e52286c3b72a9463e6` | `RC=0` (+`#1,#2,#3,#8`) | `workflow` | **`REQUEST_CHANGES`** | `CN04-01`, `CN04-02` |
| 5 | `Proven-Commons/mcproof#18` | public (`isPrivate=false`) | **`OPEN`**, `MERGEABLE` | `6ddcc70db8ff9d58ca796d6f5a050d6d0035706b` | `575286f07bb85c1920df344d04dbb199961477dc` | `RC=0` | `404` (not enabled) | **`REQUEST_CHANGES`** | `MC18-01`, `MC18-02` |
| 6 | `Moissanite-Labs/warp-drive#42` | public (`isPrivate=false`) | **`OPEN`**, `MERGEABLE` | `f8cacf5a7b94e5db9a15615437d55b54775054c2` | `4653d62e520586d1e2b94efa04544438634b7633` | `RC=0` | `workflow` | **`REQUEST_CHANGES`** | `WD42-01`..`WD42-04` |

### Cross-Cutting Clean-Room Hygiene Checks (`6/6` PRs)
- **Private-Org / Internal-Bus / Host-Path Leak Scan:** All `6/6` PR repos and all `28/28` referenced external GitHub repos (`Foundation-0/*`, `Moissanite-Labs/*`, `Proven-Commons/*`, `siliconcordat/*`, `ahrazzle/soko`) verified **`private: false`** via live `gh api`. Zero host paths, zero internal orchestration bus / handle leaks, zero third-party `<script>` tags, and zero live DOM XSS vectors across all `6` PRs.
- **`aletheia v2.0.0 audit-check --safety-scan`:** `PASS` (`0` bare asserts, `0` leaks, `0` CRLF, `0` safety findings) on `aletheia#12`, `cave-expedition#9`, `bayt-al-hikma#6`, `continuum#4`, and `mcproof#18`. On `warp-drive#42`, all `29/29` text files scan clean (`0` findings); the `5` valid binary PNGs (`docs/assets/og*.png`, `\x89PNG\r\n\x1a\n`) trigger `safety-scan`'s binary-undecodable notice rather than a PR defect.

---

## Review 1 — `Foundation-0/aletheia#12 @ a637b40e` (ALREADY `MERGED` -> Post-Merge `COMMENT` Only)

- **Head / Tree / Main:** `a637b40eb6fc215e9e498e30ccf895ea69be2533` / `7f8d15b23b04f5fa49dd27d16d68c8759e95aebc` / `66fc0231df7c3a421af9b142d7021e02fc9c5110` (`12` files, `+1,423/-0`)
- **Action:** Post-merge `COMMENT` only (or skip; zero blocking defects).

### Ready-to-Post Comment Body

Post-merge clean-room review on `a637b40e` (`12` files, `+1,423/-0`, already merged via `66fc0231`):

**What verified clean:**
- **Security & hygiene:** Explicit `permissions:` (`contents: read`, `pages: write`, `id-token: write`), `concurrency: pages`, zero `${{ ... }}` shell injection, zero third-party `<script>` tags, strict `"dark"|"light"` and `"on"|"off"` allowlisting on `URLSearchParams` in the pre-paint theme/motion script, zero internal-bus or private-repo leaks (`aletheia audit-check --safety-scan PASS`).
- **Claim-to-Witness parity against live `main`:** Version `2.0.0`, `0` external dependencies, `5` laws + `10` gates + `R1..R7`, all `6` adapter platforms (`antigravity`, `claude-code`, `codex`, `cursor`, `gemini-cli`, `generic-llm`), and all CLI subcommands (`--help`, `init`, `install --target antigravity`, `audit-check`, `mutate`, `diagnose`) match live `main`.

**Three non-blocking follow-up notes:**
1. **Workflow pinning (`.github/workflows/pages.yml:27-33`):** Actions use mutable major tags (`@v4`/`@v5`/`@v3`) and omit `persist-credentials: false` and `timeout-minutes`. Pinning by full commit SHA (as in `mcproof#18`) hardens supply-chain integrity.
2. **Deep-path `404.html` relative URLs (`docs/404.html`):** Relative paths (`assets/site.css`, `method/`, `joint-map/`, `start/`) lack `<base href="/aletheia/">` (or root-prefixed URLs), so missing paths deeper than one segment (e.g. `/aletheia/a/b`) lose CSS/JS and navigation links on GitHub Pages.
3. **Pending `#audit-020` link (`docs/joint-map/index.html`):** Deep links to `cave-expedition/ledger/#audit-020` land on the twin site's honest disclosure (`cave-expedition/docs/ledger/index.html:130`) that `AUDIT-020R` is still in open draft `cave-expedition#1` rather than `verification/AUDIT_LOG.md` on `main`; worth refreshing once `#1` merges.

---

## Review 2 — `Foundation-0/cave-expedition#9 @ 4b9c70bc` (ALREADY `MERGED` -> Post-Merge `COMMENT` Only)

- **Head / Tree / Main:** `4b9c70bce93a8efbc9e16684954348e6b4660ff7` / `7fa755182bf83d43bfa13eef380d2648f19771b1` / `a68e14eeb6bf1c6f1370dfc961ccf003cc94d10f` (`12` files, `+1,300/-0`)
- **Action:** Post-merge `COMMENT` only (or skip; zero blocking defects).

### Ready-to-Post Comment Body

Post-merge clean-room review on `4b9c70bc` (`12` files, `+1,300/-0`, already merged via `a68e14ee`):

**What verified clean:**
- **Security & hygiene:** Explicit `permissions:` (`contents: read`, `pages: write`, `id-token: write`), `concurrency: pages`, zero `${{ ... }}` injection, strict `dark|light` / `on|off` allowlist on `URLSearchParams`, zero leaks (`aletheia audit-check --safety-scan PASS`).
- **Claim-to-Witness parity against live `main`:** `python3 -I -B verification/checks/check_003_seam01_ropt.py` exits `0` cleanly, all `19` base audit entries (`AUDIT-001`..`AUDIT-019`) match `verification/AUDIT_LOG.md`, and `docs/ledger/index.html:130` transparently discloses that `AUDIT-020R` and `AUDIT-021` live in open draft `cave-expedition#1` and are not yet in `verification/AUDIT_LOG.md` on `main`.

**Three non-blocking follow-up notes:**
1. **Workflow pinning (`.github/workflows/pages.yml:27-33`):** Same mutable `@v4`/`@v5`/`@v3` action tags and missing `persist-credentials: false` / `timeout-minutes` as `aletheia#12`.
2. **Deep-path `404.html` relative URLs (`docs/404.html`):** Relative asset and nav links (`assets/site.css`, `ledger/`, `joint-map/`, `reproduce/`) lack `<base href="/cave-expedition/">` and break on nested unknown paths like `/cave-expedition/a/b`.
3. **Canonical repository URL (`docs/joint-map/index.html:171`):** Links `https://github.com/siliconcordat/spectral-inertia`, which currently redirects to `https://github.com/Foundation-0/spectral-inertia` (confirmed live via GitHub API). Updating to the canonical `Foundation-0/spectral-inertia` URL removes redirect reliance.

---

## Review 3 — `Foundation-0/bayt-al-hikma#6 @ 1015b8ac` — **`APPROVE`**

- **Head / Tree / Main:** `1015b8ac66d3906a1cbf3686ba46a3eaf4151c33` / `33b80bfd4ea4a54f35231359304c438f4d091b22` / `c08544ffc735c003c39bf2745eb2b27b0b226721` (`14` files, `+1,323/-0`)
- **Mergeability:** Clean `git merge-tree --write-tree` (`RC=0`) against `origin/main` AND open PRs `#10` and `#11`.
- **Action:** Ready for live **`APPROVE`**.

### Ready-to-Post Review Body (`APPROVE`)

Clean-room security and Claim-to-Witness review on `1015b8ac` (`14` files, `+1,323/-0`, zero workflow edits — matching the live repo Pages config `build_type: legacy`, `main /docs`):

**Verified clean against live `main @ c08544ff`:**
- **Exact digest & Claim-to-Witness parity:** Independently ran `python3 -I -B -W error verify_all_standalone.py --json` (`rc=0`) and `python3 -I -B fetch_corpora.py --manifest-json` (`rc=0`). All `4/4` certificate file SHA-256 prefixes (`7081c463`, `96d855fa`, `76fac890`, `236c165d`), all `4/4` inner `certificate_sha256` digests (`99ec338f`, `230441ac`, `4834f376`, `d9e2af09`), and all `9/9` primary-text SHA-256 prefixes on `docs/reproduce.html` (`0b55371e`, `4aabbfa9`, `7236a43a`, `7b6aa0a3`, `a1778a1a`, `a1d12923`, `bde2655e`, `bf4f57b9`, `e346bde4`) match live `main` verbatim. Every headline figure (`1,642` roots, `11` verb forms, `49,968` tokens, `W=20` lifts `2.11x / 1.82x / 1.68x / 1.65x / 1.49x`, Holm `p_adj = 12/251 = 0.0478`, `19,347` verbs, Rényi-2 `0.926980`, `13` / `23` scholar spans, `12,803,337` cubits, `13233/20000 < 2/3 < 13433/20000`) and scope label (`N0`, retracted ladder, `EXPLORATORY_INCONCLUSIVE_NOT_SEPARATED`, `single_corpus_descriptive_morphology`) match the committed reports and certificates.
- **Security & hygiene:** `docs/assets/figures.js:96,129` `innerHTML` builds static SVG exclusively from hardcoded constant arrays (zero user/URL/storage input); `docs/assets/site.js` validates `bayt-hue` (`0 <= n <= 360`) and `bayt-theme` (`"light"|"dark"`); zero external `<script>` tags; zero internal or private-repo leaks; `aletheia audit-check --safety-scan PASS`; clean `git merge-tree` against `main`, `#10`, and `#11`.

**Two non-blocking nits (fine to address later):**
1. `docs/404.html`: Relative asset/nav links (`assets/site.css`, `index.html`, etc.) lack `<base href="/bayt-al-hikma/">`, so deep unknown URLs like `/bayt-al-hikma/a/b` lose styling on GitHub Pages.
2. Pre-paint inline `<script>` in `docs/*.html`: Validates `bayt-hue` only after `site.js` loads; clamping `parseInt(h, 10)` to `0..360` in the pre-paint snippet too keeps pre-paint and post-paint handling consistent.

Approving as-is.

---

## Review 4 — `Foundation-0/continuum#4 @ e0729efb` — **`REQUEST_CHANGES`**

- **Head / Tree / Main:** `e0729efb354a226dbd665b46e0c820b88b5338ff` / `1b3506041dc71d4a23d0068b1bedfd3e250b3a28` / `1c9a9efa068b57e2dd7a39e52286c3b72a9463e6` (`27` files, `+6,359/-0`)
- **Mergeability:** Clean `git merge-tree --write-tree` (`RC=0`) against `origin/main` AND open PRs `#1`, `#2`, `#3`, `#8`.
- **Action:** Ready for live **`REQUEST_CHANGES`** (`2` blocking findings: `CN04-01`, `CN04-02`).

### Ready-to-Post Review Body (`REQUEST_CHANGES`)

Clean-room security, workflow, and Claim-to-Witness review on `e0729efb` (`27` files, `+6,359/-0`):

**What verified clean:**
- `npm test` passes `18/18` (`continuum-math.test.mjs`, `site.test.mjs`, strict `site/condensed.json` passage/section parity, and SHA-256 verification of all vendored `Moissanite-Labs/weft-eido @ be276652` files).
- `URLSearchParams` handling in `src/condense.js` and `src/reading-weave.js` parses strictly bounded numeric flags (`parseInt`/`parseFloat` clamped) and never flows user input into `innerHTML`; zero external `<script>` tags; zero internal or private-repo leaks; `aletheia audit-check --safety-scan PASS`; clean `git merge-tree` against `main` and open PRs `#1`, `#2`, `#3`, and `#8`.

**Two blocking issues to fix before merge:**

1. **`CN04-01` [HIGH] Workflow grants `pages: write` and `id-token: write` to the `build` job (`.github/workflows/pages.yml:8-11, 17-51`):**
   - Top-level `permissions:` grants `contents: read`, `pages: write`, and `id-token: write` to **both** `build` (which executes `npm test` and shell assembly) and `deploy`.
   - **Fix:** Set top-level `permissions: {}`, give `build` only `permissions: { contents: read }` (plus `persist-credentials: false` on `actions/checkout` and `timeout-minutes: 10`), and grant `pages: write` + `id-token: write` strictly to `deploy`. Pinning the four GitHub Actions (`checkout`, `setup-node`, `configure-pages`, `upload-pages-artifact`, `deploy-pages`) by full commit SHA (matching `Proven-Commons/mcproof#18`) is also recommended.

2. **`CN04-02` [HIGH] All `7` instrument source links on a `main`-deployed site hardcode an unmerged feature branch (`site/assets/continuum.js:316-322`, `site/index.html:157-163`):**
   - All `7` links point to `https://github.com/Foundation-0/continuum/blob/expedition/synthesis-instruments/...` (the unmerged PR `#3` head branch). Verified via live GitHub API: `on_main=False, on_branch=True` for all `7/7` paths.
   - Deploying this site from `main` means the moment PR `#3` merges and its branch is deleted (GitHub's standard post-merge flow), all `7/7` instrument source links return `404`.
   - **Fix:** Either target `blob/main/...` (and merge PR `#3` before `#4`), or link to an immutable commit SHA / PR `#3` file anchor explicitly marked as pending merge.

**Two non-blocking notes:**
- `licenses/Apache-2.0.txt` matches verbatim Apache-2.0 text except for an extra leading blank line (and trimmed final blank line vs `gh api licenses/apache-2.0`).
- `src/condense.js:134` (`UNSAFE` regex in `validateCondensed`) filters `<script|iframe|object|embed`, `on*=`, and `javascript:`, which is safe for static in-repo `site/condensed.json`, though adding `data:` and `<svg`/`<style` would harden it if ever fed untrusted input.

---

## Review 5 — `Proven-Commons/mcproof#18 @ 6ddcc70d` — **`REQUEST_CHANGES`**

- **Head / Tree / Main:** `6ddcc70db8ff9d58ca796d6f5a050d6d0035706b` / `91780f5b1e5e7976ee7777c48f1665296dbde72e` / `575286f07bb85c1920df344d04dbb199961477dc` (`17` files, `+2,175/-2`)
- **Mergeability:** Clean `git merge-tree --write-tree` (`RC=0`) against `origin/main`.
- **Action:** Ready for live **`REQUEST_CHANGES`** (`2` blocking findings: `MC18-01`, `MC18-02`).

### Ready-to-Post Review Body (`REQUEST_CHANGES`)

Clean-room security, workflow, and Claim-to-Witness review on `6ddcc70d` (`17` files, `+2,175/-2`):

**What verified clean:**
- **Exemplary workflow privilege model:** `.github/workflows/pages.yml` sets top-level `permissions: {}`, scopes `verify` to `contents: read` with `persist-credentials: false`, scopes `deploy` to `pages: write` + `id-token: write`, and pins all `4/4` actions by valid full commit SHAs (`actions/checkout@11d5960a`, `actions/setup-node@49933ea5`, `actions/upload-pages-artifact@7b1f4a76`, `actions/deploy-pages@d6db9016` — all verified via GitHub API).
- **Deterministic execution & Claim-to-Witness parity:** `tools/verify.py` exits `0` bit-identically across `-I -B`, `-I -O -B`, and `-I -B -W error` (`OK claims=26 open_obligations=5`, `CERTIFICATE sha256:cc7dd155...`); `tools/run_mutations.py` rejects `17/17` corruptions; `node --test test/proof-core.test.mjs` passes `10/10`; `aletheia audit-check --safety-scan PASS`. Verified live against GitHub that `Foundation-0/proven-commons` pins `leanprover/lean4:v4.35.0` with exactly `18` packages in `audit.json`, all `4` `siliconcordat` commits in `L2`–`L5` (`mde@52ce0178`, `exo@9d52aa1f`, `warp@28f56549`, `weft@3d66f07e`) exist on public repos (`private: false`), and `T0` stays `CONJECTURE` while `O1`–`O5` remain `OPEN`.

**Two blocking issues to fix before merge:**

1. **`MC18-01` [HIGH] Live Python vs. JavaScript checker divergence + R2 URL/evidence bypasses (`tools/verify.py:33,61,63,71,86-97` vs. `docs/assets/proof-core.js:8,32-46`):**
   - **Direct Python/JS disagreement (violating `docs/data/RULES.md` and `T1`):** In `tools/verify.py:90-91`, Python's `all(ch.isalnum() or ch in "_./-" for ch in url)` is vacuously `True` when `url == ""`. Appending `{"label": "empty", "url": ""}` to `L1.evidence` **passes `tools/verify.py` (`rc=0`, `OK claims=26`)**, whereas `docs/assets/proof-core.js:8` (`/^[A-Za-z0-9_./-]+$/`) **rejects it (`ok: false`, `L1: evidence must be {label, https-or-relative url} (R2)`)**!
   - **Unhashable-type divergence / raw crashes (`tools/verify.py:33,61,63,71`):** Setting `"kind": ["axiom"]` (or list `asserted_tier`/`section`) crashes `tools/verify.py` with an uncaught `TypeError: unhashable type: 'list'`, whereas `proof-core.js` returns structured `ok: false`. Passing a missing file or directory to `--claims` likewise raises an uncaught `FileNotFoundError`/`IsADirectoryError` at `verify.py:33` instead of exiting cleanly through `fail(...)`.
   - **Shared R2 validation bypasses in BOTH checkers:**
     - Setting `"evidence": "fake"` (non-list) on `OPEN` obligation `O1` (or `KNOWN` claim `A1`) is silently coerced to `[]` (`verify.py:86`, `proof-core.js:32`) and passes both checkers (`rc=0` / `ok: true`).
     - Bare `"https://"` (empty host) and path-traversal relative URLs (`"../../../../etc/passwd"`) pass both checkers (`rc=0` / `ok: true`).
   - **Minimal fix:** Require `bool(url)` in `verify.py:90-91`; require a non-empty host without whitespace/quotes after `https://` and reject `..` path segments in relative URLs in both checkers; reject non-list `evidence` (when present) in both checkers; verify `isinstance(..., str)` before set lookup in `verify.py:61,63,71`; catch `OSError` in `verify.py:33`; and add parity regressions in both `tools/run_mutations.py` and `test/proof-core.test.mjs`.

2. **`MC18-02` [MED] Stale CI step label and fixed `/tmp` paths (`.github/workflows/pages.yml:39, 46-50`):**
   - Line `39` reads `Planted-bug suite (12 corruptions, all must be rejected)` while `tools/run_mutations.py` actually runs `17` corruptions (note: the PR description table also still cites the earlier `12 of 12`, `8 of 8`, and `f78d6770` instead of `17/17`, `10/10`, and `cc7dd155`).
   - Lines `46-50` write to hardcoded `/tmp/index.first.html` and `/tmp/certificate.first.json` instead of `$RUNNER_TEMP/...`.

**Two non-blocking notes:**
- `gh api repos/Proven-Commons/mcproof/pages` currently returns `404`; remember to enable Settings -> Pages -> Source: GitHub Actions before expecting `deploy` to succeed after merge (already noted in the PR body).
- `docs/404.html` uses relative links (`assets/favicon.svg`, `./`, `data/claims.json`) without `<base href="/mcproof/">`, which breaks on deep unknown subpaths.

---

## Review 6 — `Moissanite-Labs/warp-drive#42 @ f8cacf5a` — **`REQUEST_CHANGES`**

- **Head / Tree / Main / Merge-Base:** `f8cacf5a7b94e5db9a15615437d55b54775054c2` / `37868ed085fac72e9bf9646bc5b6d47511136a5a` / `4653d62e520586d1e2b94efa04544438634b7633` / `063aaeeba9638c51c7f3fbb4ea86d5af11a3ee67` (`34` files, `+2,564/-0`)
- **Mergeability:** Clean `git merge-tree --write-tree` (`RC=0`, tree `c0c36ae5...`) against live `origin/main @ 4653d62e`.
- **Action:** Ready for live **`REQUEST_CHANGES`** (`4` blocking findings: `WD42-01`..`WD42-04`).

### Ready-to-Post Review Body (`REQUEST_CHANGES`)

Clean-room security, workflow, and Claim-to-Witness review on `f8cacf5a` (`34` files, `+2,564/-0`):

**What verified clean:**
- Strong job-level permission separation in `.github/workflows/pages.yml` (`permissions: {}` top-level; read-only `build` job; `pages: write` + `id-token: write` restricted to `deploy`).
- `scripts/check_site.py` passes `3/3` isolated `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`: `6 pages`) and `node --test tests/site-math.test.mjs` passes `3/3`.
- All `13/13` blueprint file byte sizes on `docs/blueprints/index.html` match live `main` to the exact byte; `docs/404.html` injects `<base>` properly for deep project-page paths; `110 of 112` demo leakage is prominently disclosed; zero third-party `<script>` tags, zero DOM XSS (`URLSearchParams` strictly allowlisted), and zero private-repo or internal-bus leaks.

**Four blocking issues live-reproduced against `origin/main @ 4653d62e`:**

1. **`WD42-01` [HIGH] Guaranteed CI & Pages deploy failure on merge and on every future `main` commit (`scripts/build_expeditions.py:35,106`, `.github/workflows/pages.yml:31,53`, `.github/workflows/site.yml:22`, `docs/data/expeditions.json:99`):**
   - **Live-reproduced:** Running `python3 -I -B scripts/build_expeditions.py --check` **fails right now (`rc=1`: `expeditions.json is stale; run scripts/build_expeditions.py`)** on BOTH PR `#42`'s head and on the live merge `origin/main (4653d62e) + PR #42`.
   - Three compounding causes:
     1. `build_expeditions.py:106` writes `"source_main_sha": git("rev-parse", "origin/main")[:7]` into `docs/data/expeditions.json` (`"063aaee"` vs live `"4653d62"`), and both `site.yml:22` and `pages.yml:53` run `--check` on `push: main`. That guarantees **every subsequent commit to `main` breaks both `site.yml` and `pages.yml`**.
     2. Live `origin/main @ 4653d62e` now has **`7` studies** (PR `#23` `studies/expedition-reinforce-zero-tii` and PR `#35` `studies/expedition-siliconcordat-d5-audit104r4` landed after `063aaee`), whereas `docs/data/expeditions.json` and `SUMMARIES` list only `5`.
     3. `.github/workflows/pages.yml:31` checks out with default shallow `fetch-depth: 1` (unlike `site.yml:20` which sets `fetch-depth: 0`), breaking `git log -1 --format=%cs origin/main -- <path>` at `build_expeditions.py:35` during `pages.yml` deploy runs.
   - **Minimal fix:** Exclude `source_main_sha` from `--check` (or regenerate `expeditions.json` dynamically during Pages build rather than gating unrelated commits to `main`), add `fetch-depth: 0` to `pages.yml:31` if `git log` dates remain used, and update `docs/data/expeditions.json` + `SUMMARIES` for all `7` studies on live `main`.

2. **`WD42-02` [HIGH] Hardcoded inaccurate `pinned_commit: "e3899d3e"` stamped onto every study with a certificate (`scripts/build_expeditions.py:82`, `docs/data/expeditions.json:13,27,41,73`):**
   - Line `82` hardcodes `"pinned_commit": "e3899d3e" if certs else None` without inspecting the certificate files. On live `main`, `studies/expedition-reinforce-zero-tii/reinforce_zero_tii_certificate.json` actually pins external commits `a22153de` and `136aca87` (not `e3899d3e`), and `expedition-siliconcordat-d5-audit104r4`, `expedition-bounded-controller`, `expedition-gram-cert-upgrades`, and `expedition-trust-boundary-verifier` do not all declare `e3899d3e` in their certificates — yet the builder stamps `"e3899d3e"` on all of them.
   - **Minimal fix:** Read the actual pinned commit field(s) from each certificate JSON (or emit `null` when none is declared) rather than hardcoding `"e3899d3e"`.

3. **`WD42-03` [MED] Workflow expression interpolation, mutable action tags, and non-isolated Python checks (`.github/workflows/pages.yml:31,40-41,52-55,73`, `.github/workflows/site.yml:17,21-23`):**
   - `pages.yml:41` interpolates `${{ github.repository }}` directly inside the `run:` shell command (`"https://api.github.com/repos/${{ github.repository }}/pages"`) instead of binding it via `env:`. The `|| true` also silently collapses API/network errors into `"Pages source is not GitHub Actions"`.
   - Both workflows use mutable major tags (`actions/checkout@v4`, `actions/upload-pages-artifact@v3`, `actions/deploy-pages@v4`, `actions/setup-node@v4`) rather than commit-SHA pins.
   - Both `pages.yml:52-53` and `site.yml:21-22` invoke `python3 scripts/check_site.py` without `-I -B` / `-O` / `-W error` parity.

4. **`WD42-04` [MED] Stale Claim-to-Witness counts against live `main @ 4653d62e` (`docs/index.html`, `docs/architecture/index.html`, `docs/expeditions/index.html`, `docs/assets/module-map.js`):**
   - Static copy and `docs/assets/module-map.js` cite `063aaee` (`"Five studies"`, `"7389 lines"` across `14` modules, `187` `def test_` / `"218 passed"`), while live `main @ 4653d62e` (after `#23`, `#35`, `#59`) now has **`7` studies**, **`7,419` lines** across `14` modules (`+30` lines in `experiment.py`), and `193` `def test_` functions. Even with the `"counted at main 063aaee"` notice, `docs/expeditions/index.html` states `"Five studies"` while `docs/assets/expeditions.js` dynamically renders `docs/data/expeditions.json` (which will hold `7` studies once `WD42-01` is fixed). Refreshing the snapshot to live `main` (or decoupling the heading from a hardcoded count) keeps the static copy and live JSON consistent.

**Two non-blocking notes:**
- `docs/assets/vendor/LICENSE` carries an extra leading blank line vs `gh api licenses/apache-2.0` (inherited from `Moissanite-Labs/weft-eido @ be27665`).
- `scripts/build_expeditions.py:106` uses `git("rev-parse", "origin/main")`; in checkouts where the remote is not named `origin`, falling back to `HEAD` avoids silent fallback to hardcoded `"063aaee"`.
