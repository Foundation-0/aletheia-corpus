# Build the Unified `fdn0.org/breakthroughs/` Subpage & PR on `Foundation-0/f0`

## Mission
Design, build, verify, and open a PR on **`Foundation-0/f0`** adding the dedicated **`Breakthroughs`** subpage (`https://fdn0.org/breakthroughs/`, filling navigation slot **`02`** between `Ledger (01)` and `Research (03)`) so readers and researchers can browse, filter, search, and inspect every verified public breakthrough across **Foundation-0**, **Moissanite-Labs**, and **Aska-Physical** in one authoritative home — backed directly by our newly opened canonical GitHub tracker issue **`https://github.com/Foundation-0/f0/issues/82`** and the verified catalog JSON at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/F0_BREAKTHROUGHS_CATALOG_DEC13.json`.

## Read First (Primary Sources — Exact Architecture)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/F0_SITE_ARCHITECTURE_NOTES_DEC13.md` (exact `fdn0.org` directory structure, design tokens, `window.F0` API, and `scripts/check_site.py` CI gate rules!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/F0_BREAKTHROUGHS_CATALOG_DEC13.json` (`45` verified public breakthroughs across `23` repos, `6` domains, `3` orgs, `3,515` Pure-`Init` Lean 4 theorems, all `HTTP 200` URLs!)
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (mandatory voice & prose discipline for all public copy: concise, concrete, honest about verification scope, zero hype/marketing clichés, zero stock AI phrasing).
4. Shallow-clone `Foundation-0/f0` into `/tmp/work_f0_breakthroughs` (create branch `feat/breakthroughs-subpage`), then inspect `docs/assets/README.md`, `docs/index.html`, `docs/ledger/index.html`, `docs/research/index.html`, `scripts/check_site.py`, and `scripts/prerender.mjs` so the new page looks 100% native to `fdn0.org`.

## Design & UX Excellence Requirements (`Encyclopedia Paper` + `Terminus Night`)
Craft an editorial-grade, fast, calm, high-information-density interface that honors `fdn0.org`'s existing design language (`Geist`, `Geist Mono`, `Newsreader`, CSS tokens ONLY — **never hard-code hex colours**, keep `docs/assets/f0.css` and `docs/assets/f0.js` untouched!):
1. **Hero & Summary Telemetry (`.page-hero`, `.statrow`, `.hud`):**
   - Clean breadcrumb (`Foundation-0 / 02 Breakthroughs`), crisp title & `apros` dek explaining this unified index brings together verified discoveries across Foundation-0, Moissanite-Labs, and Aska-Physical — all rooted in the Foundation-0 Aletheia verification framework.
   - Direct, prominent action links to the canonical GitHub Tracker Issue (`https://github.com/Foundation-0/f0/issues/82`) and the rolling `ground0` research log (`https://github.com/Foundation-0/ground0/issues/13`), plus a clear note on how tracker issue updates flow into `docs/data/breakthroughs.json` via PRs.
   - Live `.statrow` counters computed from `docs/data/breakthroughs.json`: Total Breakthroughs (`45`), Pure-`Init` Lean 4 Theorems (`3,515`), Public Repositories (`23`), Organizations (`3`), and Status Split (`Merged` vs `Open PR`).
2. **Interactive Multi-Faceted Explorer (`docs/breakthroughs/page.js` + `page.css`):**
   - **Instant Search:** Filter live by title, repo, summary, key invariant, domain, or tags (with `/` keyboard shortcut + clear button + URL query-param sync e.g. `?domain=...&org=...&status=...&q=...` so links to filtered views are shareable!).
   - **Faceted Filter Bar (`.seg` / `.chip`):**
     - **Domain** (`All`, `Mathematics`, `Physics & Geometry`, `Efficient Computing`, `Systems & Control`, `Materials & Physical`, `Historical Science & Method`) with live item counts!
     - **Organization** (`All`, `Foundation-0`, `Moissanite-Labs`, `aska-physical`) with live counts!
     - **Status** (`All`, `Merged`, `Open PR`, `Published`) & **Verification Filter** (`All`, `Has Lean 4`, `Has Exact C11 Oracle`).
     - **View Toggle:** Switch cleanly between **Editorial Cards** (rich visual scannability with key invariant callout, domain/org badges, verification pills, expandable "Why it matters" & oracle details) and **Compact Ledger Table** (`.tbl` sortable by date, Lean theorems, org, domain, or repo — ideal for power users scanning all 45 rows fast!).
   - **Domain Overview Strip / Visual Breakdown:** Pure-CSS/SVG lightweight bar distribution (zero external chart libraries!) showing breakthrough counts & Lean theorem concentration by domain and organization — clickable to filter!
   - **Expandable Deep-Inspection Drawer / Detail Panel:** Clicking any breakthrough card/row opens a clean inline expansion or accessible `<dialog>`/drawer showing the full summary, verbatim mathematical/exact invariant (clean monospace styling), "Why it matters", verification breakdown (Lean theorem count, pure-`Init` badge, C11 throughput, mutant kill rate, oracle type), tags, and direct clickable links to the GitHub PR/repo and the canonical `f0#82` tracker issue.
3. **Complete Static No-JS Fallback & Prerender Support:**
   - Include clean static pre-rendered HTML fallback (matching `scripts/prerender.mjs` / `<!--prerender:...-->` conventions if used in `docs/ledger/` or `docs/research/`) so the page is 100% readable, crawlable, and informative even with JavaScript disabled!
   - Wire **`Breakthroughs`** into slot `02` (`Ledger`, `Breakthroughs`, `Research`, ...) consistently across the shared header `.nav` and mobile `.menu-panel` on `docs/index.html` and top-level subpages (AND add a prominent "Explore 45 Verified Breakthroughs ->" callout/card on `docs/index.html`), double-checking EVERY relative link (`../breakthroughs/`, `./breakthroughs/`, `aria-current="page"`) so `scripts/check_site.py` passes with **zero broken links**!
4. **Data Pipeline & Maintainability:**
   - Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/F0_BREAKTHROUGHS_CATALOG_DEC13.json` into `docs/data/breakthroughs.json` (plus add `docs/data/breakthroughs.schema.json` if `docs/data/ledger.schema.json` sets a repo convention).
   - Add a tiny stdlib-only validator/helper `scripts/validate_breakthroughs.py` (or integrate cleanly with existing `scripts/` conventions without breaking `site.yml` or `pages.yml`!) that validates schema, uniqueness of slugs, `0` private/internal tokens, and renders a Markdown summary matching `Foundation-0/f0#82` so future tracker-to-site PRs are effortless.

## Strict CI, Security & Hygiene Gates
- **ZERO third-party `<script src>` / CDNs** (strict offline CI requirement!).
- **Strict XSS safety:** Always escape dynamic strings with `F0.esc(...)` or `textContent` / safe DOM construction (never unsanitized `innerHTML`).
- **Complete SEO/Meta compliance:** `<html lang="en">`, `<title>`, `<meta name="description">`, `<meta name="viewport">`, valid `og:image` pointing to an existing image inside `docs/assets/`, matching `og:url` and `<link rel="canonical" href="https://fdn0.org/breakthroughs/">`.
- **Law-4 & Privacy Hygiene:** ZERO internal IDs (`Track S*`, `B1..B64`, `LPI-*`, `SOP-*`, `EXP-*`, `CS-*`, `AUDIT-*`, `QWEN-*`, `MUSE-*`, `SUBQ-*`, `#77xx`), ZERO `[REDACTED_SECRET:unix_home_path]` host paths, ZERO AI/model/CLI/vendor names, ZERO private/competition references.
- **Verify EVERY existing test & gate locally before pushing:**
  - Run `python3 -I -B scripts/check_site.py`
  - Run `python3 -I -B scripts/gate.py` (if applicable)
  - Run all `tests/run_*.py` (especially `tests/run_site_corruptions.py`!)
  - Run `node scripts/prerender.mjs` if Node+Playwright are available, or confirm compatibility cleanly.
  - Check both light (`Encyclopedia paper`) and dark (`Terminus night`) themes + mobile narrow viewport layout cleanly.
  - Run `$HOME/.local/bin/aletheia audit-check` on changed/added files (`0` leaks/paths).

## Ship & Receipt
1. Commit cleanly on branch `feat/breakthroughs-subpage` (unsquashed, clean `git status`), push to `Foundation-0/f0`, and open a clear, `apros`-toned PR (`gh pr create`, do NOT merge!) linking `Fixes #82`? NO — use `Refs #82` (NOT `Fixes #82`, because issue `#82` is our living evergreen Breakthrough Tracker that MUST STAY OPEN!).
2. Wait ~20s and check `gh pr checks` to verify `.github/workflows/site.yml` CI passes!
3. Write a concise `<= 25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CLAUDE_F0_BREAKTHROUGHS_PAGE_DEC13.md` with: PR URL, HEAD SHA, files added/modified, exact `scripts/check_site.py` + `tests/run_*.py` + `gh pr checks` verdicts, nav wiring summary, and verification that issue `#82` stays open (`Refs #82`).
4. Delete `/tmp/work_f0_breakthroughs` after pushing cleanly.
