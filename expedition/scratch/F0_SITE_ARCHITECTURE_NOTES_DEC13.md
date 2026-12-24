# fdn0.org (`Foundation-0/f0`) Site Architecture Notes

## 1. Hosting, Domain & Deploy Pipeline
- **Repository:** `Foundation-0/f0` (branch `main`, Pages root `docs/`, `docs/.nojekyll` present).
- **Live Domain:** `https://fdn0.org/` (`cname: "fdn0.org"` set in GitHub Pages settings; no `docs/CNAME` file; `foundation-0.github.io/f0/` redirects).
- **Deploy Workflow:** `.github/workflows/pages.yml` (`build_type: workflow`) runs `scripts/discussions.py`, `scripts/org_map.py`, `scripts/ground0_index.py`, `scripts/check_site.py`, Playwright `node scripts/prerender.mjs` (for no-JS HTML fallbacks), and `actions/upload-pages-artifact@v3` from `docs/`.
- **PR CI Gate:** `.github/workflows/site.yml` runs `python3 scripts/check_site.py` + `scripts/gate.py` + `tests/run_*.py` (strictly offline, stdlib only).

## 2. Directory Layout (`docs/`)
- Root: `docs/index.html`, `docs/404.html`, `docs/feed.json`, `docs/chart-data.json`, `docs/legacy-site/`.
- Shared assets (`docs/assets/`): `f0.css` (tokens/components, no build step), `f0.js` (`window.F0` runtime), `radiant.js`, `home.js`, `favicon.svg`, `og*.png` (`1200x630`), and `docs/assets/README.md` (complete design system spec).
- Shared data (`docs/data/`): `ledger.json`, `ledger.schema.json`, `projects.json`, `ground0.json`, `org.json`, `discussions.json`, `members.json`, `writing.json`.
- Existing top-level subpages (each owns `index.html`, `page.css`, `page.js`):
  - `docs/ledger/` (`01`) · `docs/research/` (`03`, + 8 sub-studies incl. `workbench/`) · `docs/instruments/` (`04`) · `docs/commons/` (`05`) · `docs/writing/` (`06`) · `docs/forum/` (`07`) · `docs/charter/` (`00`).
  - **Note:** No `breakthroughs/` page or issue exists yet; menu slot `02` is unused between `Ledger (01)` and `Research (03)`.

## 3. Navigation, Theme & Design Tokens (`docs/assets/f0.css`, `f0.js`)
- **Header Nav (`.site-head`):** Desktop `.nav` and mobile `.menu-panel` list `Ledger`, `Research`, `Instruments`, `Commons`, `Writing`, `Forum`, `Charter` (mark `aria-current="page"` on both). Inline `<svg><defs><symbol id="zero">...</symbol></defs></svg>` renders the incentre mark.
- **Themes:** Light default ("Encyclopedia paper": `--bg: #f5f0e6`, `--bg-1: #fbf8f1`, `--bg-2: #fffdf8`, `--bg-3: #ebe4d6`, `--ink: #16213e`, `--ink-2: #36435a`, `--ink-3: #5a6373`, `--line: #ddd3c2`); Dark (`[data-theme="dark"]` / OS pref, "Terminus night": `--bg: #070b0e`, `--bg-1: #0b1216`, `--bg-2: #10191e`, `--bg-3: #172329`, `--ink: #eeeadf`, `--ink-2: #c5cbc5`, `--ink-3: #97a4a3`, `--line: #1e2b32`).
- **Semantic Accents:** `--bio` gold (`#82560f` / `#e6b874`), `--dig` cyan (`#0a6a85` / `#5ccfec`), `--hair` red hairline (`#ba3728` / `#f1735c`), evidence tokens `--st-verified`, `--st-reviewed`, `--st-preprint`, `--st-claimed`, `--st-contested`, `--st-deployed`. Never hard-code hex colours; always use tokens.
- **Typography:** Google Fonts `Geist` (`--f-sans`, headings/UI), `Geist Mono` (`--f-mono`, labels/data, uppercase `--tr-label: .14em`), `Newsreader` (`--f-serif`, prose/explanations), with size-matched local fallbacks in `f0.css`.
- **Runtime (`window.F0`):** `F0.root`, `F0.json(path)`, `F0.esc(s)`, `F0.fmtDate(s)`, `F0.theme()`, `F0.onTheme(fn)`, `F0.motion()`, `F0.tip`, `F0.statusBadges()`, `F0.ladderHTML()`, plus pre-paint inline theme/motion bootstrap `<script>` from `docs/index.html`.
- **Reusable Inner-Page Components:** `.page-hero`, `.crumbs`, `.h1`, `.dek`, `.meta-row`, `.sec` / `.sec.alt` (with `data-index` & `data-num` for auto-built `.hud` rail), `.statrow`, `.card` / `.cards`, `.tbl` / `.table-wrap`, `.chip`, `.badge`, `.seg`, `.callout`, `.frame` with `.corner`.

## 4. Hard CI Gate Rules (`scripts/check_site.py`)
- Plain HTML/CSS/JS only — **zero third-party `<script src>` / CDNs** (fails `scripts` check).
- Every HTML page requires `<html lang="en">`, `<title>`, `<meta name="description">`, `<meta name="viewport">`, absolute `og:image` resolving to a file inside `docs/` (e.g. `https://fdn0.org/assets/og-research.png` or new `og-breakthroughs.png`), and matching `og:url` + `<link rel="canonical">` (`https://fdn0.org/breakthroughs/`).
- Every relative `href`, `src`, `fetch('...')`, and `#anchor` must resolve inside `docs/`.
- No-JS fallback: include pre-rendered static HTML inside `<!--prerender:NAME-->...<!--/prerender:NAME-->` (or static fallback table) and verify `python3 scripts/check_site.py` + `tests/run_site_corruptions.py` pass before opening the PR.

## 5. Recommended Subpage Implementation
- **Route & Files:** `docs/breakthroughs/index.html`, `docs/breakthroughs/page.css`, `docs/breakthroughs/page.js`, backed by `docs/data/breakthroughs.json` (sourced directly from the verified catalog JSON).
- **Nav Integration:** Slot `02` (`Breakthroughs`) between `Ledger (01)` and `Research (03)` in top nav / footer, or prominent cross-link from `docs/index.html` and `docs/research/index.html` (updating all top-level nav headers consistently if added to `.nav`).
- **Keep `docs/assets/f0.css` and `docs/assets/f0.js` untouched**; scope all page-specific layout, filter controls, domain badges, and interactive verification views inside `docs/breakthroughs/page.css` and `docs/breakthroughs/page.js`.
